import Zswap.Equivalence.Libcrux.KeyGen.KeyArrays
import Zswap.Equivalence.Composition

/-! Factor K-PKE key generation into verified control flow and local obligations
for noise sampling with the NTT, matrix arithmetic, and serialization.
The two vector relations can carry different bounds and scaling conventions. -/

namespace Zswap.Equivalence.Libcrux.KeyGeneration
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Matrix (Arr K Mat)

variable [p : Params] [Keccak]

abbrev Relation := PolyVec → Rings → Prop

def NoiseSpec (R : Relation) : Prop :=
  HashAgreement → ∀ (sigma : Seed) (start : Nat), start = 0 ∨ start = kvec →
    ∃ out, ind_cpa.sample_vector_cbd_then_ntt (config p).eta (config p).randomSize
      ops (hasher K) emptyRings (prfInput sigma) (byte start.toUInt8) =
        .ok (byte (start+kvec).toUInt8, out) ∧ R (nttv (noiseVec eta1 sigma start)) out

def ComputeSpec (R T : Relation) : Prop :=
  ∀ m a s x e y, Matrix.Represents m a → R s x → R e y →
    ∃ out, matrix.compute_As_plus_e ops emptyRings a x y = .ok out ∧ T (vecAdd (nttMmul m s) e) out

def SerializeSpec (R T : Relation) : Prop :=
  ∀ (rho : Seed) (a : Mat K) s x t y, R s x → T t y →
    ind_cpa.serialize_unpacked_secret_key (config p).privateSize (portable p).ekSize ops
      ⟨y, packSeed rho, a⟩ ⟨x⟩ =
      .ok (pack (encode12Vec s) (config p).size, ((portable p).packEk (encode12Vec t, rho)).value)

noncomputable def afterMatrix (rho sigma : Seed) (a : Mat K) (hashed : Buffer 64#usize) :
    Result (Priv × Pub) := do
  let input ← utils.into_padded_array 33#usize (packSeed sigma).to_slice
  let (next, x) ← ind_cpa.sample_vector_cbd_then_ntt (config p).eta (config p).randomSize
    ops (hasher K) emptyRings input 0#u8
  let init ← core.array.from_fn K errorInit ()
  let (_, y) ← ind_cpa.sample_vector_cbd_then_ntt (config p).eta (config p).randomSize
    ops (hasher K) init input next
  let out ← matrix.compute_As_plus_e ops emptyRings a x y
  let r ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 (packSeed rho).to_slice
  let seed ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
  let _ ← Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize hashed
  let _ ← Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize input
  let _ ← Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    (polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize ops) y
  .ok (⟨x⟩, ⟨out, seed, a⟩)

noncomputable def unpacked (d : Seed) :=
  ind_cpa.generate_keypair_unpacked (config p).eta (config p).randomSize
    ops (hasher K) scheme (packSeed d).to_slice ⟨emptyRings⟩ initialPub

theorem prefixEq (h : HashAgreement) (d : Seed) :
    let rho := (gCoinsDS d).1
    let sigma := (gCoinsDS d).2
    match Models.Functional.matrix rho false with
    | none => unpacked d = Result.div
    | some m => ∃ a buf, Matrix.Represents m a ∧ unpacked d = afterMatrix rho sigma a buf := by
  have split := splitSeeds h d
  rw [derive h, bind_tc_ok] at split
  simp only [lift, bind_tc_ok] at split
  dsimp only
  generalize he : gCoinsDS d = seeds at split ⊢
  obtain ⟨rho, sigma⟩ := seeds
  dsimp only at split ⊢
  obtain ⟨a, pad, ha⟩ := spec_imp_exists
    (Matrix.pad rho (packSeed rho).to_slice rfl)
  have matrixEq := Matrix.sampleMatrix h.xof rho true a ha initialPub.A
  simp only [Bool.not_true, Matrix.Matches] at matrixEq
  unfold unpacked ind_cpa.generate_keypair_unpacked
  rw [derive h, bind_tc_ok]
  simp only [lift, bind_tc_ok, split]
  cases e : Models.Functional.matrix rho false with
  | none =>
    rw [e] at matrixEq
    dsimp only at matrixEq ⊢
    conv => lhs; whnf
    rw [pad]
    simp only [matrixEq]
    rfl
  | some m =>
    rw [e] at matrixEq
    obtain ⟨b, ret, rep⟩ := matrixEq
    refine ⟨b, pack (Keccak.sha3_512 (d.toList ++ [kvec.toUInt8])) (by scalar_tac), rep, ?_⟩
    conv => lhs; whnf
    rw [pad]
    simp only [ret, bind_tc_ok]
    rfl

/-- No arithmetic or serialization assumptions are needed on the divergent path. -/
theorem keygenDiverges (h : HashAgreement) (d z : Seed)
    (div : Models.Functional.matrix (gCoinsDS d).1 false = none) :
    (portable p).keygen (packCoins d z) = Result.div ∧
    GaudisCrypt.procedureDenotation (GaudisCrypt.Module.Proc.procedure MLKEM.keygen_internal)
      (d, z) = ⊥ := by
  have pre := prefixEq h d
  dsimp only at pre
  rw [div] at pre
  have pk : Models.Functional.KPKE.keygen d = none := by
    unfold Models.Functional.KPKE.keygen
    generalize gCoinsDS d = seeds at div ⊢
    obtain ⟨rho, sigma⟩ := seeds
    dsimp only at div ⊢
    rw [div]
    rfl
  have pureEq : Models.Functional.keygen d z = none := by unfold Models.Functional.keygen; rw [pk]; rfl
  refine ⟨?_, by rw [gaudiToPure.keygen, pureEq]; rfl⟩
  have ret := wrapperAt h d z (by
    dsimp only
    unfold ind_cpa.generate_keypair
    rw [initialSecret, bind_tc_ok, initialPublic, bind_tc_ok, pk]
    unfold unpacked at pre
    rw [pre]
    rfl)
  rw [pureEq] at ret
  exact ret

variable {R T : Relation}

theorem generate (noise : NoiseSpec R) (mul : ComputeSpec R T) (h : HashAgreement)
    (rho sigma : Seed) (m : PolyMat) (a : Mat K) (rep : Matrix.Represents m a)
    (hashed : Buffer 64#usize) :
    let s := nttv (noiseVec eta1 sigma 0)
    let e := nttv (noiseVec eta1 sigma kvec)
    ∃ x y, afterMatrix rho sigma a hashed = .ok (⟨x⟩, ⟨y, packSeed rho, a⟩) ∧
      R s x ∧ T (vecAdd (nttMmul m s) e) y := by
  obtain ⟨x, hx, sx⟩ := noise h sigma 0 (.inl rfl)
  obtain ⟨y, hy, ey⟩ := noise h sigma kvec (.inr rfl)
  obtain ⟨z, hz, tz⟩ := mul m a _ _ _ _ rep sx ey
  refine ⟨x, z, ?_, sx, tz⟩
  obtain ⟨_, hh, _⟩ := spec_imp_exists (wipe hashed)
  obtain ⟨_, hi, _⟩ := spec_imp_exists (wipe (prfInput sigma))
  obtain ⟨_, hw⟩ := wipeArray _ wipePoly y
  unfold afterMatrix
  rw [padNoise, bind_tc_ok]
  rw [Nat.zero_add, show byte (0 : Nat).toUInt8 = 0#u8 by rfl] at hx
  rw [hx, bind_tc_ok]
  conv => lhs; whnf
  rw [initError]
  simp only [hy, bind_tc_ok, recoverSeed, core.result.Result.unwrap, hh, hi]
  conv => lhs; whnf
  rw [hz]
  simp only [hw, bind_tc_ok]

theorem fromSteps (noise : NoiseSpec R) (mul : ComputeSpec R T) (ser : SerializeSpec R T) :
    PkeKeygen := by
  intro h d
  have pre := prefixEq h d
  dsimp only at pre ⊢
  unfold ind_cpa.generate_keypair
  rw [initialSecret, bind_tc_ok, initialPublic, bind_tc_ok]
  unfold unpacked at pre
  unfold Models.Functional.KPKE.keygen
  generalize he : gCoinsDS d = seeds at pre ⊢
  obtain ⟨rho, sigma⟩ := seeds
  dsimp only at pre ⊢
  cases eq : Models.Functional.matrix rho false with
  | none =>
    rw [eq] at pre
    rw [pre]
    rfl
  | some m =>
    rw [eq] at pre
    obtain ⟨a, buf, ha, hp⟩ := pre
    obtain ⟨x, y, ret, hs, ht⟩ := generate noise mul h rho sigma m a ha buf
    rw [hp, ret, bind_tc_ok]
    exact ser rho a _ _ _ _ hs ht

theorem keygen (noise : NoiseSpec R) (mul : ComputeSpec R T) (ser : SerializeSpec R T) :
    Keygen := keygenFromPKE (fromSteps noise mul ser)

end Zswap.Equivalence.Libcrux.KeyGeneration
