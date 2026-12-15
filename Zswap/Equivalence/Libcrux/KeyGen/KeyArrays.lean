import Zswap.Equivalence.Libcrux.Matrix.Matrix
import Zswap.Equivalence.Libcrux.KeyGen.KeySeeds

/-! Initialization, seed padding and successful cleanup in the Aeneas model. -/

namespace Zswap.Equivalence.Libcrux.KeyGeneration
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Matrix (Arr K Mat)

theorem wipeArray {T : Type} (z : libcrux_secrets.zeroization.Zeroize T)
    (hz : ∀ x, ∃ y, z.zeroize x = .ok y) {n : Usize} (a : Arr T n) :
    ∃ b, Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize z a = .ok b := by
  have clear (l : List T) : ∃ ys, l.mapM z.zeroize = .ok ys ∧ ys.length = l.length := by
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons x xs ih =>
      obtain ⟨y, eq⟩ := hz x
      obtain ⟨ys, ret, len⟩ := ih
      exact ⟨y :: ys, by rw [List.mapM_cons, eq, bind_tc_ok, ret, bind_tc_ok]; rfl, by simp [len]⟩
  obtain ⟨ys, ret, len⟩ := clear a.val
  refine ⟨⟨ys, len.trans a.property⟩, ?_⟩
  simp only [Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize, Externals.clear,
    ret, bind_tc_ok, Externals.intoArray, dif_pos (len.trans a.property)]

theorem wipeVector (x : PV) :
    ∃ y, ops.libcrux_secretszeroizationZeroizeInst.zeroize x = .ok y := by
  obtain ⟨ys, ret⟩ := wipeArray Models.Libcrux.I16.Insts.Libcrux_secretsZeroizationZeroize
    (fun _ => ⟨0#i16, rfl⟩) x.elements
  refine ⟨⟨ys⟩, ?_⟩
  change (Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    Models.Libcrux.I16.Insts.Libcrux_secretsZeroizationZeroize x.elements >>= fun a => Result.ok (⟨a⟩ : PV)) = _
  rw [ret, bind_tc_ok]

theorem wipePoly (x : RE) :
    ∃ y, (polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize ops).zeroize x =
      .ok y := by
  obtain ⟨ys, ret⟩ := wipeArray _ wipeVector x.coefficients
  refine ⟨⟨ys⟩, ?_⟩
  change (Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    ops.libcrux_secretszeroizationZeroizeInst x.coefficients >>= fun a => Result.ok (⟨a⟩ : RE)) = _
  rw [ret, bind_tc_ok]

variable [p : Params]

abbrev Rings := Arr RE K
abbrev PrfSeed := Arr U8 33#usize

def prfInput (sigma : Seed) : PrfSeed :=
  ⟨sigma.toList.map byte ++ [0#u8], by simp⟩

omit p in
theorem padNoise (sigma : Seed) :
    utils.into_padded_array 33#usize (packSeed sigma).to_slice = .ok (prfInput sigma) := by
  suffices utils.into_padded_array 33#usize (packSeed sigma).to_slice
      ⦃ r => r = prfInput sigma ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists this
    exact eq
  unfold utils.into_padded_array
  step as ⟨_, _, _, _, back⟩
  step as ⟨t, ht⟩
  apply Subtype.ext
  rw [back, ht]
  simp [prfInput, packSeed, pack, Array.to_slice, List.setSlice!, Array.repeat_val]

noncomputable abbrev errorInit :=
  ind_cpa.generate_keypair_unpacked.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
    (config p).eta (config p).randomSize ops (hasher K) scheme

def emptyRings : Rings := Array.repeat K zeroRE

theorem initError : core.array.from_fn K errorInit () = .ok emptyRings := by
  have clear (l : List Usize) :
      Externals.mapMut errorInit () l = .ok (List.replicate l.length zeroRE) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      change (Externals.mapMut errorInit () xs >>= fun ys => Result.ok (zeroRE :: ys)) = _
      rw [ih, bind_tc_ok]
      rfl
  unfold core.array.from_fn Externals.fromFn
  dsimp only
  rw [clear, bind_tc_ok, List.length_ofFn, Externals.intoArray, dif_pos (List.length_replicate)]
  rfl

abbrev Pub := ind_cpa.unpacked.IndCpaPublicKeyUnpacked PV K
abbrev Priv := ind_cpa.unpacked.IndCpaPrivateKeyUnpacked PV K

def initialPub : Pub := ⟨emptyRings, Array.repeat 32#usize 0#u8, Array.repeat K emptyRings⟩

theorem initialSecret :
    ind_cpa.unpacked.IndCpaPrivateKeyUnpacked.Insts.CoreDefaultDefault.default K ops =
      .ok (⟨emptyRings⟩ : Priv) := rfl

theorem initialPublic :
    ind_cpa.unpacked.IndCpaPublicKeyUnpacked.Insts.CoreDefaultDefault.default K ops =
      .ok initialPub := rfl

omit p in
theorem recoverSeed (rho : Seed) :
    core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 (packSeed rho).to_slice =
      .ok (.Ok (packSeed rho)) := by
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dif_pos (by scalar_tac)]
  rfl

end Zswap.Equivalence.Libcrux.KeyGeneration
