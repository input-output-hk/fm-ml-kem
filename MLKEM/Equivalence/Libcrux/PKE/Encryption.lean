import MLKEM.Equivalence.Libcrux.PKE.EncryptionKey

/-! The packed encryption wrapper opens the public key and samples
the transposed matrix before the remaining polynomial operations. -/

namespace MLKEM.Equivalence.Libcrux.Encryption
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)

variable [p : Params]

structure Sizes where
  c1 : Usize
  c2 : Usize
  u : Usize
  v : Usize
  block : Usize

def sizes : Sizes := match p.variant with
  | .mlkem512 => ⟨640#usize, 128#usize, 10#usize, 4#usize, 320#usize⟩
  | .mlkem768 => ⟨960#usize, 128#usize, 10#usize, 4#usize, 320#usize⟩
  | .mlkem1024 => ⟨1408#usize, 160#usize, 11#usize, 5#usize, 352#usize⟩

noncomputable abbrev encrypt := ind_cpa.encrypt (portable p).ctSize (config p).privateSize
  sizes.c1 sizes.c2 sizes.u sizes.v sizes.block (config p).eta (config p).randomSize
  2#usize 128#usize ops (hasher K)

noncomputable abbrev coreEncrypt := ind_cpa.encrypt_unpacked (portable p).ctSize
  (config p).privateSize sizes.c1 sizes.c2 sizes.u sizes.v sizes.block (config p).eta
  (config p).randomSize 2#usize 128#usize ops (hasher K)

variable [Keccak]

def body (b : PKVec) (aT : PolyMat) (m coins : Seed) : Ciphertext :=
  let r := nttv (noiseVec eta1 coins 0)
  let e₁ := noiseVec eta2 coins kvec
  let e₂ := noise eta2 coins (2 * kvec)
  let u := vecAdd (invnttv (nttMmul aT r)) e₁
  let v := polyAdd (polyAdd (invntt (nttDotp (decode12Vec b) r)) e₂) (decode1 m)
  (encodeU u, encodeV v)

def CoreSpec : Prop :=
  HashAgreement → ∀ (b : PKVec) (a : PolyMat) (y : Pub) (m coins : Seed), PublicRep b a y →
    coreEncrypt y (packSeed m) (packSeed coins).to_slice =
      .ok ((portable p).packCt (body b a m coins)).value

def EncryptSpec : Prop :=
  HashAgreement → ∀ (pk : PublicKey) (m coins : Seed),
    encrypt ((portable p).packEk pk).value.to_slice (packSeed m) (packSeed coins).to_slice =
      rustResult (fun c => ((portable p).packCt c).value) (Models.Functional.KPKE.encrypt pk m coins)

theorem fromCore (correct : CoreSpec) : EncryptSpec := by
  intro h pk m coins
  have pre := unpackKey h.xof pk
  unfold encrypt ind_cpa.encrypt Models.Functional.KPKE.encrypt
  unfold unpack at pre
  cases eq : Models.Functional.matrix pk.2 true with
  | none =>
    rw [eq] at pre
    rw [pre, bind_div]
    rfl
  | some a =>
    rw [eq] at pre
    obtain ⟨y, ret, rep⟩ := pre
    rw [ret, bind_ok]
    exact correct h pk.1 a y m coins rep

end MLKEM.Equivalence.Libcrux.Encryption
