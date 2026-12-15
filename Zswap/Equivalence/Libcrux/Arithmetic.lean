import Zswap.Equivalence.Libcrux.Noise.Binomial
import Zswap.Equivalence.Libcrux.PKE.Decryption

/-! Sufficient local obligations for the original fifteen equivalences.
The NTT output relation can carry the bounds needed by the matrix product. -/

namespace Zswap.Equivalence.Libcrux
open Models.Gaudi Equivalence.Statements

/-- R relates forward NTT outputs to their portable representatives. -/
structure Arithmetic [Params] [Keccak] (R : Noise.PolyRel) : Prop where
  forward : Noise.Forward (Binomial.Centered eta1) R
  bounded : ∀ f a, R f a → KeyGeneration.Representative f a
  multiply : KeyGeneration.ComputeSpec (Noise.VecRep R) KeyGeneration.Encodable
  encrypt : Encryption.CoreSpec
  decrypt : Decapsulation.UnpackedSpec

theorem rustFromArithmetic [Params] [Keccak] {R : Noise.PolyRel}
    (h : Arithmetic R) : RustToPure := by
  have ser : KeyGeneration.SerializeSpec (Noise.VecRep R) KeyGeneration.Encodable :=
    KeyGeneration.canSerialize (fun _ _ h' j => h.bounded _ _ (h' j)) (fun _ _ h' => h')
  have kg := KeyGeneration.fromSteps (Noise.vector Binomial.cbd h.forward) h.multiply ser
  have enc := Encryption.fromCore h.encrypt
  exact ⟨KeyGeneration.wrapper kg, Encryption.wrapper enc,
    Decapsulation.wrapper (Decapsulation.fromUnpacked h.decrypt) enc⟩

theorem allFromArithmetic (proofs : ∀ [Params] [Keccak], ∃ R, Arithmetic R) :
    AllVariants := by
  apply composeAll
  intro p hashes
  obtain ⟨_, h⟩ := @proofs p hashes
  exact rustFromArithmetic h

end Zswap.Equivalence.Libcrux
