import MLKEM.Security.Specification.Instantiation.Generators.CBD2Sampler

/-! MLKEMSecurity.ec, the random-function branch of CBD2_PRF.
Track unqueried nonces through both vectors and the final noise sample. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params]

def freshFrom (m : FMap UInt8 Block) (n : Nat) : Prop :=
  ∀ j : Nat, n ≤ j → j ≤ 2*kvec → ¬ FMap.dom m j.toUInt8

theorem fresh_set (m : FMap UInt8 Block) (i : Nat) (bs : Block)
    (h : freshFrom m i) : freshFrom (@FMap.set UInt8 Block (fun a b => Classical.propDecidable (a = b)) m i.toUInt8 bs) (i+1) := by
  intro j hj hj'
  have ne : j.toUInt8 ≠ i.toUInt8 := by
    intro he
    have := congrArg UInt8.toNat he
    simp at this
    have := kvec_le4
    omega
  simp [FMap.mem_set, ne, h j (by omega) hj']

module Independent {
  proc vec (_start : Nat) : PolyVec {
    var v : PolyVec, i : Nat, x : Poly;
    v <- zeroVec;
    i <- 0;
    while ($i < kvec) {
      x <$ shortPoly;
      v <- Vector.setIfInBounds $v $i $x;
      i <- $i + 1;
    }
    return $v
  };
}

variable [Keccak]

theorem sampler_ideal (s : Nat) (hs : s ≤ kvec) :
    equiv[ Sampler(Noise.RF).vec ~ Independent.vec :
      ={arg} ∧ §arg{1} = s ∧ freshFrom §Noise.RF.m{1} s ==>
      ={res} ∧ freshFrom §Noise.RF.m{1} (s + kvec) ] := by
  equiv_proc; stmt_inline*
  equiv_while (={v,i} ∧ §start{1} = s ∧ §i{1} ≤ kvec ∧ freshFrom §Noise.RF.m{1} (s + §i{1}))
  · stmt_sp; stmt_rcondt{1} 1
    · intro σ; hoare_auto; ec_prep
      rename_i h _ _
      exact h _ le_rfl (by omega)
    · stmt_wp; equiv_rnd (samplePolyCBD 2); equiv_auto; ec_prep
      rename_i h _ _
      refine ⟨rfl, fun a => ⟨by simp [oget], by omega, ?_⟩⟩
      rw [← Nat.add_assoc]
      exact fresh_set m₁ (start₁ + i₂) a h
  equiv_auto; ec_prep
  refine ⟨⟨Nat.zero_le _, by assumption⟩, ?_⟩
  rintro τ₁ τ₂ _ ⟨⟨hv,_⟩,_,hi,h⟩ he _
  exact ⟨hv, (le_antisymm hi he) ▸ h⟩

end MLKEM.Security.Specification.Formosa
