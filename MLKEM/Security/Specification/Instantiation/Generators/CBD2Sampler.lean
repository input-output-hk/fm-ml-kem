import MLKEM.Security.Specification.Instantiation.MLWEChallengeGames

/-! MLKEMSecurity.ec, CBD2_PRF. The implementation uses one byte nonce
per polynomial and starts the second vector at kvec. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

module Direct {
  proc vec (start : Nat) : PolyVec {
    return noiseVec 2 $Noise.PRF.k $start
  };
}

def prefixEq (v w : PolyVec) (i : Nat) : Prop :=
  ∀ j (hj : j < kvec), j < i → v[j] = w[j]

theorem sampler_real (s : Nat) (k : Seed) (hs : s ≤ kvec) :
    equiv[ Sampler(Noise.PRF).vec ~ Direct.vec :
      ={arg, Noise.PRF.k} ∧ §arg{1} = s ∧ §Noise.PRF.k{1} = k ==> ={res, Noise.PRF.k} ] := by
  equiv_proc; stmt_inline*
  equiv_while{1} (§start{1} = s ∧ §Noise.PRF.k{1} = k ∧ §i{1} ≤ kvec ∧
    prefixEq §v{1} (noiseVec 2 k s) §i{1}) (kvec - §i{1})
  · while_ll_phoare
    intro σ
    phoare_auto
  · intro σ z
    hoare_auto; ec_prep
    rename_i pref hi
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    intro j hj hji
    have hn : (start + i).toUInt8.toNat = start + i := by
      have := kvec_le4
      simp only [Nat.toUInt8]
      exact Nat.mod_eq_of_lt (by omega)
    have hF : Noise.F = fun key x => prf 2 key x.toNat := rfl
    rw [Vector.getElem_setIfInBounds]
    split
    · subst j
      simp only [hF, hn, noiseVec, Vector.getElem_ofFn, noise]
    · exact pref j hj (by omega)
  equiv_auto
  rintro _ _ _ _ ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  refine ⟨⟨rfl,rfl, Nat.zero_le _, by simp [prefixEq]⟩, ?_⟩
  rintro τ _ ⟨_,hk,hi,pref⟩ hn
  refine ⟨?_,hk⟩
  apply Vector.ext
  intro j hj
  apply pref j hj
  simp at hn
  omega

end MLKEM.Security.Specification.Formosa
