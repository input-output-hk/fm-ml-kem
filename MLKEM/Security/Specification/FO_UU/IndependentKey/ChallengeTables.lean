import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentGame
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

/-! FO_UU.ec 1016–1046. The two tables can disagree at the challenge.
Other ciphertexts and messages must have identical optional values. -/

def offTarget (c : Option ciphertext) (t : plaintext)
    (l r : List (ciphertext × key)) (f g : FMap plaintext key) : Prop :=
  (∀ x, some x ≠ c → assoc l x = assoc r x) ∧
  (∀ y, y ≠ t → FMap.get f y = FMap.get g y)

-- EC: by proc;inline*;auto => />;smt(get_setE fdom_set fset0U fsetUid fsetUAC assoc_cons).
-- Handle both table insertions and the decryption failure branch together.
theorem G2_G3_get :
    equiv[ H2(FunRO).get2 (x) ~ H2(FunRO).get2 (x) :
      ={arg} ∧ ={FunRO.f, KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr} ∧
      §KEMROMx2.CCA.cstar{2} ≠ none ∧
      some §H2.mtgt{2} = dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) ∧
      offTarget §KEMROMx2.CCA.cstar{2} §H2.mtgt{2} §UU2.lD{1} §UU2.lD{2} §RO2.RO.m{1} §RO2.RO.m{2} ==>
      ={H2.invert} ∧ (¬ §H2.invert{2} → ={res,H1.bad,H2.merr,H2.mtgt,FunRO.f,KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk} ∧
      §KEMROMx2.CCA.cstar{2} ≠ none ∧
      some §H2.mtgt{2} = dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) ∧
      offTarget §KEMROMx2.CCA.cstar{2} §H2.mtgt{2} §UU2.lD{1} §UU2.lD{2} §RO2.RO.m{1} §RO2.RO.m{2}) ] := by
  equiv_proc; stmt_inline*; ec_auto; ec_prep
  rename_i hn hd h
  intro hi
  simp only [hn, if_false, hd, not_false_eq_true, true_and, ne_eq] at hi ⊢
  have hm : m₂ ≠ mtgt₂ := by grind
  have he := h.2 m₂ hm
  have dom : FMap.dom RO_m₁ m₂ ↔ FMap.dom RO_m₂ m₂ := by rw [FMap.domE, FMap.domE, he]
  by_cases hb : dec sk₂.1.2 (enc (f₂ m₂) sk₂.1.1 m₂) = some m₂
  · have hc : some (enc (f₂ m₂) sk₂.1.1 m₂) ≠ cstar₂ := by grind [oget]
    have ha := h.1 _ hc
    cases bad₂
    · simp [hb, dom, ha]
      grind [offTarget, assoc_cons, FMap.get_setE]
    · simp [hb, h]
  · simp [hb, h]

end MLKEM.Security.Specification.FO_UU
