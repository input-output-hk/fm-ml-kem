import MLKEM.Security.Specification.FO_UU.Simulation.SimulationGames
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



theorem some_oget_of_ne_none {α : Type} [Inhabited α] {x : Option α} (h : x ≠ none) :
    some (oget x) = x := by
  cases x <;> simp_all [oget]

omit [Inhabited randomness] [Inhabited pkey] [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext] [Inhabited key] [Inhabited K] in
theorem good_recover {c : ciphertext} {sk : pkey × skey} {f : plaintext → randomness}
    (h : goodc c sk f) :
    dec sk.2 (enc (f (oget (c2m c sk))) sk.1 (oget (c2m c sk))) = some (oget (c2m c sk)) := by
  change c2m (m2c (oc2m c sk) sk f) sk = _
  rw [h.2, some_oget_of_ne_none h.1]

theorem G1_G2_dec :
    equiv[ UU1RF(H1).dec (sk,c) ~ UU2(H2(FunRO)).dec (sk,c) :
      ={c, FunRO.f, KEMROMx2.CCA.sk, H1.bad} ∧ §sk{1} = §KEMROMx2.CCA.sk{2} ∧
        consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
          §RO2.RO.m{2} §UU2.lD{2} ==>
      ={res,H1.bad} ∧ consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
          §RO2.RO.m{2} §UU2.lD{2} ] := by
  -- EC: inline *;sp;if{2}.
  equiv_proc
  equiv_seq 2 1 : (={c, FunRO.f, KEMROMx2.CCA.sk, H1.bad} ∧
    §m'{1} = (if goodc §c{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}
      then c2m §c{2} (§KEMROMx2.CCA.sk{2}).1 else none) ∧
    consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
      §RO2.RO.m{2} §UU2.lD{2})
  · stmt_inline*; ec_auto; ec_prep; grind [goodc,c2m,m2c,oc2m]
  stmt_inline*; stmt_if{2} <;> stmt_if{1}
  all_goals try stmt_sp
  all_goals try stmt_if{1}
  all_goals ec_auto
  all_goals ec_prep
  -- EC: repeat ciphertext. The table already contains the corresponding value.
  · rename_i h ha he hf
    have := h.2.1 c₂
    grind [goodc,FMap.domE]
  · rename_i h ha he hf
    have hc : ¬goodc c₂ sk₂.1 f₂ := by grind [goodc]
    rw [h.2.1, if_neg hc] at ha ⊢
    exact ⟨some_oget_of_ne_none ha,h⟩
  · rename_i h ha he
    have hc : goodc c₂ sk₂.1 f₂ := by grind
    rw [h.2.1, if_pos hc] at ha ⊢
    have hd : FMap.dom RO_m₁ (oget (c2m c₂ sk₂.1)) := (FMap.domE _ _).mpr ha
    refine ⟨(is_lossless_iff_expected _).mp dkey_ll, ?_⟩
    intro k _
    simp only [if_pos hc, good_recover hc, if_neg (not_not.mpr hd)]
    exact ⟨⟨some_oget_of_ne_none ha, by simp⟩,h⟩
  -- EC: new ciphertext. Couple the fresh key and extend the appropriate table.
  · rename_i h ha he hf
    have hc : ¬goodc c₂ sk₂.1 f₂ := by grind [goodc]
    exact ⟨by simp [oget], consistent_reject h c₂ a hc (not_not.mp ha)⟩
  · rename_i h ha he hf
    have := h.2.1 c₂
    grind [goodc,FMap.domE]
  · rename_i h ha he
    have hc : goodc c₂ sk₂.1 f₂ := by grind
    have hd : ¬FMap.dom RO_m₁ (oget (c2m c₂ sk₂.1)) := by
      rw [h.2.1, if_pos hc] at ha
      exact mt (FMap.domE _ _).mp ha
    simp only [if_pos hc, good_recover hc, if_pos hd]
    exact ⟨by simp [oget], consistent_accept h c₂ a hc (not_not.mp ha)⟩

end MLKEM.Security.Specification.FO_UU
