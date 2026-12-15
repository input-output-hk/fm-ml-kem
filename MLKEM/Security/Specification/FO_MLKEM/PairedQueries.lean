import MLKEM.Security.Specification.FO_MLKEM.CombinedHash
import MLKEM.Security.Specification.FO_MLKEM.ParametricCCA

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

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

omit [Inhabited plaintext] [Fintype plaintext] [Inhabited pkhash] in
theorem linked_private {aux t : FMap (plaintext × pkhash) (key × randomness)}
    {h : pkhash} {r : FMap plaintext randomness} {k : FMap plaintext key}
    (inv : linked aux h r k t) (m : plaintext) (z : key × randomness) :
    linked (if ¬FMap.dom aux (m,h) then FMap.set aux (m,h) z else aux) h r k t := by
  refine ⟨?_, inv.2⟩
  intro y g ne
  split
  · simpa [FMap.get_setE,ne,Ne.symm ne] using inv.1 y g ne
  · exact inv.1 y g ne

omit [Inhabited plaintext] [Fintype plaintext] [Inhabited pkhash] in
theorem linked_other {aux t : FMap (plaintext × pkhash) (key × randomness)}
    {h : pkhash} {r : FMap plaintext randomness} {k : FMap plaintext key}
    (inv : linked aux h r k t) (m : plaintext) (g : pkhash) (ne : g ≠ h) (z : key × randomness) :
    let a' := if ¬FMap.dom aux (m,g) then FMap.set aux (m,g) z else aux
    let t' := if ¬FMap.dom t (m,g) then FMap.set t (m,g) z else t
    linked a' h r k t' ∧ oget (FMap.get a' (m,g)) = oget (FMap.get t' (m,g)) := by
  have he : FMap.dom aux (m,g) ↔ FMap.dom t (m,g) := by
    rw [FMap.domE,FMap.domE,inv.1 m g ne]
  by_cases hk : FMap.dom t (m,g)
  · simpa only [hk, he.mpr hk, not_true, if_false] using And.intro inv (congrArg oget (inv.1 m g ne))
  simp only [hk, mt he.mp hk, not_false_eq_true, if_true]
  refine ⟨⟨?_,?_⟩,by simp⟩
  · intro y b hb
    simp only [FMap.get_setE,inv.1 y b hb]
  · intro y
    simpa [FMap.domE,FMap.get_setE,ne,Ne.symm ne] using inv.2 y

theorem paired_get :
    equiv[ CountK(BH(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO))).get ~ RO.RO.get :
      ={arg} ∧ linked §RO.RO.m{1} §B1x2.hash{1} §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ==>
      ={res} ∧ linked §RO.RO.m{1} §B1x2.hash{1} §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ] := by
  -- EC: proc; inline {1} 1;sp.
  equiv_proc; stmt_inline*; stmt_sp
  -- EC: case(hpk{1} = (pkh B1x2._pk{1})).
  equiv_case ((§x0{1}).2 = §B1x2.hash{1})
  · stmt_rcondt{1} 4
    · intro σ; ec_auto; ec_prep
    -- EC: seq 1 0 : #pre; 1: by inline *;auto;smt(get_setE).
    equiv_seq 3 0 : (§x0{1} = §x{2} ∧ (§x0{1}).2 = §B1x2.hash{1} ∧
        linked §RO.RO.m{1} §B1x2.hash{1} §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2})
    · stmt_wp; equiv_rnd{1}; ec_auto; ec_prep
      rename_i inv
      exact ⟨(is_lossless_iff_expected _).mp (dprod_ll dkey_ll randd_ll),
        fun z _ => linked_private inv x₂.1 z⟩
    -- EC: swap {1} 2 -1. swap {1} 6 -4.
    stmt_swap{1} 5 -3
    stmt_swap{1} 6 -3
    stmt_sp; stmt_wp; equiv_rnd_dprod; ec_auto; ec_prep
    rename_i inv
    obtain ⟨ok,_,_,get⟩ := linked_step inv x₂.1 p
    exact ⟨get.symm,ok⟩
  · stmt_rcondf{1} 4
    · intro σ; ec_auto; ec_progress
    ec_auto; ec_prep
    have inv : linked RO_RO_m₁ hash₁ RO1_RO_m₁ RO2_RO_m₁ m₂ := by assumption
    exact (linked_other inv x₂.1 x₂.2 (by assumption) a).symm

end MLKEM.Security.Specification.FO_UU
