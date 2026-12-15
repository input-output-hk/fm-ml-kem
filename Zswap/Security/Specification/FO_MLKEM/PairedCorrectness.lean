import Zswap.Security.Specification.FO_MLKEM.ParametricCorrectness
import GaudisCrypt.Lib.EC.DProd
import GaudisCrypt.Logic.ECEcallEquiv

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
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

/-- For every other hash the private and combined tables agree. -/
def otherHashes (h : pkhash) (aux t : FMap (plaintext × pkhash) (key × randomness)) : Prop :=
  ∀ m g, g ≠ h → FMap.get aux (m,g) = FMap.get t (m,g)

/-- At the challenge hash, the combined table stores the key and
encryption coins returned by the two independent tables. -/
def linked (aux : FMap (plaintext × pkhash) (key × randomness)) (h : pkhash)
    (r : FMap plaintext randomness) (k : FMap plaintext key)
    (t : FMap (plaintext × pkhash) (key × randomness)) : Prop :=
  otherHashes h aux t ∧ ∀ m, (FMap.dom k m ↔ FMap.dom r m) ∧ (FMap.dom k m ↔ FMap.dom t (m,h)) ∧
    (FMap.dom k m → oget (FMap.get t (m,h)) =
      (oget (FMap.get k m),oget (FMap.get r m)))

omit [Inhabited plaintext] [Fintype plaintext] [Inhabited pkhash] in
theorem linked_step {aux : FMap (plaintext × pkhash) (key × randomness)}
    {h : pkhash} {r : FMap plaintext randomness} {k : FMap plaintext key}
    {t : FMap (plaintext × pkhash) (key × randomness)}
    (inv : linked aux h r k t) (m : plaintext) (z : key × randomness) :
    let r' := if ¬FMap.dom r m then FMap.set r m z.2 else r
    let k' := if ¬FMap.dom k m then FMap.set k m z.1 else k
    let t' := if ¬FMap.dom t (m,h) then FMap.set t (m,h) z else t
    linked aux h r' k' t' ∧ FMap.dom r' m ∧ FMap.dom k' m ∧
      oget (FMap.get t' (m,h)) = (oget (FMap.get k' m), oget (FMap.get r' m)) := by
  obtain ⟨hr,ht,hv⟩ := inv.2 m
  by_cases hk : FMap.dom k m
  · simpa only [hk, hr.mp hk, ht.mp hk, not_true, if_false] using
      (show linked aux h r k t ∧ True ∧ True ∧ _ from ⟨inv,trivial,trivial,hv hk⟩)
  simp only [hk, mt hr.mpr hk, mt ht.mpr hk, not_false_eq_true, if_true]
  refine ⟨⟨?_,?_⟩, ?_, ?_, ?_⟩
  · intro y g ne
    simpa [FMap.get_setE,ne,Ne.symm ne] using inv.1 y g ne
  · intro y
    by_cases e : y = m
    · subst y; simp [FMap.domE,oget]
    · simpa [FMap.domE,FMap.get_setE,e,Ne.symm e] using inv.2 y
  all_goals simp [FMap.domE,oget]

theorem pair_enc (p : pkey) (aux : FMap (plaintext × pkhash) (key × randomness)) :
    equiv[ UU(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO)).enc ~ FO_K(RO.RO.asRO).enc :
      ={arg} ∧ §arg{1} = p ∧ linked aux (pkh p) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ==>
      ={res} ∧ linked aux (pkh p) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ] := by
  equiv_proc; stmt_inline*
  equiv_seq 1 1 : (={m,pk} ∧ §pk{1} = p ∧ linked aux (pkh p) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2})
  · ec_auto
  -- EC: swap {1} 1 1. ... rndsem{1} 0; rnd;auto => />.
  stmt_swap{1} 8 -6
  stmt_swap{1} 9 -5
  stmt_sp; stmt_wp
  equiv_rnd_dprod
  ec_auto; ec_prep
  rename_i inv
  obtain ⟨ok,_,_,get⟩ := linked_step inv m₂ p
  exact ⟨by rw [get]; exact ⟨rfl,rfl⟩,ok⟩

theorem pair_dec (p : pkey) (aux : FMap (plaintext × pkhash) (key × randomness)) :
    equiv[ UU_L(RO1.RO.asRO,RO2.RO.asRO).dec ~ FO_K(RO.RO.asRO).dec :
      ={arg} ∧ (§arg{1}).1.1.1 = p ∧ linked aux (pkh p) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ==>
      ={res} ∧ linked aux (pkh p) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ] := by
  equiv_proc; stmt_inline*; stmt_sp
  -- EC: swap {1} 3 -2; swap {1} 7 -5; swap {2} 2 -1.
  stmt_swap{1} 3 -2
  stmt_swap{1} 4 -2
  stmt_swap{1} 5 -2
  equiv_seq 6 3 : (={sk,c,m'} ∧ §rv{1} = none ∧
    linked aux (pkh p) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2} ∧
    FMap.dom §RO1.RO.m{1} (oget §m'{1}) ∧ FMap.dom §RO2.RO.m{1} (oget §m'{1}) ∧
    §r{2} = oget (FMap.get §RO1.RO.m{1} (oget §m'{1})) ∧
    §ks{2} = oget (FMap.get §RO2.RO.m{1} (oget §m'{1})))
  · stmt_sp; stmt_wp; equiv_rnd_dprod; ec_auto; ec_prep
    rename_i inv
    obtain ⟨ok,hr,hk,get⟩ := linked_step inv (oget (dec sk₂.1.2 c₂)) p
    exact ⟨⟨rfl,rfl,rfl⟩,ok,hr,hk,congrArg Prod.snd get,congrArg Prod.fst get⟩
  -- EC: case (m'{1} = None).
  stmt_if{1}
  · stmt_sp; stmt_rcondf{1} 2
    · ec_auto; ec_progress
    have hr := (is_lossless_iff_expected _).mp randd_ll
    have hk := (is_lossless_iff_expected _).mp dkey_ll
    stmt_swap{1} 1 4
    stmt_sp; stmt_if{1}
    · ec_auto; ec_progress
    · stmt_sp; stmt_rcondf{1} 2
      · ec_auto; ec_progress
      ec_auto; ec_progress
  · stmt_if{1}
    · ec_auto; ec_progress
    · ec_auto; ec_progress

theorem paired_correctness (mem : VariableAssignment) :
    Pr[ Correctness_L(RO1.RO.asRO,RO2.RO.asRO).main () @ &mem : §res ] =
    Pr[ KEMROM.Correctness(RO.RO.asRO,FO_K).main () @ &mem : §res ] := by
  byequiv
  equiv_proc
  -- EC: seq 3 3 : (={pk,sk,m,pk0} /\ pk0{1} = pk{2} ...
  -- The message sample stays inside the encapsulation call here.
  equiv_seq 3 2 : (={pk,sk} ∧ (§sk{1}).1.1 = §pk{1} ∧
    linked FMap.empty (pkh §pk{1}) §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2})
  · stmt_inline*; ec_auto; ec_prep; simp [linked,otherHashes,FMap.mem_empty]
  equiv_ecall (pair_dec §pk{1} FMap.empty)
  equiv_ecall (pair_enc §pk{1} FMap.empty)
  ec_auto; ec_progress

/-- FO_MLKEM.ec, correctness_fo_k. One product oracle indexed by the
message and the public key hash gives the UU correctness bound. -/
theorem correctness_fo_k [Countable randomness] [Countable key] (mem : VariableAssignment)
    (hc : qHC = 0) (large : 1 < (Fintype.card plaintext : ℤ)) :
    Pr[ KEMROM.Correctness(RO.RO.asRO,FO_K).main () @ &mem : §res ] ≤
    Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(B_UC,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  -- EC: have := Top.UU.correctness &m qHC_0 card2.
  rw [← paired_correctness mem, ← go_parametric_corr mem]
  exact correctness mem hc large

end Zswap.Security.Specification.FO_UU
