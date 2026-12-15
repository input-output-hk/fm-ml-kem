import Zswap.Security.Specification.FO_UU.FO_UU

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

/-- FO_UU.ec 122–144. If the underlying re-encryption check recovers
the message, both key lookups return the same answer. -/
theorem correctness_rel (mem : VariableAssignment) :
    Pr[ KEMROMx2.Correctness(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU).main () @ &mem : §res ] ≤
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,B_UC).main () @ &mem : §res ] := by
  -- EC: byequiv => //. proc. ... seq 4 2 : ...
  byequiv
  equiv_proc
  equiv_seq 2 2 : (§RO1.RO.m{1} = §T.RO.RO.m{2} ∧ ={pk} ∧ (§sk{1}).1 = §sk{2})
  · -- EC: by inline *;rnd{1};rnd;auto;smt(dK_ll).
    stmt_inline*; stmt_wp; equiv_rnd{1}; ec_auto; ec_prep
    exact (is_lossless_iff_expected _).mp dK_ll
  stmt_inline{1} 0
  stmt_inline{2} 0
  stmt_sp
  -- EC: seq 1 1 : (#pre /\ m{1} = m0{2}); 1: by auto.
  equiv_seq 1 2 : (§RO1.RO.m{1} = §T.RO.RO.m{2} ∧ §pk0{1} = §pk{2} ∧
    (§sk{1}).1 = §sk{2} ∧ §m0{1} = §m{2})
  · ec_auto; ec_prep
  -- EC: seq 2 1 : (#pre /\ c0{1} = c{2} /\ ...).
  equiv_seq 3 1 : (§RO1.RO.m{1} = §T.RO.RO.m{2} ∧ (§sk{1}).1 = §sk{2} ∧
    ={c} ∧ FMap.dom §RO2.RO.m{1} §m{2} ∧
    §k{1} = oget (FMap.get §RO2.RO.m{1} §m{2}))
  · stmt_inline*; stmt_wp; equiv_rnd{1}; stmt_wp; ec_auto; ec_prep
    all_goals have := (is_lossless_iff_expected _).mp dkey_ll
    all_goals grind [FMap.mem_set, FMap.get_setE]
  stmt_inline{1} 0; stmt_sp
  -- EC: seq 1 1 : (#pre /\ m'{1} = m'{2}).
  equiv_seq 1 1 : (§m'0{1} = §m'{2} ∧ FMap.dom §RO2.RO.m{1} §m{2} ∧
    §k{1} = oget (FMap.get §RO2.RO.m{1} §m{2}))
  · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
    ec_progress
  -- EC: by inline *;if{1};inline *;auto => />;smt(get_setE).
  stmt_if{1}
  · ec_auto; ec_progress
  · stmt_inline*; ec_auto; ec_prep
    have := (is_lossless_iff_expected _).mp dkey_ll
    grind [oget, FMap.get_setE]

@[fp_bound] theorem fvP_B_UC : FVP.fvP B_UC ≤ ⊥ := by fp_module

instance B_UC_glob : Module.ECGlob B_UC ⊥ := by
  refine ⟨by fp_finite, fvP_B_UC, ?_⟩
  exact ⟨⊥, by fp_finite, bot_le⟩

theorem correctness [Countable randomness] (mem : VariableAssignment)
    (hc : qHC = 0) (large : 1 < (Fintype.card plaintext : ℤ)) :
    Pr[ KEMROMx2.Correctness(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU).main () @ &mem : §res ] ≤
    Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(B_UC,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  -- EC: have := correctness B_UC &m _ _ _; 1: by smt().
  refine (correctness_rel mem).trans ?_
  letI : Module.Declared B_UC (T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔ T.CO1.pk.footprint ⊔
      T.CO1.sk.footprint ⊔ T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔
      T.CO1.bad.footprint) := ⟨by fp_finite, fvP_B_UC.trans bot_le⟩
  letI : Footprint.Restricted ⊥ (T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔ T.CO1.pk.footprint ⊔
      T.CO1.sk.footprint ⊔ T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔
      T.CO1.bad.footprint) := ⟨by fp_finite, bot_le⟩
  have hc' : T.qHC = 0 := hc
  have h := T.correctness B_UC (RA := ⊥) mem (by change qHC < _; omega)
    (by intro O _; hoare_proc; ec_auto; ec_prep; omega)
    (by intro H _ _; islossless)
  rw [hc', Int.cast_zero, zero_add, one_mul] at h
  exact h

end Zswap.Security.Specification.FO_UU
