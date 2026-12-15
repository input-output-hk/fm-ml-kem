import Zswap.Security.Specification.FO_TT.FO_TT

/-! FO_TT.ec, lines 264–314. A failed decryption implies a failed
base decryption at some message in the query log. -/

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

@[fp_bound] theorem fvP_CO1 : FVP.fvP CO1 ≤
    CO1.i.footprint ⊔ CO1.counter.footprint ⊔ CO1.queried.footprint ⊔ CO1.bad.footprint := by
  fp_module (Lens.pair (Lens.pair (Lens.pair CO1.i CO1.counter) CO1.queried) CO1.bad)

@[fp_bound] theorem fvP_asRO : FVP.fvP RO.RO.asRO ≤ RO.RO.m.footprint := by
  fp_module RO.RO.m

section
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad}

/-- The oracle comparison inside corr_generalize. At index −1 CO1
returns exactly the ordinary response and records each distinct query
once. The list may be in any order relative to the map enumeration. -/
theorem corr_oracle :
    equiv[ RO.RO.asRO.get (x) ~ CO1(RO.RO.asRO).get (x) :
      ={x} ∧ ={glob A} ∧ ={RO.RO.m} ∧ §CO1.i{2} = -1 ∧
        (§CO1.queried{2}).Perm (FSet.elems (FMap.fdom §RO.RO.m{2})) ==>
      ={res} ∧ ={glob A} ∧ ={RO.RO.m} ∧ §CO1.i{2} = -1 ∧
        (§CO1.queried{2}).Perm (FSet.elems (FMap.fdom §RO.RO.m{2})) ] := by
  -- EC: proc;inline *. sp;if{2}; last first.
  module_norm
  equiv_proc
  stmt_inline*
  stmt_sp
  stmt_if{2}
  · -- EC: rcondf{2} 1; 1: by auto;smt(size_ge0).
    stmt_rcondf{2} 1
    · intro σ; ec_auto; ec_progress
    stmt_sp
    stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_progress
    · rename_i hperm fresh present
      exact False.elim (fresh (hperm.mem_iff.mpr (by
        simpa [FSet.elems, FMap.mem_fdom] using present)))
    · -- EC: by auto; smt(perm_eq_set).
      apply perm_eq_set <;> assumption
  · -- EC: rcondt{2} 1; 1: by auto;smt(find_ge0).
    stmt_rcondt{2} 1
    · intro σ; ec_auto; ec_progress
    stmt_sp
    stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_progress
    rename_i hperm seen absent
    apply False.elim
    apply absent
    simpa [FSet.elems, FMap.mem_fdom] using hperm.mem_iff.mp (not_not.mp seen)

/-- EC's corr_generalize. Gaudi's inline positions start from zero.
Coupling the key-pair samples directly avoids commuting initialization
past the three assignments. Each branch of the oracle test is handled
by wp after eliminating the test on the index. -/
theorem corr_generalize (mem : VariableAssignment) :
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Correctness_Adv1(RO.RO.asRO,A).main () @ &mem :
      ∃ msg ∈ §CO1.queried, some msg ≠ dec §CO1.sk
        (enc (oget (FMap.get §RO.RO.m msg)) §CO1.pk msg) ] := by
  -- EC: byequiv => //. proc; inline{1} 1; inline {2} 2; swap {2} [4..6] -3; sp 0 2.
  byequiv
  equiv_proc
  stmt_inline{1} 0
  stmt_inline{2} 1
  -- EC: seq 3 11 : (={glob A, RO.RO.m, m} /\ ...).
  equiv_seq 3 11 : (={glob A} ∧ ={RO.RO.m} ∧ ={m} ∧
    (§pk{1},§sk{1}) = (§CO1.pk{2},(§CO1.pk{2},§CO1.sk{2})) ∧
    (§sk{1}).1 = §CO1.pk{2} ∧ §CO1.i{2} = -1 ∧
    (§CO1.queried{2}).Perm (FSet.elems (FMap.fdom §RO.RO.m{2})))
  · -- EC: wp;call(_: ={RO.RO.m} /\ CO1.i{2} = -1 /\ perm_eq ...).
    stmt_wp
    equiv_call (_ : ={RO.RO.m} ∧ §CO1.i{2} = -1 ∧
      (§CO1.queried{2}).Perm (FSet.elems (FMap.fdom §RO.RO.m{2})))
    · simp only [POracle.get.mk_simp]
      exact corr_oracle
    stmt_inline*
    ec_auto; ec_progress
    all_goals try simp [FSet.elems]
  -- EC: seq 1 1 : (#pre /\ m{1} \in RO.RO.m{1} /\ c{1} = enc ...).
  equiv_seq 1 1 : (={RO.RO.m} ∧ ={m} ∧
    (§pk{1},§sk{1}) = (§CO1.pk{2},(§CO1.pk{2},§CO1.sk{2})) ∧
    (§CO1.queried{2}).Perm (FSet.elems (FMap.fdom §RO.RO.m{2})) ∧
    FMap.dom §RO.RO.m{1} §m{1} ∧
    §c{1} = enc (oget (FMap.get §RO.RO.m{1} §m{1})) §pk{1} §m{1})
  · -- EC: inline *;sp. if{2}; last first.
    stmt_inline*; stmt_sp; stmt_if{2}
    · stmt_rcondf{2} 1
      · intro σ; ec_auto; ec_progress
      stmt_sp; ec_auto; ec_progress
      · rename_i hperm fresh _ present
        exact False.elim (fresh (hperm.mem_iff.mpr (by
          simpa [FSet.elems, FMap.mem_fdom] using present)))
      · apply perm_eq_set <;> assumption
      · simp [FMap.mem_set]
    · stmt_rcondt{2} 1
      · intro σ; ec_auto; ec_progress
      stmt_sp; ec_auto; ec_progress
      · rename_i hperm seen _ absent
        apply False.elim
        apply absent
        simpa [FSet.elems, FMap.mem_fdom] using hperm.mem_iff.mp (not_not.mp seen)
      · simp [FMap.mem_set]
  -- EC: inline *; wp; conseq />. sp; case(m'0{1} = None).
  stmt_inline*; stmt_wp; stmt_sp
  stmt_if{1} <;> ec_auto <;> ec_progress
  · exact (is_lossless_iff_expected _).mp randd_ll
  · -- EC: rewrite hasP; exists m{2} => /=; ...
    rename_i hperm hdom _ _ hfail
    refine ⟨m₂, hperm.mem_iff.mpr (by simpa [FSet.elems, FMap.mem_fdom] using hdom), ?_⟩
    intro he
    rw [← he] at hfail
    simp [oget, hdom] at hfail
  · rename_i hperm hdom _ hnone
    refine ⟨m₂, hperm.mem_iff.mpr (by simpa [FSet.elems, FMap.mem_fdom] using hdom), ?_⟩
    rw [not_not.mp hnone]
    simp
end
end Zswap.Security.Specification.FO_TT
