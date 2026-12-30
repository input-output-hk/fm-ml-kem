import MLKEM.Security.Specification.FO_UU.CCA.CCALossless
import MLKEM.Security.Specification.FO_UU.CCA.CCAOracleCopy
import MLKEM.Security.Specification.FO_UU.CCA.Restrictions
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import GaudisCrypt.Logic.PHoareExact

/-! Auxiliary bounds for FO_UU.ec 1451–1573. The audit checks each
correctness and recovery estimate independently. CCAConclusion combines
them into the two source bounds. -/

set_option ec.strict true
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 30000
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll randd_ll

/-! FO_UU.ec 1491–1496, 1557–1561. Prove the two recovery bounds
together for any adversary with these budgets. The source instantiates
them immediately with BUUOWMod. The validity budget is zero, so the
trivial spread bound contributes zero in both conclusions. -/

section
variable (B : T.PKEROM.PCVA_ADV) [Module.Declared B ttState]
variable (Z : Module.Varset) [Module.Declared Z ttState]

noncomputable abbrev RecoveryAdversary := T.AdvCorr(B)

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

-- Resolve the nested clone's module restrictions for both source bounds.
theorem recovery_to_base (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (B_count : ∀ (O <: T.Hash {-T.CountO.c_h,-T.CountO.c_cvo,-T.CountO.c_pco,-B,-Z}),
      ∀ (V <: T.PKEROM.VA_ORC {-T.CountO.c_h,-T.CountO.c_cvo,-T.CountO.c_pco,-B,-Z}),
      hoare[ B(T.CountH(O),T.CountO(V)).find :
        §T.CountO.c_h = 0 ∧ §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0 ==>
        §T.CountO.c_h ≤ qH ∧ §T.CountO.c_cvo ≤ qV ∧ §T.CountO.c_pco ≤ qP ])
    (B_ll : ∀ (O <: T.Hash {-B,-Z}), ∀ (V <: T.PKEROM.VA_ORC {-B,-Z}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless B(O,V).find) :
    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,B).main () @ &mem : §res ] ≤
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryAdversary,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(B))).main () @ &mem : §res ] +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(B)))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 1 : ℤ) : ℝ) *
        Pr[ T.Base.OW_CPA(T.BasePKE,T.AdvOW_query(B)).main () @ &mem : §res ] +
      2 * T.Base.eps_msg) ∧
    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,B).main () @ &mem : §res ] ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(B)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(B))).main () @ &mem : §res ] - 1/2| +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(B))).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryAdversary,T.RO.RO.asRO)).main () @ &mem : §res ] +
      2 * ((qHT + qHU + 2 : ℤ) : ℝ) * T.Base.eps_msg) := by
  -- EC: have owcca := Top.TT.conclusion ... &m 1%r _ qhcb _ _ _.
  have gs : T.gamma_spread_ok 1 := fun _ _ _ _ _ => le1_mu _ _
  have cnt : qH + qP + 1 = qHC := by omega
  -- EC: have owcca := Top.TT.conclusion_cpa (BUUOWMod(A)) &m 1%r _ qhcb _ _ _.
  have tight := T.conclusion_cpa(B, Z) mem 1 cnt small gs
    (fun O _ V _ => B_count(O,V)) B_ll
  have loose := T.conclusion(B, Z) mem 1 cnt small gs
    (fun O _ V _ => B_count(O,V)) B_ll
  -- EC: have ow2ind := OWvsIND.ow_ind BasePKE(AdvOW(BUUOWMod(A))) &m _ _ _ _.
  have ow2ind := T.Base.OWvsIND.ow_ind(T.BasePKE, T.AdvOW(B))
    mem (by islossless) (by islossless) (by islossless) ?find
  case find =>
    islossless
    apply B_ll((_), (_))
    all_goals islossless
  -- EC: rewrite qv0 /= in owcca.
  change T.qH = _ at qh
  change T.qV = _ at v0
  change T.qP = _ at p0
  rw [qh,p0,v0] at tight loose
  push_cast at tight loose ⊢
  constructor
  · linarith only [loose,ow2ind]
  · linarith only [tight]

end

/-! ### Correctness of the two reductions -/

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A corrState]
variable (Z : Module.Varset) [Module.Declared Z corrState]

variable [Countable ciphertext] [Countable randomness]

-- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
theorem correctness_buuc (mem : VariableAssignment)
    (qbounds : qHT + qHU + 2 ≤ qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, Z))
    (A_ll : CCAx2Lossless(A, Z)) :
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,BUUC).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  haveI : Module.Declared BUUC T.correctnessVars := declared_of_region (globalsOfModule A ∪ corrGlobals)
  refine T.correctness(BUUC, (Module.varset ((by ec_region A, Z) ∪ corrGlobals))) mem small ?_ ?_
  · -- EC: by move => O;apply (count_buuc A O); [ smt() | apply A_count].
    intro O0 _
    exact count_buuc(O0) qbounds A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H0 _ h
    exact BUUC_ll(H0) h A_ll

-- EC: have corruu2 := Top.TT.correctness (BUUCI(A)) &m qhcb _ _.
theorem correctness_buuci (mem : VariableAssignment)
    (qbounds : qHT + qHU + 1 ≤ qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, Z))
    (A_ll : CCAx2Lossless(A, Z)) :
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  haveI : Module.Declared BUUCI T.correctnessVars := declared_of_region (globalsOfModule A ∪ corrGlobals)
  refine T.correctness(BUUCI, (Module.varset ((by ec_region A, Z) ∪ corrGlobals))) mem small ?_ ?_
  · -- EC: by move => O;apply (count_buuci A O); [ smt() | apply A_count].
    intro O0 _
    exact count_buuci(O0) qbounds A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H0 _ h
    exact BUUCI_ll(H0) h A_ll

end

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A uuState]
variable (Z : Module.Varset) [Module.Declared Z uuState]

section
variable [hT : Module.Declared A corrState] [hZ : Module.Declared Z corrState]

variable [Countable ciphertext] [Countable randomness]

include hT hZ in
theorem cca_to_base_correctness (mem : VariableAssignment)
    (bounds : qHC = qHT + qHU + 2)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, Z))
    (A_ll : CCAx2Lossless(A, Z)) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] := by
  -- EC: have concuu:= conclusion_cca_pre A &m A_ll.
  have concuu := conclusion_cca_pre mem A_ll
  -- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
  have corruu1 := correctness_buuc mem bounds.ge small A_count A_ll
  -- EC: have corruu2 := Top.TT.correctness (BUUCI(A)) &m qhcb _ _.
  have corruu2 := correctness_buuci mem (by omega) small A_count A_ll
  -- EC: by byequiv => //;proc;inline *;sim.
  have copy_region : Disjoint (globalsOfModule A ∪ owGlobals)
      (by ec_region RO1.RO.m, RO1.FRO.m, FunRO.f, T.RO.RO.m) := by fp_disjoint
  haveI : Module.Declared BUUC _ := declared_of_region (globalsOfModule A ∪ owGlobals) (r := copy_region)
  haveI : Module.Declared BUUCI _ := declared_of_region (globalsOfModule A ∪ owGlobals) (r := copy_region)
  haveI : Module.Declared BUUOWMod _ := declared_of_region (globalsOfModule A ∪ owGlobals) (r := copy_region)
  rw [corr_copy(BUUC) mem,
    corr_copy(BUUCI) mem,
    ow_copy(BUUOWMod) mem] at concuu
  rw [show ((qHT + qHU + 3 : ℤ) : ℝ) = (qHC : ℝ) + 1 by rw [bounds]; push_cast; ring]
  exact concuu.trans (add_le_add_left (add_le_add (add_le_add_right corruu1 _) corruu2) _)

end

/-! ### Recovery with the two-oracle adversary -/

variable [hT : Module.Declared A ttState] [hZ : Module.Declared Z ttState]

include hT in
theorem ow_declared : Module.Declared BUUOWMod ttState :=
  declared_of_region (globalsOfModule A ∪ owGlobals)

attribute [local instance] ow_declared

/-- The correctness adversary in the recovery term of both FO_UU bounds. -/
noncomputable abbrev RecoveryCorr :=
  RecoveryAdversary(BUUOWMod)

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

-- Both the count and losslessness calls use the combined private region.
theorem recovery_buuowmod (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, Z))
    (A_ll : CCAx2Lossless(A, Z)) :

    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] ≤
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 1 : ℤ) : ℝ) *
        Pr[ T.Base.OW_CPA(T.BasePKE,T.AdvOW_query(BUUOWMod)).main () @ &mem : §res ] +
      2 * T.Base.eps_msg) ∧
    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(BUUOWMod))).main () @ &mem : §res ] - 1/2| +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      2 * ((qHT + qHU + 2 : ℤ) : ℝ) * T.Base.eps_msg) := by
  haveI : Module.Declared Z countState := by fp_disjoint
  haveI : Module.Declared A countState := by fp_disjoint
  refine recovery_to_base(BUUOWMod, (Module.varset ((by ec_region A, Z) ∪ owGlobals))) mem qh v0 p0 hc small ?_ ?_
  · -- EC: move => OA OB;apply(count_buuowmod A OA OB).
    intro H0 _ V0 _
    exact count_buuowmod(H0, V0) p0 v0 qh.ge A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H0 _ V0 _ _ _ hl
    exact BUUOWMod_ll(H0, V0) hl A_ll

end
end MLKEM.Security.Specification.FO_UU
