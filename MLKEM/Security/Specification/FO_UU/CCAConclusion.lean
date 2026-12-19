import MLKEM.Security.Specification.FO_UU.CCA.CCALossless
import MLKEM.Security.Specification.FO_UU.CCA.CCAOracleCopy
import MLKEM.Security.Specification.FO_UU.CCA.CCARecovery
import MLKEM.Security.Specification.FO_UU.CCA.Restrictions
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import MLKEM.Security.Specification.Gaudi.ExtendGlob

/-! FO_UU.ec 1443–1575. The first bound factors out the correctness
and recovery steps. The CPA bound used for ML-KEM repeats the two TT
correctness calls and applies TT.conclusion_cpa directly, in source order.

The oracle exclusions on A stay in scope for both bounds. The extra
TT exclusions are first needed for the correctness games and then
for recovery. Each section uses only the exclusions it needs. -/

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

/-! ### Correctness of the two reductions -/

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf, -T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
  -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco, -T.RO.RO.m, -T.RO.FRO.m} with glob RA

variable [Countable ciphertext] [Countable randomness]

-- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
theorem correctness_buuc (mem : VariableAssignment)
    (qbounds : qHT + qHU + 2 ≤ qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,BUUC).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  letI := extendGlob A BUUC (by fp_finite) fvP_BUUC
  refine T.correctness(cloneName, params, BUUC, (_)) mem small ?_ ?_
  · -- EC: by move => O;apply (count_buuc A O); [ smt() | apply A_count].
    intro O _
    exact count_buuc(cloneName, params, A, RA, O) qbounds A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H _ h
    exact BUUC_ll(cloneName, params, A, RA, H) h A_ll

-- EC: have corruu2 := Top.TT.correctness (BUUCI(A)) &m qhcb _ _.
theorem correctness_buuci (mem : VariableAssignment)
    (qbounds : qHT + qHU + 1 ≤ qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  letI := extendGlob A BUUCI (by fp_finite) fvP_BUUCI
  refine T.correctness(cloneName, params, BUUCI, (_)) mem small ?_ ?_
  · -- EC: by move => O;apply (count_buuci A O); [ smt() | apply A_count].
    intro O _
    exact count_buuci(cloneName, params, A, RA, O) qbounds A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H _ h
    exact BUUCI_ll(cloneName, params, A, RA, H) h A_ll

end

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf} with glob RA

section
variable [hT : Footprint.Restricted RA
    restrictions {-T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
      -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco, -T.RO.RO.m, -T.RO.FRO.m}]

variable [Countable ciphertext] [Countable randomness]

theorem cca_to_base_correctness (mem : VariableAssignment)
    (bounds : qHC = qHT + qHU + 2)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] := by
  obtain ⟨hJoined, hj⟩ := combineRestrictions ‹Module.Declared A _› hT
  -- EC: have concuu:= conclusion_cca_pre A &m A_ll.
  have concuu := conclusion_cca_pre(cloneName, params, A, RA) mem A_ll
  -- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
  have corruu1 := correctness_buuc(cloneName, params, A, RA) mem bounds.ge small A_count A_ll
  -- EC: have corruu2 := Top.TT.correctness (BUUCI(A)) &m qhcb _ _.
  have corruu2 := correctness_buuci(cloneName, params, A, RA) mem (by omega) small A_count A_ll
  -- EC: by byequiv => //;proc;inline *;sim.
  rw [corr_copy(cloneName, params, BUUC) mem,
    corr_copy(cloneName, params, BUUCI) mem,
    ow_copy(cloneName, params, BUUOWMod) mem] at concuu
  rw [show ((qHT + qHU + 3 : ℤ) : ℝ) = (qHC : ℝ) + 1 by rw [bounds]; push_cast; ring]
  exact concuu.trans (add_le_add_left (add_le_add (add_le_add_right corruu1 _) corruu2) _)

end

/-! ### Recovery and the two CCA bounds -/

variable [hT : Footprint.Restricted RA ttState]

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

/-- The correctness adversary in the recovery term of both FO_UU bounds. -/
noncomputable abbrev RecoveryCorr :=
  letI g := extendGlob A BUUOWMod (by fp_finite) fvP_BUUOWMod
  letI := declareExtension g hT (by fp_disjoint)
  T.AdvCorr BUUOWMod

-- Both the count and losslessness calls use the combined private region.
theorem recovery_buuowmod (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :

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
  obtain ⟨hJoined, hj⟩ := combineRestrictions ‹Module.Declared A _› hT
  letI := extendGlob A BUUOWMod (by fp_finite) fvP_BUUOWMod
  refine recovery_to_base(cloneName, params, BUUOWMod, (_)) mem qh v0 p0 hc small ?_ ?_
  · -- EC: move => OA OB;apply(count_buuowmod A OA OB).
    intro H _ V _
    exact count_buuowmod(cloneName, params, A, RA, H, V) p0 v0 qh.ge A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H _ V _ _ _ hl
    exact BUUOWMod_ll(cloneName, params, A, RA, H, V) hl A_ll

-- Project the TT correctness restrictions out of the full recovery declaration.
set_option synthInstance.maxSize 1024

/-- FO_UU.ec 1451–1512. The first CCA bound retains the base recovery experiment
for an adversary that selects a query. -/
theorem conclusion (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 1 : ℤ) : ℝ) *
        Pr[ T.Base.OW_CPA(T.BasePKE,T.AdvOW_query(BUUOWMod)).main () @ &mem : §res ] +
      2 * T.Base.eps_msg := by
  -- EC: have concuu:= conclusion_cca_pre A &m A_ll.
  have pre := cca_to_base_correctness mem (by omega) small A_count A_ll
  -- EC: have owcca := Top.TT.conclusion (BUUOWMod(A)) &m 1%r _ qhcb _ _ _.
  have owcca := (recovery_buuowmod mem qh v0 p0 hc small A_count A_ll).1
  -- EC: smt().
  exact pre.trans ((add_le_add_right owcca _).trans (le_of_eq (by ring)))

-- Elaborate the three nested TT applications and the final probability bound together.
set_option maxHeartbeats 600000 in
/-- FO_UU.ec 1516–1573. The two-oracle KEM CCA advantage is bounded by two
base CPA advantages, four correctness terms, the PRF gap and message guessing. -/
theorem conclusion_cpa (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(BUUOWMod))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      2 * ((qHT + qHU + 2 : ℤ) : ℝ) * T.Base.eps_msg := by
  obtain ⟨hJoined, hj⟩ := combineRestrictions ‹Module.Declared A _› hT
  letI := extendGlob A BUUC (by fp_finite) fvP_BUUC
  letI := extendGlob A BUUCI (by fp_finite) fvP_BUUCI
  letI := extendGlob A BUUOWMod (by fp_finite) fvP_BUUOWMod
  -- EC: have concuu:= conclusion_cca_pre A &m A_ll.
  have concuu := conclusion_cca_pre(cloneName, params, A, RA) mem A_ll
  -- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
  have corruu1 := T.correctness(cloneName, params, BUUC, (_)) mem small
    (fun O _ => count_buuc(cloneName, params, A, RA, O) (by omega) A_count)
    (fun H _ h => BUUC_ll(cloneName, params, A, RA, H) h A_ll)
  -- EC: have corruu2 := Top.TT.correctness (BUUCI(A)) &m qhcb _ _.
  have corruu2 := T.correctness(cloneName, params, BUUCI, (_)) mem small
    (fun O _ => count_buuci(cloneName, params, A, RA, O) (by omega) A_count)
    (fun H _ h => BUUCI_ll(cloneName, params, A, RA, H) h A_ll)
  -- EC: have owcca := Top.TT.conclusion_cpa (BUUOWMod(A)) &m 1%r _ qhcb _ _ _;1: smt().
  have bound : qHC = qHT + qHU + 2 := by omega
  have cnt : qH + qP + 1 = qHC := by omega
  have owcca := T.conclusion_cpa(cloneName, params, BUUOWMod, (_)) mem 1 cnt small
    ?spread ?query ?lossless
  case spread => -- EC: by smt(mu_bounded).
    exact fun _ _ _ _ _ => le1_mu _ _
  case query =>
    -- EC: by move => OA OB;apply(count_buuowmod A OA OB);[ smt() | smt() | smt() | apply A_count].
    intro H _ V _
    exact count_buuowmod(cloneName, params, A, RA, H, V) p0 v0 qh.ge A_count
  case lossless => -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H _ V _ _ _ hl
    exact BUUOWMod_ll(cloneName, params, A, RA, H, V) hl A_ll
  -- EC: rewrite qv0 /= in owcca.
  change T.qH = _ at qh
  change T.qV = _ at v0
  change T.qP = _ at p0
  rw [qh,p0,v0] at owcca
  -- EC: by byequiv => //;proc;inline *;sim.
  rw [corr_copy(cloneName, params, BUUC) mem,
    corr_copy(cloneName, params, BUUCI) mem,
    ow_copy(cloneName, params, BUUOWMod) mem] at concuu
  -- EC: smt().
  change T.qHC = _ at bound
  rw [bound] at corruu1 corruu2
  push_cast at corruu1 corruu2 owcca ⊢
  linarith only [concuu, corruu1, corruu2, owcca]

end
end MLKEM.Security.Specification.FO_UU
