import MLKEM.Security.Specification.FO_UU.CCA.CCARecovery

/-! FO_UU.ec 1443–1575. Both CCA proofs apply the correctness bounds for
BUUC and BUUCI and the recovery bound for BUUOWMod in EasyCrypt order.
The first uses OWvsIND on the single-message adversary. The second applies
TT.conclusion_cpa to the list adversary. CCARecovery also proves the
intermediate estimates separately for the audit. -/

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

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll randd_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf} with glob RA

variable [hT : Footprint.Restricted RA ttState]

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

-- Each TT reduction adds its own globals to A's private region.
private abbrev corrRegion := extendGlob A BUUC (bound := fvP_BUUC)
private abbrev corrIRegion := extendGlob A BUUCI (bound := fvP_BUUCI)
private abbrev recoveryRegion :=
  extendGlob A BUUOWMod (bound := fvP_BUUOWMod)

attribute [local instance] corrRegion corrIRegion recoveryRegion
open scoped FO_TT.Recovery
-- The TT applications check the exclusions on each nested reduction.
set_option synthInstance.maxSize 2048

-- Elaborate the three TT applications and OWvsIND in a single proof.
set_option maxHeartbeats 850000 in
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
  obtain ⟨hJoined, hj⟩ := combineRestrictions ‹Module.Declared A _› hT
  letI := declareExtension (recoveryRegion cloneName params A) hT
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
  -- EC: have owcca := Top.TT.conclusion (BUUOWMod(A)) &m 1%r _ qhcb _ _ _;1: smt().
  have bound : qHC = qHT + qHU + 2 := by omega
  have cnt : qH + qP + 1 = qHC := by omega
  have owcca := T.conclusion(cloneName, params, BUUOWMod, (_)) mem 1 cnt small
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
  -- EC: have ow2ind := OWvsIND.ow_ind BasePKE(AdvOW(BUUOWMod(A))) &m _ _ _ _; 1..3: by islossless.
  have ow2ind := T.Base.OWvsIND.ow_ind T.BasePKE (T.AdvOW(BUUOWMod)) mem
    (by islossless) (by islossless) (by islossless) ?find
  case find =>
    -- EC: by proc;inline *;wp;call(:true); islossless.
    islossless
    apply A_ll((_), (_))
    all_goals islossless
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
  linarith only [concuu, corruu1, corruu2, owcca, ow2ind]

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
