import MLKEM.Security.Specification.Security768
import MLKEM.Security.Specification.Security1024

/-! Specialize the actual security binder to EasyCrypt's direct exclusions.
Keep the continuation and all seven reductions so this checks their identity too. -/

set_option ec.strict true
-- Check the named sets against the pre-migration declarations. The EasyCrypt
-- test reads the right sides and checks their public names in both directions.
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace MLKEM.Tests.Security
open GaudisCrypt

/-- Instantiating Z with the old upper bound preserves the excluded
region, including any counters. Take counters = ∅ for losslessness. -/
theorem oracle_region {M : Type 1} [IsModule M] (A : M) (RA counters : Finset VariableName)
    (hg : globalsOfModule A ⊆ RA) :
    counters ∪ globalsOfModule A ∪ globalsOfModule (Module.varset RA) = counters ∪ RA := by
  rw [globalsOfModule_varset, Finset.union_assoc, Finset.union_eq_right.mpr hg]

#print axioms oracle_region

end MLKEM.Tests.Security

namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

example : correctnessVars = (by
    ec_region RO.RO.m, RO.FRO.m, CO1.pk, CO1.sk, CO1.counter, CO1.i, CO1.queried, CO1.bad) := by
  apply Finset.Subset.antisymm <;> fp_disjoint

example : conclusionVars = (by
    ec_region RO.RO.m, RO.FRO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, CountO.c_h,
      CountO.c_cvo, CountO.c_pco, Gm.m, Gm.r, Gm.log, Gm.bad_corr, Hybrid0.Count.c,
      Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0, O_AdvOW.pk, Base.OW_CPA.pk, Base.OW_CPA.sk,
      Base.OW_CPA.m, Base.OW_CPA.m', Base.OW_CPA.cc, Orclb1.bad, H_bad_.c, CO1.pk, CO1.sk,
      CO1.counter, CO1.i, CO1.queried, CO1.bad) := by
  apply Finset.Subset.antisymm <;> fp_disjoint

example : tightVars = (by
    ec_region RO.RO.m, RO.FRO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, CountO.c_h,
      CountO.c_cvo, CountO.c_pco, Gm.m, Gm.r, Gm.log, Gm.bad_corr, Hybrid0.Count.c,
      Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0, O_AdvOW.pk, Base.OW_CPA.pk, Base.OW_CPA.sk,
      Base.OW_CPA.m, Base.OW_CPA.m', Base.OW_CPA.cc, Orclb1.bad, H_bad_.c, Base.OWL_CPA.pk,
      Base.OWL_CPA.sk, Base.OWL_CPA.m, Base.OWL_CPA.cc, Base.OWL_CPA.l, Base.OWvsIND.Bowl.m0,
      Base.OWvsIND.Bowl.m1, Base.OWvsIND.Bowl.pk, Base.OWvsIND.Bowl.l, Base.BOWp.m'', CO1.pk,
      CO1.sk, CO1.counter, CO1.i, CO1.queried, CO1.bad) := by
  apply Finset.Subset.antisymm <;> fp_disjoint

end MLKEM.Security.Specification.FO_TT

namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

example : adapterState = (by
    ec_region B1x2.hash, CountH.c_h, RO.RO.m, CountHx2.c_ht, CountHx2.c_hu, KEMROMx2.CCA.sk,
      KEMROMx2.CCA.cstar, KEMROM.CCA.sk, KEMROM.CCA.cstar, RO1.RO.m, RO1.FRO.m, RO2.FRO.m,
      RO2.RO.m) := by
  apply Finset.Subset.antisymm <;> fp_disjoint

example : uuState = (by
    ec_region KEMROMx2.CCA.sk, KEMROMx2.CCA.cstar, RO1.RO.m, RO1.FRO.m, RO2.RO.m, J.PRF.k,
      J.RF.m, FunRO.f, UU2.lD, H1.bad, H2.merr, H2.invert, H2.mtgt, CountHx2.c_ht,
      CountHx2.c_hu, T.PKEROM.OW_PCVA.sk, T.PKEROM.OW_PCVA.cc, H2BOWMod.crd, H2BOWMod.mf) := by
  apply Finset.Subset.antisymm <;> fp_disjoint

example : ttState = (by
    ec_region T.RO.RO.m, T.RO.FRO.m, T.PKEROM.OW_PCVA.sk, T.PKEROM.OW_PCVA.cc, T.CountO.c_h,
      T.CountO.c_cvo, T.CountO.c_pco, T.Gm.m, T.Gm.r, T.Gm.log, T.Gm.bad_corr,
      T.Hybrid0.Count.c, T.Hybrid0.HybOrcl.l, T.Hybrid0.HybOrcl.l0, T.O_AdvOW.pk,
      T.Base.OW_CPA.pk, T.Base.OW_CPA.sk, T.Base.OW_CPA.m, T.Base.OW_CPA.m', T.Base.OW_CPA.cc,
      T.Orclb1.bad, T.H_bad_.c, T.Base.OWL_CPA.pk, T.Base.OWL_CPA.sk, T.Base.OWL_CPA.m,
      T.Base.OWL_CPA.cc, T.Base.OWL_CPA.l, T.Base.OWvsIND.Bowl.m0, T.Base.OWvsIND.Bowl.m1,
      T.Base.OWvsIND.Bowl.pk, T.Base.OWvsIND.Bowl.l, T.Base.BOWp.m'', T.CO1.pk, T.CO1.sk,
      T.CO1.counter, T.CO1.i, T.CO1.queried, T.CO1.bad) := by
  apply Finset.Subset.antisymm <;> fp_disjoint

/-- Allowing a region containing the adversary's globals admits exactly
the same adversaries as direct disjointness, for any private game state. -/
theorem admits_iff_direct (A : KEMROM.CCA_ADV) (game : Finset VariableName) :
    (∃ RA, AdversaryState A RA ∧ Disjoint RA game) ↔
      Module.Declared A adapterState ∧ Module.Declared A uuState ∧
      Module.Declared A ttState ∧ Module.Declared A game := by
  constructor
  · rintro ⟨_, st, priv⟩
    exact ⟨st.declared, st.uuDeclared, st.ttDeclared, ⟨Disjoint.mono_left st.globals priv⟩⟩
  · rintro ⟨ha, hu, ht, priv⟩
    exact ⟨globalsOfModule A,
      ⟨ha, Finset.Subset.refl _, ha.restr, hu.restr, ht.restr⟩, priv.restr⟩

#print axioms admits_iff_direct

/-- Expand the five old conditions independently of AdversaryState.
This checks both directions for every region, including strict supersets. -/
theorem applies_iff_region (qHK : ℤ)
    (P : KEMROM.CCA_ADV → Finset VariableName →
      Security.Specification.Reductions pkey skey plaintext ciphertext → Prop) :
    Applies qHK P ↔
    ∀ (A : KEMROM.CCA_ADV) (RA : Finset VariableName)
    [Module.Declared A adapterState]
    (hg : globalsOfModule A ⊆ RA) (_ : Disjoint RA adapterState)
    (hu : Disjoint RA uuState) (ht : Disjoint RA ttState)
    (_count : ∀ (H0 <: KHash {-CountH.c_h,-RA}), ∀ (D <: KDec {-CountH.c_h,-RA}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ])
    (_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess),
    letI : Module.Declared A uuState := ⟨Disjoint.mono_left hg hu⟩
    letI : Module.Declared A ttState := ⟨Disjoint.mono_left hg ht⟩
    P A RA {
      rowq := T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))
      row := ROW
      rcorr := RCorr
      rci := RCI
      rc := RC
      rind := RIND
      rowlq := ROWLq
      rejection := fun mem =>
        |Pr[ J.IND(J.PRF,K_D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,K_D).main () @ &mem : §res ]|
    } := by
  constructor
  · intro h A RA ha hg hr hu ht
    exact h A RA ⟨ha, hg, hr, hu, ht⟩
  · intro h A RA st
    exact @h A RA st.declared st.globals st.restricted st.uu st.tt

#print axioms applies_iff_region

theorem applies_with_direct_exclusions (qHK : ℤ)
    (P : KEMROM.CCA_ADV → Finset VariableName →
      Security.Specification.Reductions pkey skey plaintext ciphertext → Prop)
    (h : Applies qHK P)
    (A : KEMROM.CCA_ADV)
    [ha : Module.Declared A adapterState]
    [hu : Module.Declared A uuState]
    [ht : Module.Declared A ttState]
    (count : ∀ (H0 <: KHash {-CountH.c_h,-A}), ∀ (D <: KDec {-CountH.c_h,-A}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ])
    (ll : ∀ (H0 <: KHash {-A}), ∀ (D <: KDec {-A}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    P A (globalsOfModule A) {
      rowq := T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))
      row := ROW
      rcorr := RCorr
      rci := RCI
      rc := RC
      rind := RIND
      rowlq := ROWLq
      rejection := fun mem =>
        |Pr[ J.IND(J.PRF,K_D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,K_D).main () @ &mem : §res ]|
    } := by
  unfold Applies at h
  exact h A (globalsOfModule A) ⟨ha, Finset.Subset.refl _, ha.restr, hu.restr, ht.restr⟩ count ll

#print axioms applies_with_direct_exclusions

end MLKEM.Security.Specification.FO_UU

open MLKEM.Security.Specification
#print axioms Security768.mlkem768_secure
#print axioms Security1024.mlkem1024_secure
#print axioms Security768.compact
#print axioms Security1024.compact
#print axioms Concrete.mlkem768_secure
#print axioms Concrete.mlkem1024_secure
