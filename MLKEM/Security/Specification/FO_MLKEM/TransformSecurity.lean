import MLKEM.Security.Specification.FO_MLKEM.SameScheme
import MLKEM.Security.Specification.FO_UU.CCAConclusion

set_option ec.strict true
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 1200000
namespace MLKEM.Security.Specification

/-- Bring the private region of the declared adversary into scope for
the reduction modules in an expanded security statement. -/
scoped macro "with_adversary " st:ident " => " body:term : term =>
  `(letI := ($st).declared
    letI := ($st).uuDeclared
    letI := ($st).ttDeclared
    $body)

namespace FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

/-- Globals of the single-oracle game and its two-oracle adapter. -/
noncomputable abbrev adapterState : Finset VariableName := by
  ec_region B1x2.hash, CountH.c_h, RO.RO.m, CountHx2.c_ht, CountHx2.c_hu,
    KEMROMx2.CCA.sk, KEMROMx2.CCA.cstar, KEMROM.CCA.sk, KEMROM.CCA.cstar, RO1.RO.m,
    RO1.FRO.m, RO2.FRO.m, RO2.RO.m

/-- Keep the full region quantified by the public security statements.
Its inclusion and three disjointness conditions are explicit. -/
structure AdversaryState (A : KEMROM.CCA_ADV) (RA : Finset VariableName) : Prop where
  declared : Module.Declared A adapterState
  globals : globalsOfModule A ⊆ RA
  restricted : Disjoint RA adapterState
  uu : Disjoint RA uuState
  tt : Disjoint RA ttState

namespace AdversaryState
variable {cloneName params}
variable {A : KEMROM.CCA_ADV} {RA : Finset VariableName} (st : AdversaryState A RA)

include st

theorem excludes {S : Finset VariableName} (h : Disjoint RA S) : Module.Declared A S :=
  declared_of_region RA st.globals h

theorem uuDeclared : Module.Declared A uuState := st.excludes st.uu

theorem ttDeclared : Module.Declared A ttState := st.excludes st.tt

theorem declarations :
    Module.Declared A adapterState ∧ Module.Declared A uuState ∧ Module.Declared A ttState :=
  ⟨st.declared, st.uuDeclared, st.ttDeclared⟩

end AdversaryState

section
variable (A : KEMROM.CCA_ADV) [Module.Declared A adapterState]
  [hu : Module.Declared A uuState] [ht : Module.Declared A ttState]

noncomputable abbrev adapterGlobals : Finset VariableName :=
  by ec_region B1x2.hash, CountH.c_h, RO.RO.m

omit ht in
theorem adapter_declared : Module.Declared B1x2 uuState :=
  declared_of_region (globalsOfModule A ∪ adapterGlobals)

omit hu in
theorem adapter_restricted : Module.Declared B1x2 ttState :=
  declared_of_region (globalsOfModule A ∪ adapterGlobals)

attribute [local instance] adapter_declared adapter_restricted

noncomputable abbrev K_D := D B1x2
noncomputable abbrev K_BUUC := BUUC B1x2
noncomputable abbrev K_BUUCI := BUUCI B1x2
noncomputable abbrev K_BUUOWMod := BUUOWMod B1x2

noncomputable abbrev K_RecoveryCorr := RecoveryCorr B1x2

end

section
attribute [local instance] adapter_declared adapter_restricted
variable (A : KEMROM.CCA_ADV) (RA : Finset VariableName) (state : AdversaryState A RA)

variable [Countable pkey] [Countable skey] [Countable ciphertext]
  [Countable randomness] [Countable key] [Countable pkhash]

include state in
/-- FO_MLKEM.ec, conclusion_fo_mlkem. IND-CCA reduction for a single
random oracle indexed by the plaintext and the public key hash. -/
theorem conclusion_fo_mlkem (mem : VariableAssignment) (qHK : ℤ)
    (qt : qHT = qHK) (qu : qHU = qHK)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H0 <: KHash {-CountH.c_h,-RA}),
      ∀ (D <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountH.c_h,-RA}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ])
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    with_adversary state =>
    |Pr[ KEMROM.CCA(RO.RO.asRO,FO_K,A).main () @ &mem : §res ] - 1/2| ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(K_BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(K_BUUOWMod))).main () @ &mem : §res ] - 1/2| +
      ((2 * qHK + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(K_BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((2 * qHK + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(K_BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((2 * qHK + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(K_RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(K_BUUOWMod))).main () @ &mem : §res ] +
      |Pr[ J.IND(J.PRF,K_D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,K_D).main () @ &mem : §res ]| +
      2 * ((2 * qHK + 2 : ℤ) : ℝ) * T.Base.eps_msg := by
  -- EC: have := Top.UU.conclusion_cpa (B1x2(A)) &m qHv qV0 qP0 qHCv pHCsmall _ _.
  dsimp only
  obtain ⟨ha, hg, hr, hu, ht⟩ := state
  haveI : Module.Declared A uuState := ⟨Disjoint.mono_left hg hu⟩
  haveI : Module.Declared A ttState := ⟨Disjoint.mono_left hg ht⟩
  rw [← same_scheme mem]
  have sum : qHT + qHU = 2 * qHK := by rw [qt,qu,two_mul]
  rw [← sum]
  -- Preserve the entire caller region. B1x2 may use only part of it.
  refine conclusion_cpa(B1x2, (Module.varset ((by ec_region A, RA) ∪ adapterGlobals)))
    mem qh v0 p0 hc small ?_ ?_
  · -- EC: move => RO O;apply (countB1x2 RO O qHTHK qHUHK A_count) => //.
    intro H0 _ O0 _
    exact countB1x2((Module.varset RA), H0, O0) qHK qt qu (fun H _ D _ => A_count(H,D))
  · -- EC: move => H O Odec_ll Hget1_ll Hget2_ll.
    intro H0 _ O0 _ od h1 h2
    exact B1x2_ll((Module.varset RA), H0, O0) od h1 h2 (fun H _ D _ => A_ll(H,D))

end
end FO_UU
end MLKEM.Security.Specification
