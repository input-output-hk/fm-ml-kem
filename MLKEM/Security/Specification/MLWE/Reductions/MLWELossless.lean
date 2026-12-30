import MLKEM.Security.Specification.MLWE.Reductions.MLWEAdversaries

/-! MLWE_PKE_Hash.ec, conclusion. Discharge losslessness for the two
CPA guesses and three oracle-based find procedures under A_ll. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 30000

section
variable (B : T.PKEROM.PCVA_ADV) [Module.Declared B ttState]
variable (Z : Module.Varset) [Module.Declared Z ttState]

-- The two CPA guesses run the same recovery procedure with the same oracles.
theorem recovery_trials_ll
    (B_ll : ∀ (O <: T.Hash {-B,-Z}), ∀ (V <: T.PKEROM.VA_ORC {-B,-Z}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless B(O,V).find) :
    islossless T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(B))).guess ∧
    (0 < qH + qP → islossless T.Base.OWvsIND.Bowl(T.AdvOWL_query(B)).guess) ∧
    islossless T.B(RecoveryAdversary,T.RO.RO.asRO).find := by
  have find := T.Adv_find_ll(B, Z) (fun O _ V _ => B_ll(O,V))
  refine ⟨?_, ?_, ?_⟩
  · islossless; exact find
  · intro hn
    have hj := dinter_ll 0 (qH + qP - 1) (by omega)
    islossless; exact find
  · apply corr_find_ll(RecoveryAdversary)
    islossless
    apply B_ll((_), (_)) <;> islossless

end

variable [Countable ciphertext]

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A uuState] [Module.Declared A ttState]
variable (Z : Module.Varset) [Module.Declared Z uuState] [Module.Declared Z ttState]
attribute [local instance] ow_declared

theorem two_oracle_trials_ll (A_ll : CCAx2Lossless(A, Z)) :
    islossless T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod))).guess ∧
    (0 < qH + qP → islossless T.Base.OWvsIND.Bowl(T.AdvOWL_query(BUUOWMod)).guess) ∧
    islossless T.B(BUUC,T.RO.RO.asRO).find ∧
    islossless T.B(BUUCI,T.RO.RO.asRO).find ∧
    islossless T.B(RecoveryCorr,T.RO.RO.asRO).find := by
  haveI : Module.Declared Z countState := by fp_disjoint
  haveI : Module.Declared A countState := by fp_disjoint
  obtain ⟨ind, owl, corr⟩ := recovery_trials_ll(BUUOWMod, (Module.varset ((by ec_region A, Z) ∪ owGlobals)))
    (by
      intro H0 _ V0 _ _ _ hl
      exact BUUOWMod_ll(H0, V0) hl A_ll)
  refine ⟨ind, owl, ?_, ?_, corr⟩
  · apply corr_find_ll(BUUC)
    exact BUUC_ll(T.CO1(T.RO.RO.asRO)) T.CO1_lossless A_ll
  · apply corr_find_ll(BUUCI)
    exact BUUCI_ll(T.CO1(T.RO.RO.asRO)) T.CO1_lossless A_ll

end

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

attribute [local instance] adapter_declared adapter_restricted

variable (A : KEMROM.CCA_ADV) (RA : Finset VariableName) (state : AdversaryState A RA)

theorem reductions_ll
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    with_adversary state =>
    islossless RIND.guess ∧ (0 < qH + qP → islossless ROWLq.guess) ∧
    islossless RC.find ∧ islossless RCI.find ∧ islossless RCorr.find := by
  obtain ⟨ha, hu, ht⟩ := state.declarations
  obtain ⟨_, hg, hr, hru, hrt⟩ := state
  refine two_oracle_trials_ll(B1x2, (Module.varset ((by ec_region A, RA) ∪ adapterGlobals))) ?_
  intro H _ D _ od h1 h2
  exact B1x2_ll((Module.varset RA), H, D) od h1 h2 (fun H _ D _ => A_ll(H,D))

end MLKEM.Security.Specification.FO_UU
