import MLKEM.Equivalence.Complete

/-! Gaudi's checked wrappers guard the internal operations with the
corresponding validator. A failed key check returns a flag and zeros. -/

namespace MLKEM.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt

variable [Params] [Keccak]

theorem checkedEncapsulate (pk : PublicKey) (m : Seed) :
    procedureDenotation MLKEM.encaps_derand.procedure (pk, m) =
      gaudiResult (if checkEk pk then (Models.Functional.encapsulate pk m).map (fun p => (true, p))
        else some (false, ctZero, ssZero)) := by
  funext g
  have ec := @callResult _ MLKEM.encaps_internal.procedure
    (fun a : PublicKey × Seed => Models.Functional.encapsulate a.1 a.2) (fun _ => encapsulate _ _)
  rw [procedureDenotation]
  simp (disch := (dsimp; decide)) only [MLKEM.encaps_derand.procedure, MLKEM.encaps_internal,
    Module.procedure_proc', ProcedureWithHoles.initLocals, VariableAssignment.setParams,
    seq, assign, ec, liftSet, setPair, evalLens, readInit, readOther, Lens.set_get,
    Lens.get_of_disjoint_set, SubProbability.pure_bind, iteRun, skipRun]
  cases checkEk pk <;> cases Models.Functional.encapsulate pk m <;>
    simp (disch := (dsimp; decide)) only [Bool.false_eq_true, if_false, if_true,
      writeResult, SubProbability.bot_hbind, SubProbability.pure_hbind, liftSet, setPair,
      globals, Lens.set_get, Lens.get_of_disjoint_set] <;> rfl

theorem checkedDecapsulate (sk : SecretKey) (ct : Ciphertext) :
    procedureDenotation MLKEM.decaps.procedure (ct, sk) =
      gaudiResult (if checkDk sk then (Models.Functional.decapsulate sk ct).map (fun s => (true, s))
        else some (false, ssZero)) := by
  funext g
  have dc := @callResult _ MLKEM.decaps_internal.procedure
    (fun a : Ciphertext × SecretKey => Models.Functional.decapsulate a.2 a.1) (fun _ => decapsulate _ _)
  rw [procedureDenotation]
  simp (disch := (dsimp; decide)) only [MLKEM.decaps.procedure, MLKEM.decaps_internal,
    Module.procedure_proc', ProcedureWithHoles.initLocals, VariableAssignment.setParams,
    seq, assign, dc, liftSet, evalLens, readInit, readOther, Lens.set_get,
    Lens.get_of_disjoint_set, SubProbability.pure_bind, iteRun, skipRun]
  cases checkDk sk <;> cases Models.Functional.decapsulate sk ct <;>
    simp (disch := (dsimp; decide)) only [Bool.false_eq_true, if_false, if_true,
      writeResult, SubProbability.bot_hbind, SubProbability.pure_hbind, liftSet,
      globals, Lens.set_get, Lens.get_of_disjoint_set] <;> rfl

end MLKEM.Equivalence.Gaudi

namespace MLKEM.Equivalence
open Models.Gaudi Statements Libcrux GaudisCrypt Aeneas.Std
open Models.Libcrux.types

variable [p : Params]

/-- Sequence the two extracted calls, using Gaudi's convention on invalid keys. -/
noncomputable def checkedEncaps (pk : MlKemPublicKey (portable p).ekSize)
    (m : Buffer 32#usize) :
    Result (Bool × MlKemCiphertext (portable p).ctSize × Buffer 32#usize) := do
  let ok ← (portable p).checkEk pk
  if ok then
    let out ← (portable p).encaps pk m
    .ok (true, out)
  else
    .ok (false, (portable p).packCt ctZero, packSeed ssZero)

noncomputable def checkedDecaps (sk : MlKemPrivateKey (portable p).dkSize)
    (ct : MlKemCiphertext (portable p).ctSize) : Result (Bool × Buffer 32#usize) := do
  let ok ← (portable p).checkDk sk ct
  if ok then
    let out ← (portable p).decaps sk ct
    .ok (true, out)
  else
    .ok (false, packSeed ssZero)

variable [Keccak]

theorem checkedEncapsulate (h : HashAgreement) (pk : PublicKey) (m : Seed) :
    Agrees (fun r : Bool × Ciphertext × Seed =>
        (r.1, (portable p).packCt r.2.1, packSeed r.2.2))
      (checkedEncaps ((portable p).packEk pk) (packSeed m))
      (procedureDenotation (Module.Proc.procedure MLKEM.encaps_derand) (pk,m)) := by
  simp only [MLKEM.encaps_derand, Module.procedure_proc']
  refine agreeViaPure ?_ (Gaudi.checkedEncapsulate pk m)
  unfold checkedEncaps
  rw [validatePublicKey pk, bind_ok, Models.Functional.validatePublicKey]
  cases checkEk pk
  · rfl
  · simp only [if_true, rustToPure.encapsulate h]
    cases Models.Functional.encapsulate pk m <;> simp [rustResult]

theorem checkedDecapsulate (h : HashAgreement) (sk : SecretKey) (ct : Ciphertext) :
    Agrees (fun r : Bool × Seed => (r.1, packSeed r.2))
      (checkedDecaps ((portable p).packDk sk) ((portable p).packCt ct))
      (procedureDenotation (Module.Proc.procedure MLKEM.decaps) (ct,sk)) := by
  simp only [MLKEM.decaps, Module.procedure_proc']
  refine agreeViaPure ?_ (Gaudi.checkedDecapsulate sk ct)
  unfold checkedDecaps
  rw [validatePrivateKey h.h sk ct, bind_ok, Models.Functional.validatePrivateKey]
  cases checkDk sk
  · rfl
  · simp only [if_true, rustToPure.decapsulate h]
    cases Models.Functional.decapsulate sk ct <;> simp [rustResult]

end MLKEM.Equivalence
