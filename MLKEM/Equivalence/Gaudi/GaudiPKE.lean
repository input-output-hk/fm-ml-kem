import MLKEM.Equivalence.Gaudi.GaudiMatrix

/-! The three deterministic K-PKE procedures use the shared pure
arithmetic. Only the call to matrix generation can lose mass. -/

namespace MLKEM.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section

variable [Params] [Keccak]

theorem pkeKeygen (d : Seed) :
    procedureDenotation KPKE.keygen.procedure d = gaudiResult (Models.Functional.KPKE.keygen d) := by
  funext g
  have mc := @callResult _ KPKE.matrix.procedure
    (fun a : Seed × Bool => Models.Functional.matrix a.1 a.2) (fun _ => matrix _ _)
  rw [procedureDenotation]
  simp (disch := (dsimp; decide)) only [KPKE.keygen.procedure, KPKE.matrix, Module.procedure_proc',
    ProcedureWithHoles.initLocals, VariableAssignment.setParams, seq, assign, mc,
    liftSet, setPair, evalLens, readInit, Lens.set_get, Lens.get_of_disjoint_set,
    SubProbability.pure_bind]
  unfold Models.Functional.KPKE.keygen
  cases h : gCoinsDS d with
  | mk rho sigma =>
    cases hm : Models.Functional.matrix rho false <;>
      simp only [hm, writeResult, SubProbability.bot_bind, SubProbability.bot_hbind,
        SubProbability.pure_bind, SubProbability.pure_hbind, liftSet, globals, Lens.set_get,
        Lens.get_of_disjoint_set] <;> rfl

theorem encrypt (pk : PublicKey) (m r : Seed) :
    procedureDenotation KPKE.encrypt.procedure (pk, m, r) = gaudiResult (Models.Functional.KPKE.encrypt pk m r) := by
  funext g
  have mc := @callResult _ KPKE.matrix.procedure
    (fun a : Seed × Bool => Models.Functional.matrix a.1 a.2) (fun _ => matrix _ _)
  rw [procedureDenotation]
  simp (disch := (dsimp; decide)) only [KPKE.encrypt.procedure, KPKE.matrix, Module.procedure_proc',
    ProcedureWithHoles.initLocals, VariableAssignment.setParams, seq, assign, mc,
    liftSet, setPair, evalLens, readInit, readOther, Lens.set_get, Lens.get_of_disjoint_set,
    SubProbability.pure_bind]
  unfold Models.Functional.KPKE.encrypt
  cases Models.Functional.matrix pk.2 true <;>
    simp (disch := (dsimp; decide)) only [writeResult, SubProbability.bot_bind, SubProbability.bot_hbind,
      SubProbability.pure_bind, SubProbability.pure_hbind, liftSet, globals, Lens.set_get,
      Lens.get_of_disjoint_set, readInit, readOther] <;> rfl

omit [Keccak] in
theorem decrypt (sk : PKVec) (ct : Ciphertext) :
    procedureDenotation KPKE.decrypt.procedure (sk, ct) = pure (Models.Functional.KPKE.decrypt sk ct) := by
  funext g
  simp (disch := (dsimp; decide)) only [ProcedureWithHoles.initLocals, VariableAssignment.setParams,
    readInit, globals, readOther, procedureDenotation, KPKE.decrypt.procedure, seq, assign, liftSet, setPair,
    evalLens, SubProbability.pure_bind, SubProbability.pure_hbind,
    Lens.set_get, Lens.get_of_disjoint_set, ProgramDenotation.pure_apply]
  rfl

end
end MLKEM.Equivalence.Gaudi
