import Zswap.Equivalence.Gaudi.GaudiPKE

/-! The three internal operations preserve global memory. The decapsulation
proof uses the key's stored digest and covers both ciphertext branches. -/

namespace Zswap.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section

variable [Params] [Keccak]

theorem keygen (d z : Seed) :
    procedureDenotation MLKEM.keygen_internal.procedure (d, z) = gaudiResult (Models.Functional.keygen d z) := by
  funext g
  have kc := @callResult _ KPKE.keygen.procedure Models.Functional.KPKE.keygen pkeKeygen
  rw [procedureDenotation]
  simp only [MLKEM.keygen_internal.procedure, KPKE.keygen, Module.procedure_proc',
    ProcedureWithHoles.initLocals, VariableAssignment.setParams, seq, assign, kc,
    liftSet, setPair, evalLens, readInit, Lens.set_get,
    SubProbability.pure_bind]
  unfold Models.Functional.keygen
  cases Models.Functional.KPKE.keygen d <;>
    simp only [writeResult, SubProbability.bot_bind, SubProbability.bot_hbind,
      SubProbability.pure_bind, SubProbability.pure_hbind, liftSet, setPair, globals, Lens.set_get,
      Lens.get_of_disjoint_set] <;> rfl

theorem encapsulate (pk : PublicKey) (m : Seed) :
    procedureDenotation MLKEM.encaps_internal.procedure (pk, m) = gaudiResult (Models.Functional.encapsulate pk m) := by
  funext g
  have ec := @callResult _ KPKE.encrypt.procedure
    (fun a : PublicKey × Seed × Seed => Models.Functional.KPKE.encrypt a.1 a.2.1 a.2.2)
    (fun _ => encrypt _ _ _)
  rw [procedureDenotation]
  simp (disch := (dsimp; decide)) only [MLKEM.encaps_internal.procedure, KPKE.encrypt,
    Module.procedure_proc',
    ProcedureWithHoles.initLocals, VariableAssignment.setParams, seq, assign, ec,
    liftSet, setPair, evalLens, readInit, readOther, Lens.set_get, Lens.get_of_disjoint_set,
    SubProbability.pure_bind]
  unfold Models.Functional.encapsulate
  cases gMhpk m (hPk pk) with
  | mk key r =>
    cases he : Models.Functional.KPKE.encrypt pk m r <;>
      simp only [he, writeResult, SubProbability.bot_hbind, SubProbability.pure_hbind, liftSet,
        globals, Lens.set_get, Lens.get_of_disjoint_set] <;> rfl

theorem decapsulate (sk : SecretKey) (ct : Ciphertext) :
    procedureDenotation MLKEM.decaps_internal.procedure (ct, sk) = gaudiResult (Models.Functional.decapsulate sk ct) := by
  funext g
  have ec := @callResult _ KPKE.encrypt.procedure
    (fun a : PublicKey × Seed × Seed => Models.Functional.KPKE.encrypt a.1 a.2.1 a.2.2)
    (fun _ => encrypt _ _ _)
  have dc := @callResult _ KPKE.decrypt.procedure
    (fun a : PKVec × Ciphertext => some (Models.Functional.KPKE.decrypt a.1 a.2))
    (fun _ => decrypt _ _)
  obtain ⟨skp, pk, hpk, z⟩ := sk
  rw [procedureDenotation]
  simp (disch := (dsimp; decide)) only [MLKEM.decaps_internal.procedure, KPKE.encrypt, KPKE.decrypt,
    Module.procedure_proc', ProcedureWithHoles.initLocals, VariableAssignment.setParams,
    seq, assign, ec, dc, liftSet, setPair, evalLens, readInit, readOther, Lens.set_get,
    Lens.get_of_disjoint_set, SubProbability.pure_bind, iteRun, skipRun, writeResult]
  unfold Models.Functional.decapsulate
  dsimp only
  cases gMhpk (Models.Functional.KPKE.decrypt skp ct) hpk with
  | mk key r =>
    cases Models.Functional.KPKE.encrypt pk (Models.Functional.KPKE.decrypt skp ct) r with
    | none =>
      simp only [SubProbability.bot_bind, SubProbability.bot_hbind]
      rfl
    | some expected =>
      simp (disch := (dsimp; decide)) only [SubProbability.pure_bind, Lens.set_get,
        Lens.get_of_disjoint_set, readInit, readOther, Option.bind_some, Option.bind_eq_bind]
      split <;> simp only [SubProbability.pure_hbind, globals, Lens.get_of_disjoint_set, Lens.set_get]
      all_goals rfl

end
end Zswap.Equivalence.Gaudi

namespace Zswap.Equivalence
open Models.Gaudi GaudisCrypt

theorem gaudiToPure [Params] [Keccak] : GaudiToPure := by
  constructor
  · simpa only [MLKEM.keygen_internal, Module.procedure_proc'] using Gaudi.keygen
  · simpa only [MLKEM.encaps_internal, Module.procedure_proc'] using Gaudi.encapsulate
  · simpa only [MLKEM.decaps_internal, Module.procedure_proc'] using Gaudi.decapsulate

end Zswap.Equivalence
