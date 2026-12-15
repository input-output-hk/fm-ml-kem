import Zswap.Security.Specification.FO_TT.Recovery.ChallengeCount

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

-- EC: local clone import PlugAndPray as PAP1 ...
clone Zswap.Security.Specification.PlugAndPray as PAP1 with
  type tval <- ℤ, type tin <- Unit, type tres <- Bool,
  op indices <- range 0 (max 1 (qH + qP))
  proof * by
    have h : (0 : ℤ) ∈ range 0 (max 1 (qH + qP)) := by rw [mem_range]; omega
    intro e
    rw [e] at h
    exact List.not_mem_nil h

abbrev NullaryBool := procmod () → Bool

module WithUnitBool using (G : NullaryBool) : PAP1.Game {
  proc main (_u : Unit) : Bool {
    var b : Bool;
    b <- call G ();
    return $b
  };
}

noncomputable abbrev Logged3 (A : PKEROM.PCVA_ADV) : PAP1.Game :=
  Module.app WithUnitBool (G3(A).main)

noncomputable def phi3 (g : VariableAssignment) (_ : Bool) : Prop :=
  dec (PKEROM.OW_PCVA.sk.get g).2 (PKEROM.OW_PCVA.cc.get g) = some (Gm.m.get g) ∧
    FMap.dom (RO.RO.m.get g) (Gm.m.get g)

noncomputable def psi3 (g : VariableAssignment) (_ : Bool) : ℤ :=
  let i := GaudisCrypt.EC.find (pred1 (Gm.m.get g)) (FSet.elems (FMap.fdom (RO.RO.m.get g)))
  if 0 ≤ i ∧ i < qH + qP then i else 0

theorem G3_guess (A : PKEROM.PCVA_ADV) (mem : VariableAssignment) (hn : 0 < qH + qP) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] =
    ((qH + qP : ℤ) : ℝ) * Pr[ PAP1.Guess((Logged3 A)).main (()) @ &mem :
      phi3 §allGlobals (§res).2 ∧ (§res).1 = psi3 §allGlobals (§res).2 ] := by
  -- EC: have := PAP1.PBound G3 phi psi tt &m _.
  have e : Pr[ G3(A).main () @ &mem : phi3 §allGlobals §res ] =
      Pr[ Logged3(A).main (()) @ &mem : phi3 §allGlobals §res ] := by
    byequiv
    equiv_proc_to_stmt; stmt_inline{2} 0; equiv_sim
  refine e.trans ?_
  rw [PAP1.PBound_mult (Logged3 A) phi3 psi3 () mem]
  · have hc : PAP1.card = qH + qP := by
      change size (undup (range 0 (max 1 (qH + qP)))) = _
      rw [undup_range, size_range]
      omega
    rw [hc]
  · intro g o _
    change psi3 g o ∈ range 0 (max 1 (qH + qP))
    rw [mem_range]
    unfold psi3; dsimp only; split <;> omega

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc} with glob RA

variable [Countable ciphertext]

-- Normalize the three counted callbacks under a shared state invariant.
set_option maxHeartbeats 600000 in
theorem G3_find :
    equiv[ A(AdvH,AdvV).find (pk,c) ~ A(AdvH,AdvV).find (pk,c) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.cc, O_AdvOW.pk, RO.RO.m, CountO.c_h,
        CountO.c_cvo, CountO.c_pco} ∧
        §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2} ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.cc, O_AdvOW.pk, RO.RO.m, CountO.c_h,
        CountO.c_cvo, CountO.c_pco} ∧
        §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2} ] := by
  equiv_proc_to_stmt
  equiv_call (_ : ={PKEROM.OW_PCVA.cc, O_AdvOW.pk, RO.RO.m, CountO.c_h,
        CountO.c_cvo, CountO.c_pco} ∧
        §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2})
  · equiv_proc; stmt_inline*; ec_auto; intros; simp only [ite_self]; grind
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep; grind
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep
  ec_auto

theorem G3_Adv_queryA
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    equiv[ A(AdvH,AdvV).find (pk,c) ~ A(AdvH,AdvV).find (pk,c) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.cc, O_AdvOW.pk, RO.RO.m, CountO.c_h,
        CountO.c_cvo, CountO.c_pco} ∧
        §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2} ∧
        (§CountO.c_h{1} = 0 ∧ §CountO.c_cvo{1} = 0 ∧ §CountO.c_pco{1} = 0 ∧
          §RO.RO.m{1} = FMap.empty) ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.cc, O_AdvOW.pk, RO.RO.m, CountO.c_h,
        CountO.c_cvo, CountO.c_pco} ∧
        §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2} ∧
        (§CountO.c_h{1} ≤ qH ∧ §CountO.c_cvo{1} ≤ qV ∧ §CountO.c_pco{1} ≤ qP ∧
          ((FMap.fdom §RO.RO.m{1}).card : ℤ) ≤ qH + qP) ] := by
  -- EC: conseq ... (A_count (<:RO.RO) (<:O_AdvOW)) => />.
  refine prhlProc_conseq (prhlProc_and_hoare_left G3_find (G3_count A_count)) ?_ ?_
  · rintro _ _ _ _ ⟨eq,a,b,cc,h⟩; exact ⟨⟨eq,a,b,cc⟩,h⟩
  · rintro _ _ _ _ ⟨⟨eq,a,b,cc⟩,h⟩; exact ⟨eq,a,b,cc,h⟩

end
end Zswap.Security.Specification.FO_TT
