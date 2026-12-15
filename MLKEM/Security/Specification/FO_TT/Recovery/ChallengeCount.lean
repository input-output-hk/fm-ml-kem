import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeGame
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))


@[fp_bound] theorem fvP_O_AdvOW : FVP.fvP O_AdvOW ≤
    O_AdvOW.pk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔ RO.RO.m.footprint) := by
  fp_module (Lens.pair O_AdvOW.pk (Lens.pair PKEROM.OW_PCVA.cc RO.RO.m))

theorem RO_count (c : ℤ) :
    equiv[ RO.RO.get (x) ~ RO.RO.get (x) :
      ={x,RO.RO.m} ∧ ((FMap.fdom §RO.RO.m{1}).card : ℤ) = c ==>
      ={res,RO.RO.m} ∧ ((FMap.fdom §RO.RO.m{1}).card : ℤ) ≤ c + 1 ] := by
  -- EC: proc; auto => /> &2 r; rewrite fdom_set fcardU fcard1; smt(fcard_ge0).
  equiv_proc; ec_auto; ec_prep; split
  · apply card_set_bnd
  · omega

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc} with glob RA


variable [Countable ciphertext]

theorem G3_count
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    hoare[ A(AdvH,AdvV).find :
      §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ∧ §RO.RO.m = FMap.empty ==>
      §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ∧
        ((FMap.fdom §RO.RO.m).card : ℤ) ≤ qH + qP ] := by
  -- EC: conseq (: card (fdom RO.RO.m) <= CountO.c_h + CountO.c_pco ==> ...)
  hoare_proc_to_stmt
  hoare_conseq (: _ ==> ((FMap.fdom §RO.RO.m).card : ℤ) ≤ §CountO.c_h + §CountO.c_pco ∧
    (§CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP))
  case post =>
    rintro _ _ _ _ ⟨le,h,v,p⟩
    exact ⟨h,v,p,le.trans (add_le_add h p)⟩
  apply hoare_and
  · hoare_call (: ((FMap.fdom §RO.RO.m).card : ℤ) ≤ §CountO.c_h + §CountO.c_pco)
    · hoare_proc; stmt_inline*; ec_auto
    · hoare_proc; stmt_inline*; ec_auto; ec_prep
      split
      · exact le_trans (card_set_bnd ..) (by omega)
      · omega
    · hoare_proc; stmt_inline*; ec_auto; ec_prep
      split
      · exact le_trans (card_set_bnd ..) (by omega)
      · omega
    · ec_auto; ec_prep; simp
  · have H := @A_count (RO.RO.asRO : Hash) ⟨by fp_finite,by fp_disjoint⟩
      O_AdvOW ⟨by fp_finite,by fp_disjoint⟩
    have hh : AdvH = CountH(RO.RO.asRO) := by rfl
    have hv : AdvV = CountO(O_AdvOW) := by
      rw [CountO.apply_simp]; unfold AdvV
      simp only [AdvV.cvo.apply_simp, AdvV.pco.apply_simp, CountO.apply_simp,
        PKEROM.VA_ORC.cvo.mk_simp, PKEROM.VA_ORC.pco.mk_simp]
    rw [hh,hv]
    hoare_call H
    ec_auto

end
end MLKEM.Security.Specification.FO_TT
