import MLKEM.Security.Specification.FO_UU.CCA.CCACounter
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf, -T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
  -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco} with glob RA

variable [Countable ciphertext]
declare module H <: T.Hash {-RA,-CountHx2.c_ht,-CountHx2.c_hu,-T.CountO.c_h,-T.CountO.c_cvo,-T.CountO.c_pco}
declare module V <: T.PKEROM.VA_ORC {-RA,-CountHx2.c_ht,-CountHx2.c_hu,-T.CountO.c_h,-T.CountO.c_cvo,-T.CountO.c_pco}

-- EC: proc(CountO.c_cvo = 0 /\ CountO.c_pco = 0 /\ CountO.c_h <= CountHx2.c_ht + CountHx2.c_hu + 1).
set_option maxHeartbeats 650000 in
theorem count_ow_adv
    (A_count : CCAx2Count(A, RA)) :
    hoare[ A(Counted(H2BOWMod(T.CountH(H))),KEMROMx2.CCA.O(Counted(H2BOWMod(T.CountH(H))),UU2)).guess :
      §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ∧ §T.CountO.c_h ≤ 1 ∧ §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0 ==>
      §T.CountO.c_h ≤ qHT + qHU + 1 ∧ §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0 ] := by
  hoare_proc_to_stmt
  -- EC: conseq (: CountO.c_cvo = 0 /\ CountO.c_pco = 0 /\ CountO.c_h <= ... ==> ...) (A_count ...).
  hoare_conseq (: _ ==> §T.CountO.c_h ≤ §CountHx2.c_ht + §CountHx2.c_hu + 1 ∧
    §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0)
    (: _ ==> §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU)
  case post => rintro _ _ _ _ ⟨⟨le,hv,hp⟩,t,u⟩; exact ⟨by linarith,hv,hp⟩
  · hoare_call (: §T.CountO.c_h ≤ §CountHx2.c_ht + §CountHx2.c_hu + 1 ∧
      §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0)
    · hoare_proc; stmt_inline*; hoare_auto
    · hoare_proc; stmt_inline*; hoare_wp_calls
      hoare_call (: True ==> True) / T.CountO.c_h, T.CountO.c_cvo, T.CountO.c_pco, CountHx2.c_ht, CountHx2.c_hu
      all_goals hoare_auto; ec_progress
    · hoare_proc; stmt_inline*; hoare_wp_calls
      hoare_call (: True ==> True) / T.CountO.c_h, T.CountO.c_cvo, T.CountO.c_pco, CountHx2.c_ht, CountHx2.c_hu
      all_goals hoare_auto; ec_progress
    · hoare_auto; ec_progress
  · -- UU2.dec ignores the hash module. Normalize both applications before the call.
    have hc := A_count(H2BOWMod(T.CountH(H)), KEMROMx2.CCA.O(H1,UU2))
    simp only [KEMROMx2.CCA.O.apply_simp, KEM_ROM_x2.CCA.O.dec.apply_simp,
      UU2.apply_simp, UU2.dec.apply_simp, KEM.Scheme.dec.mk_simp, Counted.apply_simp,
      Counted.get1.apply_simp, Counted.get2.apply_simp, CountHx2.apply_simp,
      KEM_ROM_x2.POracle_x2.get1.mk_simp, KEM_ROM_x2.POracle_x2.get2.mk_simp,
      KEM_ROM_x2.Oracle_x2.vars.mk_simp, KEM_ROM_x2.Oracle_x2.get1.mk_simp,
      KEM_ROM_x2.Oracle_x2.get2.mk_simp] at hc ⊢
    hoare_call hc
    hoare_auto; ec_progress

theorem count_buuowmod (p0 : qP = 0) (v0 : qV = 0) (qbounds : qHT + qHU + 1 ≤ qH)
    (A_count : CCAx2Count(A, RA)) :
    hoare[ BUUOWMod(T.CountH(H),T.CountO(V)).find :
      §T.CountO.c_h = 0 ∧ §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0 ==>
      §T.CountO.c_h ≤ qH ∧ §T.CountO.c_cvo ≤ qV ∧ §T.CountO.c_pco ≤ qP ] := by
  hoare_proc
  hoare_call (count_ow_adv A_count)
  stmt_inline*; hoare_auto; ec_progress

end
end MLKEM.Security.Specification.FO_UU
