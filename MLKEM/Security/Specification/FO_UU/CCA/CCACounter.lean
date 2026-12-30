import MLKEM.Security.Specification.FO_UU.CCAPre
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A countState]
variable (Z : Module.Varset) [Module.Declared Z countState]

-- UU2.dec ignores its hash argument. Use H1 to instantiate the
-- adversary bound, then put the counted and uncounted views in the same form.
theorem counted_guess_bound
    (A_count : CCAx2Count(A, Z)) :
    ∀ (H <: KEMROMx2.Oracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-A,-Z}),
    hoare[ A(Counted(H),KEMROMx2.CCA.O(Counted(H),UU2)).guess :
      §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
      §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ] := by
  intro H _
  simpa only [KEMROMx2.CCA.O.apply_simp, KEM_ROM_x2.CCA.O.dec.apply_simp,
      UU2.apply_simp, UU2.dec.apply_simp, KEM.Scheme.dec.mk_simp, Counted.apply_simp,
      Counted.get1.apply_simp, Counted.get2.apply_simp, CountHx2.apply_simp,
      KEM_ROM_x2.POracle_x2.get1.mk_simp, KEM_ROM_x2.POracle_x2.get2.mk_simp,
      KEM_ROM_x2.Oracle_x2.vars.mk_simp, KEM_ROM_x2.Oracle_x2.get1.mk_simp,
      KEM_ROM_x2.Oracle_x2.get2.mk_simp] using A_count(H, KEMROMx2.CCA.O(H1,UU2))

variable [Countable ciphertext]
declare module O <: T.RO.RO_T {-A,-Z,-CountHx2.c_ht,-CountHx2.c_hu,-T.CO1.counter,
  -T.CO1.pk,-T.CO1.sk,-T.CO1.i,-T.CO1.bad,-T.CO1.queried}

-- EC: proc(CO1.counter <= CountHx2.c_ht + CountHx2.c_hu + 2).
-- A variable offset covers the one- and two-call challenge prefixes.
set_option maxHeartbeats 900000 in
theorem count_corr_adv (b : ℤ)
    (A_count : CCAx2Count(A, Z)) :
    hoare[ A(Counted(H2B(T.CO1(O))),KEMROMx2.CCA.O(Counted(H2B(T.CO1(O))),UU2)).guess :
      §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ∧ §T.CO1.counter ≤ b ==>
      §T.CO1.counter ≤ qHT + qHU + b ] := by
  hoare_proc_to_stmt
  -- EC: conseq (: CO1.counter <= CountHx2.c_ht + CountHx2.c_hu + 2 ==> ...) (A_count ...).
  -- The same proof uses b = 1 in count_buuci and b = 2 in count_buuc.
  hoare_conseq (: _ ==> §T.CO1.counter ≤ §CountHx2.c_ht + §CountHx2.c_hu + b)
    (: _ ==> §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU)
  case post => rintro _ _ _ _ ⟨le,t,u⟩; linarith
  · hoare_call (: §T.CO1.counter ≤ §CountHx2.c_ht + §CountHx2.c_hu + b)
    · hoare_proc; stmt_inline*; hoare_auto
    · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
      all_goals stmt_if
      all_goals stmt_wp
      all_goals try hoare_call (: True ==> True) / T.CO1.counter, CountHx2.c_ht, CountHx2.c_hu
      all_goals try hoare_auto
      all_goals ec_progress
    · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
      all_goals stmt_if
      all_goals hoare_auto
      all_goals try hoare_call (: True ==> True) / T.CO1.counter, CountHx2.c_ht, CountHx2.c_hu
      all_goals try hoare_auto
      all_goals ec_progress
    · hoare_auto; ec_progress
  · have hc := counted_guess_bound A_count
    hoare_call (hc(H2B(T.CO1(O))))
    hoare_auto; ec_progress

end
end MLKEM.Security.Specification.FO_UU
