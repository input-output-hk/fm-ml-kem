import MLKEM.Security.Specification.FO_UU.CCA.CCACounter
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module R <: T.RO.RO_T {-T.CO1.counter}

theorem count_once (b : ℤ) :
    hoare[ T.CO1(R).get : §T.CO1.counter ≤ b ==> §T.CO1.counter ≤ b + 1 ] := by
  hoare_proc; stmt_sp; stmt_wp; stmt_if
  all_goals stmt_if
  all_goals stmt_wp
  all_goals try hoare_call (: True ==> True) / T.CO1.counter
  all_goals hoare_auto

end

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A countState]
variable (Z : Module.Varset) [Module.Declared Z countState]

variable [Countable ciphertext]
declare module O <: T.RO.RO_T {-A,-Z,-CountHx2.c_ht,-CountHx2.c_hu,-T.CO1.counter,
  -T.CO1.pk,-T.CO1.sk,-T.CO1.i,-T.CO1.bad,-T.CO1.queried}

-- EC: proc. call(: CountHx2.c_ht = 0 /\ CountHx2.c_hu = 0 /\ CO1.counter <= 1 ==> ...).
theorem count_buuci (qbounds : qHT + qHU + 1 ≤ qHC)
    (A_count : CCAx2Count(A, Z)) :
    hoare[ BUUCI(T.CO1(O)).find : §T.CO1.counter = 0 ==> §T.CO1.counter ≤ qHC ] := by
  -- EC: move => qbounds A_count;proc.
  hoare_proc
  hoare_call (count_corr_adv 1 A_count)
  -- EC: by inline *;wp;conseq(:true); [by smt()| trivial].
  stmt_inline 3; stmt_wp
  hoare_call (count_once O 0)
  stmt_inline*; hoare_auto; ec_progress

-- EC: proc. call(: CountHx2.c_ht = 0 /\ CountHx2.c_hu = 0 /\ CO1.counter <= 2 ==> ...).
theorem count_buuc (qbounds : qHT + qHU + 2 ≤ qHC)
    (A_count : CCAx2Count(A, Z)) :
    hoare[ BUUC(T.CO1(O)).find : §T.CO1.counter = 0 ==> §T.CO1.counter ≤ qHC ] := by
  -- EC: move => qbounds A_count;proc.
  hoare_proc
  hoare_call (count_corr_adv 2 A_count)
  -- EC: by inline *;swap 27 9;swap 18 17;wp;conseq(:true); [by smt()| trivial].
  -- Bound the two hash calls in place. Each increases the counter by at most one.
  stmt_inline 3; stmt_wp; stmt_inline 2; stmt_wp
  hoare_call (: §T.CO1.counter ≤ 1 ==> §T.CO1.counter ≤ 1 + 1)
  · hoare_proc; hoare_auto
    hoare_call (count_once O 1); hoare_auto
  hoare_call (: §T.CO1.counter ≤ 0 ==> §T.CO1.counter ≤ 1)
  · hoare_proc; stmt_wp
    -- The first hash of H2B is the counted oracle itself.
    hoare_call (count_once O 0); hoare_auto
  stmt_inline*; hoare_auto; ec_progress

end
end MLKEM.Security.Specification.FO_UU
