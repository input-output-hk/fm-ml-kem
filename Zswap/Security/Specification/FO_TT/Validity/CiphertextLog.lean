import Zswap.Security.Specification.FO_TT.Validity.CiphertextGames

/-! FO_TT.ec, lines 1209–1235. Oracle agreement for the ciphertext
validity hybrid. The log is a submap of the random oracle and the
challenge randomness remains stored at its original message. -/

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


def incl {α β : Type} [DecidableEq α] (m1 m2 : FMap α β) : Prop :=
  ∀ x, FMap.dom m1 x → FMap.get m1 x = FMap.get m2 x

theorem RO_get :
    equiv[ RO.RO.get (x) ~ RO.RO.get (x) :
      ={x, RO.RO.m} ∧ incl §Gm.log{2} §RO.RO.m{2} ∧
        FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ==>
      ={res, RO.RO.m} ∧ incl §Gm.log{2} §RO.RO.m{2} ∧
        FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ] := by
  -- EC: proc; inline *; auto => />; smt (get_setE).
  equiv_proc; ec_auto; ec_prep
  unfold incl at *
  grind [FMap.get_setE, FMap.domE]

theorem RO_RO0_get :
    equiv[ RO.RO.get (x) ~ G0.RO(Orclb).get (x) :
      ={x, RO.RO.m} ∧ incl §Gm.log{2} §RO.RO.m{2} ∧
        FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ==>
      ={res, RO.RO.m} ∧ incl §Gm.log{2} §RO.RO.m{2} ∧
        FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ] := by
  -- EC: proc; inline *; rcondf{2} 2; auto => />; smt (get_setE).
  equiv_proc; stmt_inline*
  stmt_rcondf{2} 2
  · intro σ; ec_auto
  ec_auto; ec_prep
  unfold incl at *
  grind [oget,FMap.get_setE, FMap.domE]

theorem RO_H_get :
    equiv[ RO.RO.asRO.get (x) ~ H(G0.RO(Orclb)).get (x) :
      ={x, RO.RO.m} ∧ incl §Gm.log{2} §RO.RO.m{2} ∧
        FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ==>
      ={res, RO.RO.m} ∧ incl §Gm.log{2} §RO.RO.m{2} ∧
        FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ] := by
  -- EC: proc *; inline *; wp; sp. if{2}; 1: rcondf{2} 3; auto => />; smt(get_setE).
  module_norm
  equiv_proc; stmt_inline*
  stmt_if{2}
  · stmt_rcondf{2} 3
    · intro σ; ec_auto
    ec_auto; ec_prep
    simp [oget]
    unfold incl at *
    split
    · rename_i h
      have present := FMap.get_some RO_m₂ x₂ h
      unfold oget at present
      grind [FMap.get_setE,FMap.mem_set]
    · grind [FMap.domE,FMap.get_setE,FMap.mem_set]
  · ec_auto; ec_prep
    refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
    unfold incl at *
    grind [FMap.domE]

@[fp_bound] theorem fvP_H : FVP.fvP H ≤ Gm.log.footprint := by
  fp_module Gm.log

@[fp_bound] theorem fvP_G0_RO : FVP.fvP G0.RO ≤ Gm.log.footprint := by
  fp_module Gm.log

@[fp_bound] theorem fvP_Orclb_ : FVP.fvP Orclb_ ≤ ⊥ := by
  fp_module

@[fp_bound] theorem fvP_Orclb : FVP.fvP Orclb ≤ RO.RO.m.footprint := by
  fp_module RO.RO.m


end Zswap.Security.Specification.FO_TT
