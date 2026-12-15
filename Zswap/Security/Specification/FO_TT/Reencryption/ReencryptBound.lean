import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptGames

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

omit [Inhabited plaintext] [Inhabited pkey] [Inhabited skey] [Inhabited ciphertext]
  [Fintype plaintext] in
/-- The encrypted value at a logged key matches if and only if a
binding was found, provided any match found uses that key. -/
theorem logged_find (log : FMap plaintext randomness) (pk : pkey)
    (m : plaintext) (c : ciphertext) (hm : FMap.dom log m)
    (h : ∀ a b, FO_TT.find (fun a r => decide (c = enc r pk a)) log = some (a,b) → a = m) :
    c = enc (oget (FMap.get log m)) pk m ↔
      FO_TT.find (fun a r => decide (c = enc r pk a)) log ≠ none := by
  -- EC: smt(findP_Some findP_None).
  cases hf : FO_TT.find (fun a r => decide (c = enc r pk a)) log with
  | none =>
    have hn := findP_None _ _ hf _ _ (FMap.get_some log m hm)
    simp_all
  | some p =>
    obtain ⟨a,b⟩ := p
    have := h a b hf
    obtain ⟨hget,henc⟩ := findP_Some _ _ _ _ hf
    subst a
    simp [hget, oget, of_decide_eq_true henc]

@[fp_bound] theorem fvP_G2_O : FVP.fvP G2_O ≤
    PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
      (Gm.m.footprint ⊔ (Gm.log.footprint ⊔ Gm.bad_corr.footprint))) := by
  fp_module (Lens.pair PKEROM.OW_PCVA.sk (Lens.pair PKEROM.OW_PCVA.cc
    (Lens.pair Gm.m (Lens.pair Gm.log Gm.bad_corr))))

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0} with glob RA

variable [Countable ciphertext]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

-- The up-to-bad coupling generates three sets of oracle obligations.
set_option maxHeartbeats 1500000 in
theorem G1_G2 (mem : VariableAssignment)
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] ≤
    Pr[ G2.main () @ &mem : §res ] + Pr[ G2.main () @ &mem : §Gm.bad_corr ≠ none ] := by
  -- EC: byequiv => //; proc. inline{1} 2; wp.
  byequiv
  equiv_proc; stmt_inline{1} 1; stmt_wp
  equiv_call (_ : §Gm.bad_corr ≠ none,
    ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Gm.log, Gm.m, Gm.r} ∧
      §PKEROM.OW_PCVA.cc{2} = enc §Gm.r{2} (§PKEROM.OW_PCVA.sk{2}).1 §Gm.m{2}, True)
  case ll => exact A_ll
  case oracle =>
    -- EC: inline{1} 1; inline{2} 1; sp 2 2.
    equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_sp 2 2
    stmt_if
    · ec_auto
    · stmt_sp 1 3; stmt_if
      · ec_auto
      · stmt_if
        · ec_auto
        · -- EC: by auto => />; smt(findP_Some findP_None).
          ec_auto; ec_prep
          split
          · trivial
          rename_i h
          simp only [decide_eq_decide]
          apply logged_find _ _ _ _ (by assumption)
          intros
          grind [oget]
        · stmt_if
          · ec_auto
          · -- EC: case ((find P Gm.log{2} <> None)) ... smt(findP_Some).
            ec_auto; ec_prep
            split
            · trivial
            rename_i hdom hne h
            simp [hne]
            by_contra hf
            obtain ⟨⟨a,b⟩,hab⟩ := Option.ne_none_iff_exists'.mp hf
            have := (findP_Some _ _ _ _ hab).1
            grind [oget,FMap.domE]
          · stmt_inline*; ec_auto; ec_progress
      · ec_auto; ec_progress
    · ec_auto
  case oracle =>
    -- EC: by sp; wp; call G1_G2_H; skip => /> /#.
    equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0
    stmt_sp; stmt_wp; equiv_call G1_G2_H; ec_auto; intros; simp only [ite_self]; grind
  case oracle =>
    equiv_proc; stmt_wp; equiv_call G1_G2_H; ec_auto
  case pre =>
    -- EC: call G1_G2_RO; inline *. by rcondt{1} ^if; auto => /> /#.
    stmt_inline*
    stmt_rcondt{1} 3
    · intro σ; ec_auto
    stmt_rcondf{1} 11
    · intro σ; ec_auto
    stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep; simp [oget]; grind
  all_goals try (solve | islossless)
  all_goals apply phoareProc_eq_one_of_hoare_lossless (by islossless)
  all_goals hoare_proc; stmt_inline*; ec_auto <;> intros <;> grind

end
end Zswap.Security.Specification.FO_TT
