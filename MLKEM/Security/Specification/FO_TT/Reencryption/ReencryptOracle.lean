import MLKEM.Security.Specification.FO_TT.Reencryption.ReencryptLog
import MLKEM.Security.Specification.FO_TT.Reencryption.ReencryptBound
import GaudisCrypt.Logic.ECEcallEquiv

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

omit [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited ciphertext] [Fintype plaintext] in
theorem inv_G2_corr.mark {log ro : FMap plaintext randomness} {sk : pkey × skey}
    {bad : Option plaintext} {gm : plaintext} {gr : randomness}
    (h : inv_G2_corr log ro sk bad gm gr) {m : plaintext} {r : randomness}
    (hr : FMap.get ro m = some r) (hd : dec sk.2 (enc r sk.1 m) ≠ some m) :
    inv_G2_corr log ro sk (some m) gm gr := by
  refine ⟨h.1,h.2.1,?_⟩
  rintro a ha
  cases ha
  exact ⟨r, hr, hd⟩

omit [Inhabited pkey] [Inhabited skey] [Inhabited ciphertext] [Fintype plaintext] in
theorem inv_G2_corr.match_log {log ro : FMap plaintext randomness} {sk : pkey × skey}
    {bad : Option plaintext} {gm : plaintext} {gr : randomness}
    (h : inv_G2_corr log ro sk bad gm gr) {c : ciphertext}
    (hf : FO_TT.find (fun m r => decide (c = enc r sk.1 m)) log ≠ none)
    (hd : ∀ m r, FMap.get log m = some r → c = enc r sk.1 m →
      FO_TT.find (fun a b => decide (c = enc b sk.1 a)) log = some (m,r) →
      dec sk.2 c ≠ some m) :
    inv_G2_corr log ro sk
      (some (oget (FO_TT.find (fun m r => decide (c = enc r sk.1 m)) log)).1) gm gr := by
  -- EC: have /# := findP_Some ...
  obtain ⟨⟨m,r⟩,he⟩ := Option.ne_none_iff_exists'.mp hf
  obtain ⟨hg,hc⟩ := findP_Some _ _ _ _ he
  have hp := of_decide_eq_true hc
  have hm : FMap.dom log m := by simp [FMap.domE,hg]
  have hr := (h.1 m hm).symm.trans hg
  rw [he]
  apply inv_G2_corr.mark h hr
  rw [← hp]
  exact hd m r hg hp he

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

theorem G2_corr_pco :
    equiv[ CountO(G2_O(RO.RO.asRO)).pco (m,c) ~ CountO(G2_O(RO.RO.asRO)).pco (m,c) :
      ={arg} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ==>
      ={res} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ] := by
  -- EC: by ecall (G2_corr_H m{2}); wp; skip => /> /#.
  equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_wp
  equiv_ecall (G2_corr_H §m{2})
  ec_auto; intros
  constructor
  · grind
  rintro r g u f fg ff ⟨eq,eqs,hget,hInv⟩
  have := inv_G2_corr.mark hInv hget
  grind
theorem G2_corr_get :
    equiv[ CountH(H(RO.RO.asRO)).get (x) ~ CountH(H(RO.RO.asRO)).get (x) :
      ={arg} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ==>
      ={res} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ] := by
  -- EC: by proc; wp; ecall (G2_corr_H x{2}).
  equiv_proc; stmt_wp
  equiv_ecall (G2_corr_H §x{2})
  ec_auto; ec_progress

theorem G2_corr_cvo :
    equiv[ CountO(G2_O(RO.RO.asRO)).cvo (c) ~ CountO(G2_O(RO.RO.asRO)).cvo (c) :
      ={arg} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ==>
      ={res} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ] := by
  -- EC: inline{1} 1; inline{2} 1. sp 2 2; if => //; 2: by auto.
  equiv_proc; stmt_inline*; stmt_sp 2 2
  stmt_if
  · ec_auto
  · stmt_sp 3 3; stmt_if
    · ec_auto
    · stmt_if
      · ec_auto
      · ec_auto; ec_prep; split
        · refine inv_G2_corr.match_log (by assumption) (by grind) ?_
          intros; grind [oget,FMap.domE]
        · assumption
      · stmt_if
        · ec_auto
        · ec_auto; ec_prep; split
          · refine inv_G2_corr.match_log (by assumption) (by grind) ?_
            intros; grind [oget,FMap.domE]
          · assumption
        · ec_auto; ec_prep; split
          · refine inv_G2_corr.match_log (by assumption) (by grind) ?_
            intros; grind [oget,FMap.domE]
          · assumption
    · ec_auto; ec_prep; split
      · refine inv_G2_corr.match_log (by assumption) (by grind) ?_
        intros; grind [oget,FMap.domE]
      · assumption
  · ec_auto

end
end MLKEM.Security.Specification.FO_TT
