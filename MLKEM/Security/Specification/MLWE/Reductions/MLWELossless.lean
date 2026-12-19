import MLKEM.Security.Specification.MLWE.Reductions.MLWEAdversaries

/-! MLWE_PKE_Hash.ec, conclusion. Discharge losslessness for the two
CPA guesses and three oracle-based find procedures under A_ll. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : Footprint.Restricted RA uuState]
  [ht : Footprint.Restricted RA ttState]

variable [Countable ciphertext]
-- Each of the following five losslessness proofs unfolds nested oracle calls.
set_option maxHeartbeats 4800000
attribute [local ec_random] product_dout_ll

theorem RIND_lossless
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless RIND.guess := by
  islossless
  apply A_ll((_), (_))
  all_goals islossless

theorem ROWLq_lossless (hn : 0 < qH + qP)
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless ROWLq.guess := by
  have hj := dinter_ll 0 (qH + qP - 1) (by omega)
  islossless
  apply A_ll((_), (_))
  all_goals islossless

theorem RC_lossless
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless RC.find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  apply A_ll((_), (_))
  all_goals islossless

theorem RCI_lossless
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless RCI.find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  apply A_ll((_), (_))
  all_goals islossless

theorem RCorr_lossless
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless RCorr.find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  apply A_ll((_), (_))
  all_goals islossless

end
end MLKEM.Security.Specification.FO_UU
