import MLKEM.Security.Specification.MLWE.Reductions.MLWEAdversaries

/-! MLWE_PKE_Hash.ec, conclusion. Discharge losslessness for the two
CPA guesses and three oracle-based find procedures under A_ll. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : RestrictedRegion RA uuState]
  [ht : RestrictedRegion RA ttState]

variable [Countable ciphertext]

-- The two module arguments of A_ll carry the oracle restrictions.
set_option maxHeartbeats 2000000

theorem RIND_lossless (A_ll : CCALossless(A, RA)) :
    islossless RIND.guess := by
  islossless
  apply A_ll((_), (_))
  · islossless
  · apply counted_hash_ll <;> islossless

theorem ROWLq_lossless (hn : 0 < qH + qP) (A_ll : CCALossless(A, RA)) :
    islossless ROWLq.guess := by
  have hj := dinter_ll 0 (qH + qP - 1) (by omega)
  islossless
  apply A_ll((_), (_))
  · islossless
  · apply counted_hash_ll <;> islossless

theorem RC_lossless (A_ll : CCALossless(A, RA)) :
    islossless RC.find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  apply A_ll((_), (_))
  · islossless
  · apply counted_hash_ll <;> islossless

theorem RCI_lossless (A_ll : CCALossless(A, RA)) :
    islossless RCI.find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  apply A_ll((_), (_))
  · islossless
  · apply counted_hash_ll <;> islossless

theorem RCorr_lossless (A_ll : CCALossless(A, RA)) :
    islossless RCorr.find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  apply A_ll((_), (_))
  · islossless
  · apply counted_hash_ll <;> islossless

end
end MLKEM.Security.Specification.FO_UU
