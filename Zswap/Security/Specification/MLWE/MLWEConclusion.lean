import Zswap.Security.Specification.MLWE.Reductions.MLWEBaseBounds
import Zswap.Security.Specification.MLWE.Reductions.MLWESeparation
import Zswap.Security.Specification.MLWE.Reductions.MLWELossless
import Zswap.Security.Specification.Experiments.Reductions

/-! MLWE_PKE_Hash.ec, conclusion (lines 928ff). Keep the shared
adversary and reduction tuple used by the parameter-specific statements. -/

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

noncomputable def ccaAdvantage (A : KEMROM.CCA_ADV) (mem : VariableAssignment) : ℝ :=
  |Pr[ KEMROM.CCA(RO.RO.asRO,FO_K,A).main () @ &mem : §res ] - 1/2|

end Zswap.Security.Specification.FO_UU

namespace Zswap.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

variable [DecidableEq plaintext] [Fintype plaintext] {key K : Type} [Inhabited key] [Inhabited K]
  (base : FO_UU.Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

variable (N : NoiseParams n R) {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

variable [Countable pkey] [Countable skey] [Countable ciphertext]
  [Countable randomness] [Countable key] [Countable pkhash]

/-- The seven pairs kb1,eb1 through kb7,eb7. ROWq is retained for
correspondence with Formosa, though it drops out of the FO bound. -/
def Hybrids (B : Security.Specification.Reductions pkey skey plaintext ciphertext)
    (mem : VariableAssignment) (k e : ℝ) : Prop :=
  CorrHybrids B.rowq mem k e ∧
  CorrHybrids B.row mem k e ∧
  CorrHybrids B.rcorr mem k e ∧
  CorrHybrids B.rci mem k e ∧
  CorrHybrids B.rc mem k e ∧
  CPAHybrids B.rind mem k e ∧
  CPAHybrids B.rowlq mem k e

theorem conclusion (foName : String) (mem : VariableAssignment) (qHK : ℤ)
    (f k e : ℝ) (encode_noise : EncodeNoise) (good_decode : GoodDecode)
    (noise_commutes : NoiseCommutes) (cv_bound_valid : CVBoundValid)
    (cb : Pr[ CorrectnessBound.main () @ &mem : §res ] ≤ f)
    (qt : base.qHT = qHK) (qu : base.qHU = qHK)
    (qh : base.qH = base.qHT + base.qHU + 1) (v0 : base.qV = 0) (p0 : base.qP = 0)
    (hc : base.qH + 1 = base.qHC) (small : base.qHC < (Fintype.card plaintext : ℤ) - 1) :
    FO_UU.Applies foName transform pkh qHK fun A RA B =>
      Footprint.Restricted RA (Coins.kg.footprint ⊔ Coins.enc.footprint ⊔
        CB.n1.footprint ⊔ CB.n2.footprint) →
      Hybrids B mem k e →
      FO_UU.ccaAdvantage foName transform pkh A mem ≤
        2 * (mlweGaps B.rowlq mem + k + e) + 2 * (mlweGaps B.rind mem + k + e) +
        (3 * ((2*qHK + 3 : ℤ) : ℝ) + 1) * (f + k + e) + B.rejection mem +
        2 * ((2*qHK + 2 : ℤ) : ℝ) * PKE.eps_msg (plaintext := plaintext) := by
  intro A RA _ _ _ _ _ A_count A_ll hm h
  obtain ⟨_, row, rcorr, rci, rc, rind, rowlq⟩ := h
  have hq : 0 ≤ qHK := qt ▸ base.ge0_qHT
  have hn : 0 < base.qH + base.qP := by omega
  -- EC: have := conclusion_fo_mlkem A &m ...
  have fo := FO_UU.conclusion_fo_mlkem foName transform pkh A mem qHK
    qt qu qh v0 p0 hc small A_count A_ll
  haveI := FO_UU.RIND_declared (n := n) (R := R) (seed := seed) foName transform pkh A cloneName
  haveI := FO_UU.ROWLq_declared (n := n) (R := R) (seed := seed) foName transform pkh A cloneName
  haveI := FO_UU.RC_declared (n := n) (R := R) (seed := seed) foName transform pkh A cloneName
  haveI := FO_UU.RCI_declared (n := n) (R := R) (seed := seed) foName transform pkh A cloneName
  haveI := FO_UU.RCorr_declared (n := n) (R := R) (seed := seed) foName transform pkh A cloneName
  haveI := FO_UU.ROW_declared (n := n) (R := R) (seed := seed) foName transform pkh A cloneName
  -- EC: apply main_theorem twice and correctness_theorem four times.
  have b0 := cpa_bound (A := FO_UU.RIND foName transform pkh A) mem k e
    (FO_UU.RIND_lossless foName transform pkh A A_ll)
    (FO_UU.rind_choose_ll foName transform pkh A) rind
  have b1 := cpa_bound (A := FO_UU.ROWLq foName transform pkh A) mem k e
    (FO_UU.ROWLq_lossless foName transform pkh A hn A_ll)
    (FO_UU.rowl_choose_ll foName transform pkh A) rowlq
  have b2 := corr_bound (A := FO_UU.RC foName transform pkh A) mem f k e
    encode_noise good_decode noise_commutes cv_bound_valid cb
    (FO_UU.RC_lossless foName transform pkh A A_ll) rc
  have b3 := corr_bound (A := FO_UU.RCI foName transform pkh A) mem f k e
    encode_noise good_decode noise_commutes cv_bound_valid cb
    (FO_UU.RCI_lossless foName transform pkh A A_ll) rci
  have b4 := corr_bound (A := FO_UU.RCorr foName transform pkh A) mem f k e
    encode_noise good_decode noise_commutes cv_bound_valid cb
    (FO_UU.RCorr_lossless foName transform pkh A A_ll) rcorr
  have b5 := corr_bound (A := FO_UU.ROW foName transform pkh A) mem f k e
    encode_noise good_decode noise_commutes cv_bound_valid cb
    (FO_UU.row_ll foName transform pkh A) row
  exact combine qHK hq fo b0 b1 b2 b3 b4 b5

end Zswap.Security.Specification.MLWE_PKE_Hash
