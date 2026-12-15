import MLKEM.Security.Specification.MLWE.MLWETransform

/-! MLWE_PKE_Hash.ec, correctness. -/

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

theorem B_UC_find_ll : islossless T.B(B_UC,T.RO.RO.asRO).find := by
  -- EC: by islossless;smt(drange_ll).
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless

noncomputable abbrev CorrReduction : T.Base.CORR_ADV := T.B(B_UC,T.RO.RO.asRO)

-- Check the nested oracle applications and the reduction's global writes.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_CorrReduction : FVP.fvP CorrReduction ≤
    (T.CO1.i.footprint ⊔ (T.CO1.counter.footprint ⊔ (T.CO1.pk.footprint ⊔ (T.CO1.sk.footprint ⊔ (T.CO1.queried.footprint ⊔ (T.CO1.bad.footprint ⊔ T.RO.RO.m.footprint)))))) := by
  fp_module (Lens.pair T.CO1.i (Lens.pair T.CO1.counter (Lens.pair T.CO1.pk (Lens.pair T.CO1.sk (Lens.pair T.CO1.queried (Lens.pair T.CO1.bad T.RO.RO.m))))))

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)
noncomputable abbrev KGame := KEMROM.Correctness(RO.RO.asRO,FO_K)

end MLKEM.Security.Specification.FO_UU

namespace MLKEM.Security.Specification.MLWE_PKE_Hash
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

noncomputable abbrev CorrAdv : CORR_ADV :=
  FO_UU.CorrReduction cloneName transform

noncomputable abbrev KGame := FO_UU.KGame cloneName transform pkh

theorem correctness [Countable randomness] [Countable key] (mem : VariableAssignment)
    (encode_noise : EncodeNoise) (good_decode : GoodDecode)
    (noise_commutes : NoiseCommutes) (cv_bound_valid : CVBoundValid)
    (fail_prob : ℝ) (cb : Pr[ CorrectnessBound.main () @ &mem : §res ] ≤ fail_prob)
    (qHC0 : base.qHC = 0) (msp2 : 1 < (Fintype.card plaintext : ℤ)) :
    Pr[ KGame () @ &mem : §res ] ≤ fail_prob +
    |Pr[ PRG_KG.IND(PRG_KG.PRGr,DC_KG(CorrAdv)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,DC_KG(CorrAdv)).main () @ &mem : §res ]| +
    |Pr[ PRG_ENC.IND(PRG_ENC.PRGr,DC_ENC(CorrAdv)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,DC_ENC(CorrAdv)).main () @ &mem : §res ]| := by
  -- EC: have := (correctness_fo_k &m qHC0 msp2).
  refine (FO_UU.correctness_fo_k cloneName transform pkh mem qHC0 msp2).trans ?_
  -- EC: have := correctness_theorem (TT.B(B_UC, RO.RO)) &m _.
  haveI : Module.Declared CorrAdv (Coins.kg.footprint ⊔ Coins.enc.footprint ⊔
      CB.n1.footprint ⊔ CB.n2.footprint) := ⟨by unfold CorrAdv; fp_finite,by unfold CorrAdv; fp_disjoint⟩
  have hh := correctness_theorem (A := CorrAdv) mem encode_noise good_decode noise_commutes
    cv_bound_valid (FO_UU.B_UC_find_ll cloneName transform)
  rw [corr_same (A := CorrAdv)]
  exact hh.trans (add_le_add_left (add_le_add_left cb _) _)

end MLKEM.Security.Specification.MLWE_PKE_Hash
