import MLKEM.Security.Specification.SecurityContext
import MLKEM.Security.Specification.Instantiation.Premises.SplitPremises

/-! Security1024.ec, mlkem1024_secure. Compare lines 20–148 of the EasyCrypt
file. This is the specification game with the concrete FIPS 202 instance.
The shared proof is in MLKEMSecurity.lean. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Security1024
open GaudisCrypt GaudisCrypt.EC Models.Gaudi Formosa Review
open scoped Classical
attribute [local instance] params1024 FIPS202.keccak

theorem mlkem1024_secure
    -- EC 20–34. The adversary cannot access the games' private state.
    (A : Games.Adversary) (RA : Footprint VariableAssignment)
    (state : AdversaryState A RA) (privateState : Private RA)
    (qHK : ℕ) (m : VariableAssignment) (failprob hsadv prfadv : ℝ) :
    letI := state.declared
    letI := state.globals
    letI := state.restricted
    letI := state.uu
    letI := state.tt
    -- EC 36–52. Each FO reduction applies the B1x2 adapter to A internally.
    let slots := Classical.choose (fresh_slots state.restricted.finite)
    let p := parameters qHK
    let ROWq := FO_UU.ROWq "MLKEM.FO" p hPk A
    let ROW := FO_UU.ROW "MLKEM.FO" p hPk A
    let RCorr := FO_UU.RCorr "MLKEM.FO" p hPk A
    let RCI := FO_UU.RCI "MLKEM.FO" p hPk A
    let RC := FO_UU.RC "MLKEM.FO" p hPk A
    let RIND := FO_UU.RIND "MLKEM.FO" p hPk A
    let ROWLq := FO_UU.ROWLq "MLKEM.FO" p hPk A
    let JD := FO_UU.K_D "MLKEM.FO" p hPk A
    let JPRF := FO_UU.J.PRF "MLKEM.FO" p
    let JRF := FO_UU.J.RF "MLKEM.FO" p
    -- EC 54–56. Decryption failure.
    Pr[ CorrectnessBound.main () @ &m : §res ] ≤ failprob →
    -- EC 57–91. Key generation.
    -- k1
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.DC_KG(slots,ROWq))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.DC_KG(slots,ROWq))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.DC_KG(slots,ROWq))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.DC_KG(slots,ROWq))).main () @ &m : §res ]| ≤ prfadv →
    -- k2
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.DC_KG(slots,ROW))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.DC_KG(slots,ROW))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.DC_KG(slots,ROW))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.DC_KG(slots,ROW))).main () @ &m : §res ]| ≤ prfadv →
    -- k3
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.DC_KG(slots,RCorr))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.DC_KG(slots,RCorr))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.DC_KG(slots,RCorr))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.DC_KG(slots,RCorr))).main () @ &m : §res ]| ≤ prfadv →
    -- k4
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.DC_KG(slots,RCI))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.DC_KG(slots,RCI))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.DC_KG(slots,RCI))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.DC_KG(slots,RCI))).main () @ &m : §res ]| ≤ prfadv →
    -- k5
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.DC_KG(slots,RC))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.DC_KG(slots,RC))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.DC_KG(slots,RC))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.DC_KG(slots,RC))).main () @ &m : §res ]| ≤ prfadv →
    -- k6
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.D_KG(slots,RIND))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.D_KG(slots,RIND))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.D_KG(slots,RIND))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.D_KG(slots,RIND))).main () @ &m : §res ]| ≤ prfadv →
    -- k7
    |Pr[ HS.IND(HS.PRGr,Split.B_HS_KG(Split.D_KG(slots,ROWLq))).main () @ &m : §res ] -
     Pr[ HS.IND(HS.PRGi,Split.B_HS_KG(Split.D_KG(slots,ROWLq))).main () @ &m : §res ]| ≤ hsadv →
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_KG Split.D_KG(slots,ROWLq))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_KG Split.D_KG(slots,ROWLq))).main () @ &m : §res ]| ≤ prfadv →
    -- EC 92–112. Encryption.
    -- e1
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.DC_ENC(slots,ROWq))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.DC_ENC(slots,ROWq))).main () @ &m : §res ]| ≤ prfadv →
    -- e2
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.DC_ENC(slots,ROW))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.DC_ENC(slots,ROW))).main () @ &m : §res ]| ≤ prfadv →
    -- e3
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.DC_ENC(slots,RCorr))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.DC_ENC(slots,RCorr))).main () @ &m : §res ]| ≤ prfadv →
    -- e4
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.DC_ENC(slots,RCI))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.DC_ENC(slots,RCI))).main () @ &m : §res ]| ≤ prfadv →
    -- e5
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.DC_ENC(slots,RC))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.DC_ENC(slots,RC))).main () @ &m : §res ]| ≤ prfadv →
    -- e6
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.D_ENC(slots,RIND))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.D_ENC(slots,RIND))).main () @ &m : §res ]| ≤ prfadv →
    -- e7
    |Pr[ PRFGames.IND(Noise.PRF,(Split.B_PRF_ENC Split.D_ENC(slots,ROWLq))).main () @ &m : §res ] -
     Pr[ PRFGames.IND(Noise.RF,(Split.B_PRF_ENC Split.D_ENC(slots,ROWLq))).main () @ &m : §res ]| ≤ prfadv →
    -- EC 113–124. The first six equalities follow from parameters qHK.
    FO_UU.qHT p = qHK →
    FO_UU.qHU p = qHK →
    FO_UU.qH p = FO_UU.qHT p + FO_UU.qHU p + 1 →
    FO_UU.qV p = 0 →
    FO_UU.qP p = 0 →
    FO_UU.qH p + 1 = FO_UU.qHC p →
    FO_UU.qHC p < (2 : ℤ)^256 - 1 →
    (∀ (RO0 : Games.Hash) [Module.Declared RO0 (CountH.c_h.footprint ⊔ RA)]
       (O0 : DecOracle) [Module.Declared O0 (CountH.c_h.footprint ⊔ RA)],
      hoare[ A(CountH(RO0),O0).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) →
    -- EC 125–127. A terminates given lossless oracles.
    (∀ (H0 <: Games.Hash {-RA}), ∀ (O0 <: DecOracle {-RA}),
      islossless O0.dec → islossless H0.get → islossless A(H0,O0).guess) →
    -- EC 128–147. IND-CCA in the random oracle model.
    |Pr[ Games.Model.CCA(Games.RO.RO.asRO,(Games.Scheme source),A).main () @ &m : §res ] - 1/2| ≤
      2 * (|Pr[ MLWE_H(B1(ROWLq)).main (false,false) @ &m : §res ] -
            Pr[ MLWE_H(B1(ROWLq)).main (false,true) @ &m : §res ]| +
           |Pr[ MLWE_H(B2(ROWLq)).main (true,false) @ &m : §res ] -
            Pr[ MLWE_H(B2(ROWLq)).main (true,true) @ &m : §res ]| +
           hsadv + 2 * prfadv) +
      2 * (|Pr[ MLWE_H(B1(RIND)).main (false,false) @ &m : §res ] -
            Pr[ MLWE_H(B1(RIND)).main (false,true) @ &m : §res ]| +
           |Pr[ MLWE_H(B2(RIND)).main (true,false) @ &m : §res ] -
            Pr[ MLWE_H(B2(RIND)).main (true,true) @ &m : §res ]| +
           hsadv + 2 * prfadv) +
      (3 * (2 * (qHK : ℝ) + 3) + 1) * (failprob + hsadv + 2 * prfadv) +
      |Pr[ J.IND(JPRF,JD).main () @ &m : §res ] -
       Pr[ J.IND(JRF,JD).main () @ &m : §res ]| +
      2 * (2 * (qHK : ℝ) + 2) * (1 / (2 : ℝ)^256) := by
  dsimp only
  intro cb k1h k1p k2h k2p k3h k3p k4h k4p k5h k5p k6h k6p k7h k7p
    e1 e2 e3 e4 e5 e6 e7 _ _ _ _ _ _ small count ll
  have H := Specification.Concrete.mlkem1024_secure qHK small
  unfold FO_UU.Applies at H
  have E := Split.premises_iff qHK
  unfold FO_UU.Applies at E
  have eqv := @E A RA state.declared state.globals state.restricted state.uu state.tt
    count ll privateState _
    (Classical.choose_spec (fresh_slots state.restricted.finite)) m failprob hsadv prfadv
  apply @H A RA state.declared state.globals state.restricted state.uu state.tt
    count ll privateState m failprob hsadv prfadv
  exact eqv.mp ⟨cb, ⟨k1h,k1p,e1⟩, ⟨k2h,k2p,e2⟩, ⟨k3h,k3p,e3⟩, ⟨k4h,k4p,e4⟩,
      ⟨k5h,k5p,e5⟩, ⟨k6h,k6p,e6⟩, ⟨k7h,k7p,e7⟩⟩

/-- Reassemble the shared contract using only the expanded theorem.
This checks the converse direction, including the state restrictions
and the six query equalities that are automatic in the shared proof. -/
theorem compact : Secure source := by
  intro qHK small A RA ha hg hr hu ht count ll priv m f hs prf prem
  have eqv := Split.premises_iff qHK A RA count ll priv _
    (Classical.choose_spec (fresh_slots hr.finite)) m f hs prf
  obtain ⟨cb,b1,b2,b3,b4,b5,b6,b7⟩ := eqv.mpr prem
  refine mlkem1024_secure A RA ⟨ha,hg,hr,hu,ht⟩ priv qHK m f hs prf cb
    b1.1 b1.2.1 b2.1 b2.2.1 b3.1 b3.2.1 b4.1 b4.2.1 b5.1 b5.2.1 b6.1 b6.2.1 b7.1 b7.2.1
    b1.2.2 b2.2.2 b3.2.2 b4.2.2 b5.2.2 b6.2.2 b7.2.2
    rfl rfl ?_ rfl rfl ?_ small count ll
  · change 2 * (qHK : ℤ) + 1 = qHK + (qHK : ℤ) + 1
    rw [two_mul]
  · change 2 * (qHK : ℤ) + 1 + 1 = 2 * (qHK : ℤ) + 2
    omega

end MLKEM.Security.Specification.Security1024
