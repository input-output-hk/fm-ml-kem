import MLKEM.Security.Libcrux.Concrete
import MLKEM.Security.Specification.SecurityContext

/-!
# Portable libcrux IND-CCA in the shared random oracle model

Start at `libcrux768_secure_expanded` or `libcrux1024_secure_expanded`.
In either statement, `impl` is the portable Rust extraction with its hash and
termination proofs supplied. The conclusion starts at `Pr[ Games.Model.CCA`.
The advantage is the absolute distance of the winning probability from 1/2.

A gets hash and decapsulation oracles. RA describes its private state, qHK
bounds its hash queries, and m is an arbitrary initial memory. The same A and m
occur in every reduction. The three inequalities in `limits` applied to seven
trials give the 21 generator premises. The probability bounds remain hypotheses.

For the code, follow `rust` in Refinement/Operations.lean, `Games.Scheme` in
../Specification/Experiments/Games.lean and `CCA.main` in ../Specification/Games/KEM_ROM.lean.
The random oracle replaces G in encapsulation and decapsulation only.
The two compact proofs recover the original contracts from these statements.
-/

set_option ec.strict true
namespace MLKEM.Security.Libcrux
open GaudisCrypt GaudisCrypt.EC Specification Specification.Review Models.Gaudi Formosa
open scoped Classical

/-- The probability preserved by the transfer, even before imposing restrictions
on A. Both schemes and A use the same random oracle in each experiment. -/
theorem rust_cca_probability_eq [p : Models.Gaudi.Params] [Keccak]
    (h : Equivalence.Statements.HashAgreement) (t : MatrixTotal)
    (A : Games.Adversary) (m : VariableAssignment) :
    Pr[ Games.Model.CCA(Games.RO.RO.asRO,(Games.Scheme (rust h t)),A).main () @ &m : §res ] =
    Pr[ Games.Model.CCA(Games.RO.RO.asRO,(Games.Scheme source),A).main () @ &m : §res ] :=
  cca_win_eq h t A m

namespace Concrete
open Specification.Concrete (matrixTotal)
attribute [local instance] FIPS202.keccak

/- The implementation in each game is `rust` from Refinement/Operations.lean.
   Key generation runs the extracted portable keygen on fresh seeds d and z.
   Encapsulation draws a fresh message, checks the public key and calls runEnc on success.
   Decapsulation checks the secret key and calls runDec on success. Both use
   the shared oracle on the message and public-key digest.

   CCA.main gives A the public key, challenge ciphertext and either the real
   key or an independent random key. A may query the hash and decapsulation
   oracles. The latter refuses the challenge ciphertext. The event §res means
   that A guessed the hidden bit. -/

section
attribute [local instance] params768

/-- ML-KEM-768 with the portable hash proofs and matrix termination supplied. -/
theorem libcrux768_secure_expanded
    (A : Games.Hash ×ₘ DecOracle →ₘ
      (KEM.Adversary (pkey := PublicKey) (key := Seed) (ciphertext := Ciphertext)))
    (RA : Footprint VariableAssignment) (state : AdversaryState A RA)
    (privateState : Footprint.Restricted RA (Games.RO.RO.m.footprint ⊔
      Games.Model.CCA.sk.footprint ⊔ Games.Model.CCA.cstar.footprint ⊔
      Noise.PRF.k.footprint ⊔ Noise.RF.m.footprint))
    (qHK : ℕ) (m : VariableAssignment) (failprob hsadv prfadv : ℝ) :
    let impl := @rust params768 FIPS202.keccak Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params768)
    letI := state.declared
    letI := state.globals
    letI := state.restricted
    letI := state.uu
    letI := state.tt
    -- Each reduction uses A with the same query budget.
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
    -- Count only hash queries. A must terminate with lossless oracles.
    2 * (qHK : ℤ) + 2 < (2 : ℤ)^256 - 1 →
    (∀ (H : Games.Hash) [Module.Declared H (CountH.c_h.footprint ⊔ RA)]
       (O : DecOracle) [Module.Declared O (CountH.c_h.footprint ⊔ RA)],
      hoare[ A(CountH(H),O).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) →
    (∀ (H <: Games.Hash {-RA}), ∀ (O <: DecOracle {-RA}),
      islossless O.dec → islossless H.get → islossless A(H,O).guess) →
    -- The failure experiment and the three distinguishing games per trial.
    Pr[ CorrectnessBound.main () @ &m : §res ] ≤ failprob →
    let limits := fun T : Trial =>
      |Pr[ HS.IND(HS.PRGr,B_HS_KG(T)).main () @ &m : §res ] -
       Pr[ HS.IND(HS.PRGi,B_HS_KG(T)).main () @ &m : §res ]| ≤ hsadv ∧
      |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG T)).main () @ &m : §res ] -
       Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG T)).main () @ &m : §res ]| ≤ prfadv ∧
      |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC T)).main () @ &m : §res ] -
       Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC T)).main () @ &m : §res ]| ≤ prfadv
    -- Five correctness trials and two CPA trials, all at the same memory m.
    limits (DC(ROWq)) → limits (DC(ROW)) → limits (DC(RCorr)) →
    limits (DC(RCI)) → limits (DC(RC)) → limits (D(RIND)) → limits (D(ROWLq)) →
    -- Rust IND-CCA advantage, four hashed-MLWE gaps and the rejection PRF gap.
    |Pr[ Games.Model.CCA(Games.RO.RO.asRO,(Games.Scheme impl),A).main () @ &m : §res ] - 1/2| ≤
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
  intro small count ll failure k1 k2 k3 k4 k5 k6 k7
  have H := libcrux768_secure qHK small
  unfold FO_UU.Applies at H
  exact @H A RA state.declared state.globals state.restricted state.uu state.tt
    count ll privateState m failprob hsadv prfadv ⟨failure, k1, k2, k3, k4, k5, k6, k7⟩

/-- Recover the compact contract from the probability statement alone. -/
theorem libcrux768_compact :
    Secure (rust Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params768)) := by
  intro qHK small A RA ha hg hr hu ht count ll priv m f hs prf prem
  obtain ⟨failure, k1, k2, k3, k4, k5, k6, k7⟩ := prem
  exact libcrux768_secure_expanded A RA ⟨ha, hg, hr, hu, ht⟩ priv qHK m f hs prf
    small count ll failure k1 k2 k3 k4 k5 k6 k7

end

section
attribute [local instance] params1024

/-- ML-KEM-1024 with the portable hash proofs and matrix termination supplied. -/
theorem libcrux1024_secure_expanded
    (A : Games.Hash ×ₘ DecOracle →ₘ
      (KEM.Adversary (pkey := PublicKey) (key := Seed) (ciphertext := Ciphertext)))
    (RA : Footprint VariableAssignment) (state : AdversaryState A RA)
    (privateState : Footprint.Restricted RA (Games.RO.RO.m.footprint ⊔
      Games.Model.CCA.sk.footprint ⊔ Games.Model.CCA.cstar.footprint ⊔
      Noise.PRF.k.footprint ⊔ Noise.RF.m.footprint))
    (qHK : ℕ) (m : VariableAssignment) (failprob hsadv prfadv : ℝ) :
    let impl := @rust params1024 FIPS202.keccak Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params1024)
    letI := state.declared
    letI := state.globals
    letI := state.restricted
    letI := state.uu
    letI := state.tt
    -- Each reduction uses A with the same query budget.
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
    -- Count only hash queries. A must terminate with lossless oracles.
    2 * (qHK : ℤ) + 2 < (2 : ℤ)^256 - 1 →
    (∀ (H : Games.Hash) [Module.Declared H (CountH.c_h.footprint ⊔ RA)]
       (O : DecOracle) [Module.Declared O (CountH.c_h.footprint ⊔ RA)],
      hoare[ A(CountH(H),O).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) →
    (∀ (H <: Games.Hash {-RA}), ∀ (O <: DecOracle {-RA}),
      islossless O.dec → islossless H.get → islossless A(H,O).guess) →
    -- The failure experiment and the three distinguishing games per trial.
    Pr[ CorrectnessBound.main () @ &m : §res ] ≤ failprob →
    let limits := fun T : Trial =>
      |Pr[ HS.IND(HS.PRGr,B_HS_KG(T)).main () @ &m : §res ] -
       Pr[ HS.IND(HS.PRGi,B_HS_KG(T)).main () @ &m : §res ]| ≤ hsadv ∧
      |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG T)).main () @ &m : §res ] -
       Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG T)).main () @ &m : §res ]| ≤ prfadv ∧
      |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC T)).main () @ &m : §res ] -
       Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC T)).main () @ &m : §res ]| ≤ prfadv
    -- Five correctness trials and two CPA trials, all at the same memory m.
    limits (DC(ROWq)) → limits (DC(ROW)) → limits (DC(RCorr)) →
    limits (DC(RCI)) → limits (DC(RC)) → limits (D(RIND)) → limits (D(ROWLq)) →
    -- Rust IND-CCA advantage, four hashed-MLWE gaps and the rejection PRF gap.
    |Pr[ Games.Model.CCA(Games.RO.RO.asRO,(Games.Scheme impl),A).main () @ &m : §res ] - 1/2| ≤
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
  intro small count ll failure k1 k2 k3 k4 k5 k6 k7
  have H := libcrux1024_secure qHK small
  unfold FO_UU.Applies at H
  exact @H A RA state.declared state.globals state.restricted state.uu state.tt
    count ll privateState m failprob hsadv prfadv ⟨failure, k1, k2, k3, k4, k5, k6, k7⟩

/-- Recover the compact contract from the probability statement alone. -/
theorem libcrux1024_compact :
    Secure (rust Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params1024)) := by
  intro qHK small A RA ha hg hr hu ht count ll priv m f hs prf prem
  obtain ⟨failure, k1, k2, k3, k4, k5, k6, k7⟩ := prem
  exact libcrux1024_secure_expanded A RA ⟨ha, hg, hr, hu, ht⟩ priv qHK m f hs prf
    small count ll failure k1 k2 k3 k4 k5 k6 k7

end

end Concrete
end MLKEM.Security.Libcrux
