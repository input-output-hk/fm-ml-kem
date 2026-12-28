import MLKEM.Security.Specification.Concrete

/-! Common adversary declaration for Security768.ec and Security1024.ec,
lines 20–34. Group just the module state restrictions from FO_UU.Applies.
The count, losslessness and probability premises stay in each theorem. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Review
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [Models.Gaudi.Params]

abbrev AdversaryState (A : Games.Adversary) (RA : Finset VariableName) :=
  FO_UU.AdversaryState (plaintext := Seed) (randomness := Seed) (pkey := PublicKey)
    (skey := PKVec) (ciphertext := Ciphertext) (key := Seed) (K := Seed)
    (pkhash := Seed) "MLKEM.FO" A RA

abbrev DecOracle := KEM.CCA_ORC (ciphertext := Ciphertext) (key := Seed)
noncomputable abbrev CountH.c_h := FO_UU.CountH.c_h "MLKEM.FO"
noncomputable abbrev CountH := FO_UU.CountK (plaintext := Seed) (randomness := Seed)
  (key := Seed) (pkhash := Seed) "MLKEM.FO"
noncomputable abbrev J.IND := FO_UU.J.IND (ciphertext := Ciphertext) (key := Seed)

end MLKEM.Security.Specification.Review
