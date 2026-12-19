import MLKEM.Security.Specification.Concrete

/-! Common adversary declaration for Security768.ec and Security1024.ec,
lines 20–34. Group just the module state restrictions from FO_UU.Applies.
The count, losslessness and probability premises stay in each theorem. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) {pkhash : Type} [Inhabited pkhash]

structure AdversaryState (A : KEMROM.CCA_ADV) (RA : Footprint VariableAssignment) : Prop where
  declared : Module.Declared A adapterState
  globals : Module.ECGlob A RA
  restricted : Footprint.Restricted RA adapterState
  uu : Footprint.Restricted RA uuState
  tt : Footprint.Restricted RA ttState

end MLKEM.Security.Specification.FO_UU

namespace MLKEM.Security.Specification.Review
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [Models.Gaudi.Params]

abbrev AdversaryState (A : Games.Adversary) (RA : Footprint VariableAssignment) :=
  FO_UU.AdversaryState (plaintext := Seed) (randomness := Seed) (pkey := PublicKey)
    (skey := PKVec) (ciphertext := Ciphertext) (key := Seed) (K := Seed)
    (pkhash := Seed) "MLKEM.FO" A RA

/-- Bring the private region of the declared adversary into scope for
the reduction modules in an expanded security statement. -/
scoped macro "with_adversary " st:ident " => " body:term : term =>
  `(letI := ($st).declared
    letI := ($st).globals
    letI := ($st).restricted
    letI := ($st).uu
    letI := ($st).tt
    $body)

abbrev DecOracle := KEM.CCA_ORC (ciphertext := Ciphertext) (key := Seed)
noncomputable abbrev CountH.c_h := FO_UU.CountH.c_h "MLKEM.FO"
noncomputable abbrev CountH := FO_UU.CountK (plaintext := Seed) (randomness := Seed)
  (key := Seed) (pkhash := Seed) "MLKEM.FO"
noncomputable abbrev J.IND := FO_UU.J.IND (ciphertext := Ciphertext) (key := Seed)

end MLKEM.Security.Specification.Review
