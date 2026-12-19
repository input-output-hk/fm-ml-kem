import MLKEM.Security.Specification.MLWE.Reductions.MLWEAdversaries

set_option ec.strict true
namespace MLKEM.Security.Specification
open GaudisCrypt Security.Specification

structure Reductions (pkey skey plaintext ciphertext : Type)
    [Inhabited pkey] [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext] where
  rowq : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  row : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rcorr : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rci : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rc : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rind : PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext)
  rowlq : PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext)
  rejection : VariableAssignment → ℝ

end MLKEM.Security.Specification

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

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

/-- Bind precisely the state restrictions required by these FO reductions.
The concrete games add their private state in P. -/
def Applies (qHK : ℤ)
    (P : KEMROM.CCA_ADV → Footprint VariableAssignment →
      Security.Specification.Reductions pkey skey plaintext ciphertext → Prop) : Prop :=
  ∀ (A : KEMROM.CCA_ADV) (RA : Footprint VariableAssignment)
    [Module.Declared A adapterState]
    [Module.ECGlob A RA]
    [Footprint.Restricted RA adapterState]
    [Footprint.Restricted RA uuState]
    [Footprint.Restricted RA ttState],
  (∀ (H0 <: KHash {-CountH.c_h,-RA}),
      ∀ (D <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountH.c_h,-RA}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) →
  (∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) →
  P A RA {
    rowq := T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))
    row := ROW
    rcorr := RCorr
    rci := RCI
    rc := RC
    rind := RIND
    rowlq := ROWLq
    rejection := fun mem =>
      |Pr[ J.IND(J.PRF,K_D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,K_D).main () @ &mem : §res ]|
  }

end MLKEM.Security.Specification.FO_UU
