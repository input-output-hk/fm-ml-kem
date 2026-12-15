import Zswap.Equivalence.Checked
import Zswap.Security.Libcrux.Refinement.Replay
import Zswap.Security.Libcrux.Concrete

/-! MLKEMSecurity.ec 693–714, DummyRO and the three deterministic bridges.
The validated Gaudi procedures also report a status bit. The security game
uses only the ciphertext and secret, or the secret on decapsulation. -/

namespace Zswap.Security.Libcrux
open Specification
open GaudisCrypt Models.Gaudi Equivalence.Gaudi

variable [Params] [Keccak]

def encDerand (impl : Operations) (pk : PublicKey) (m : Seed) : Ciphertext × Seed :=
  if impl.validEk pk then impl.encaps pk m (concreteReply (impl.encQuery pk m))
  else (ctZero, ssZero)

def decDerand (impl : Operations) (sk : SecretKey) (ct : Ciphertext) : Option Seed :=
  some (if impl.validDk sk ct then impl.decaps sk ct (concreteReply (impl.decQuery sk ct))
    else ssZero)

theorem kg_bridge (t : MatrixTotal) (d z : Seed) :
    procedureDenotation MLKEM.keygen_internal.procedure (d,z) =
      Equivalence.gaudiResult (some (source.keygen d z)) := by
  rw [keygen, keygen_some t]

theorem enc_bridge (t : MatrixTotal) (pk : PublicKey) (m : Seed) :
    procedureDenotation MLKEM.encaps_derand.procedure (pk,m) =
      Equivalence.gaudiResult (some (checkEk pk, encDerand source pk m)) := by
  obtain ⟨ct,h⟩ := encrypt_some t pk m (gMhpk m (hPk pk)).2
  rw [checkedEncapsulate]
  cases he : checkEk pk <;> simp [Models.Functional.encapsulate, encDerand, source, concreteReply, he, h]

theorem dec_bridge (t : MatrixTotal) (sk : SecretKey) (ct : Ciphertext) :
    procedureDenotation MLKEM.decaps.procedure (ct,sk) =
      Equivalence.gaudiResult ((decDerand source sk ct).map (fun k => (checkDk sk,k))) := by
  obtain ⟨c,h⟩ := encrypt_some t sk.2.1 (Models.Functional.KPKE.decrypt sk.1 ct)
    (gMhpk (Models.Functional.KPKE.decrypt sk.1 ct) sk.2.2.1).2
  rw [checkedDecapsulate]
  cases he : checkDk sk <;> simp [Models.Functional.decapsulate, decDerand, source, concreteReply, he, h]

end Zswap.Security.Libcrux
