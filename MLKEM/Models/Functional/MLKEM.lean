import MLKEM.Models.Functional.Sampling

/-! Pure ML-KEM over Formosa's field, encoding and hash interfaces.
Only operations that expand the matrix can diverge. -/

namespace MLKEM.Models.Functional
open Models.Gaudi

variable [Params]

namespace KPKE

def decrypt (sk : PKVec) (ct : Ciphertext) : Seed :=
  let u := decodeU ct.1
  let v := decodeV ct.2
  let product := invntt (nttDotp (decode12Vec sk) (nttv u))
  encode1 (polyAdd v (polyNeg product))

variable [Keccak]

def keygen (d : Seed) : Option (PublicKey × PKVec) := do
  let (rho, sigma) := gCoinsDS d
  let a ← matrix rho false
  let s := nttv (noiseVec eta1 sigma 0)
  let e := nttv (noiseVec eta1 sigma kvec)
  let t := vecAdd (nttMmul a s) e
  return ((encode12Vec t, rho), encode12Vec s)

def encrypt (pk : PublicKey) (m coins : Seed) : Option Ciphertext := do
  let aT ← matrix pk.2 true
  let r := nttv (noiseVec eta1 coins 0)
  let e₁ := noiseVec eta2 coins kvec
  let e₂ := noise eta2 coins (2 * kvec)
  let u := vecAdd (invnttv (nttMmul aT r)) e₁
  let v := polyAdd (polyAdd (invntt (nttDotp (decode12Vec pk.1) r)) e₂) (decode1 m)
  return (encodeU u, encodeV v)

end KPKE

abbrev validatePublicKey := checkEk

variable [Keccak]

abbrev validatePrivateKey := checkDk

def keygen (d z : Seed) : Option (PublicKey × SecretKey) := do
  let (pk, sk) ← KPKE.keygen d
  return (pk, (sk, pk, hPk pk, z))

def encapsulate (pk : PublicKey) (m : Seed) : Option (Ciphertext × Seed) := do
  let (key, r) := gMhpk m (hPk pk)
  let ct ← KPKE.encrypt pk m r
  return (ct, key)

/-- Use the stored public-key hash even for malformed keys. The rejection
secret is derived from the received ciphertext. -/
def decapsulate (sk : SecretKey) (ct : Ciphertext) : Option Seed := do
  let (s, pk, hpk, z) := sk
  let m := KPKE.decrypt s ct
  let (key, r) := gMhpk m hpk
  let expected ← KPKE.encrypt pk m r
  return if expected != ct then rejectKey z ct else key

end MLKEM.Models.Functional
