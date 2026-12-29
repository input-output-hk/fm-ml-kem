import FIPS203.MLKEM

/-! Fixed-length byte interface to FIPS 203 Algorithms 16–18 and the key
checks in §7. The seeds are explicit. A result of `none` denotes divergence
in matrix sampling. Implicit rejection returns a shared key. -/

namespace FIPS203

private def splitBytes (m n : Nat) (b : Bytes (m + n)) : Bytes m × Bytes n :=
  ((b.take m).cast (by omega), (b.drop m).cast (by omega))

private theorem append_splitBytes (m n : Nat) (b : Bytes (m + n)) :
    (splitBytes m n b).1 ++ (splitBytes m n b).2 = b := by
  apply Vector.toList_inj.mp
  simp only [splitBytes, Vector.toList_append, Vector.toList_cast, Vector.toList_take,
    Vector.toList_drop, List.take_append_drop]

private theorem splitBytes_append {m n : Nat} (a : Bytes m) (b : Bytes n) :
    splitBytes m n (a ++ b) = (a, b) := by
  have h := Vector.append_inj (xs₂ := a) (ys₂ := b) (append_splitBytes m n (a ++ b))
  exact Prod.ext h.1 h.2

variable [Params]

abbrev EncapsulationKey := Bytes (384 * kvec + 32)
abbrev DecapsulationKey := Bytes (384 * kvec + (384 * kvec + 32) + 32 + 32)
abbrev EncodedCiphertext := Bytes (32 * du * kvec + 32 * dv)

def encodeEk (pk : PublicKey) : EncapsulationKey := pk.1 ++ pk.2
def decodeEk (ek : EncapsulationKey) : PublicKey := splitBytes (384 * kvec) 32 ek

def encodeDk (sk : SecretKey) : DecapsulationKey :=
  sk.1 ++ encodeEk sk.2.1 ++ sk.2.2.1 ++ sk.2.2.2

def decodeDk (dk : DecapsulationKey) : SecretKey :=
  let (front, z) := splitBytes _ 32 dk
  let (keys, h) := splitBytes _ 32 front
  let (s, ek) := splitBytes (384 * kvec) (384 * kvec + 32) keys
  (s, decodeEk ek, h, z)

def encodeCt (ct : Ciphertext) : EncodedCiphertext := ct.1 ++ ct.2
def decodeCt (c : EncodedCiphertext) : Ciphertext := splitBytes (32 * du * kvec) (32 * dv) c

@[simp] theorem decodeEk_encodeEk (pk : PublicKey) : decodeEk (encodeEk pk) = pk := by
  simp only [decodeEk, encodeEk, splitBytes_append]

@[simp] theorem encodeEk_decodeEk (ek : EncapsulationKey) : encodeEk (decodeEk ek) = ek :=
  append_splitBytes _ _ _

@[simp] theorem decodeDk_encodeDk (sk : SecretKey) : decodeDk (encodeDk sk) = sk := by
  simp only [decodeDk, encodeDk, splitBytes_append, decodeEk_encodeEk]

@[simp] theorem encodeDk_decodeDk (dk : DecapsulationKey) : encodeDk (decodeDk dk) = dk := by
  simp only [decodeDk, encodeDk, encodeEk_decodeEk, append_splitBytes]

@[simp] theorem decodeCt_encodeCt (ct : Ciphertext) : decodeCt (encodeCt ct) = ct := by
  simp only [decodeCt, encodeCt, splitBytes_append]

@[simp] theorem encodeCt_decodeCt (c : EncodedCiphertext) : encodeCt (decodeCt c) = c :=
  append_splitBytes _ _ _

def checkEncapsulationKey (ek : EncapsulationKey) : Bool := checkEk (decodeEk ek)

variable [Keccak]

def checkDecapsulationKey (dk : DecapsulationKey) : Bool := checkDk (decodeDk dk)

/-- Algorithm 16. The decapsulation key contains the PKE secret, ek, H(ek) and z. -/
def keyGenInternal (d z : Seed) : Option (EncapsulationKey × DecapsulationKey) :=
  (keygen d z).map fun (pk, sk) => (encodeEk pk, encodeDk sk)

/-- Algorithm 17 returns the shared key before the ciphertext. -/
def encapsInternal (ek : EncapsulationKey) (m : Seed) : Option (Seed × EncodedCiphertext) :=
  (encapsulate (decodeEk ek) m).map fun (ct, key) => (key, encodeCt ct)

/-- Algorithm 18. Input validation is separate from implicit rejection. -/
def decapsInternal (dk : DecapsulationKey) (c : EncodedCiphertext) : Option Seed :=
  decapsulate (decodeDk dk) (decodeCt c)

end FIPS203
