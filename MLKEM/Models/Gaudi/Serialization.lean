import MLKEM.Models.Gaudi.Algebra
import FIPS203.Serialization

/-! Compatibility names for the existing proofs. The definitions live in FIPS203. -/

namespace MLKEM.Models.Gaudi
export FIPS203 (
  byteEncode byteDecode Seed State Keccak split64 encode1 decode1 PKVec PublicKey
  SecretKey CtVec CtPoly Ciphertext encodeVec decodeVec encode12Vec decode12Vec
  encodeU decodeU encodeV decodeV checkEk ctZero ssZero gCoinsDS gMhpk hPk
  rejectKey checkDk prf)

namespace Keccak
export FIPS203.Keccak (sha3_256 sha3_512 shake256 shake128Absorb shake128Squeeze)
end Keccak

end MLKEM.Models.Gaudi
