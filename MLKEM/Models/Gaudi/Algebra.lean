import FIPS203.Algebra

/-! Compatibility names for the existing proofs. The definitions live in FIPS203. -/

namespace MLKEM.Models.Gaudi
export FIPS203 (
  Variant Params params512 params768 params1024 q Coeff Poly IPoly Bytes
  roundRatio compress decompress zeroPoly polyAdd polyNeg br zroot sum128 ntt
  invntt cmplxMul basemul kvec du dv eta1 eta2 PolyVec PolyMat zeroVec zeroMat
  setEntry nttv invnttv vecAdd nttDotp nttMmul)

namespace Params
export FIPS203.Params (variant)
end Params

namespace Variant
export FIPS203.Variant (mlkem512 mlkem768 mlkem1024)
end Variant

end MLKEM.Models.Gaudi
