import MLKEM.Security.Specification.Experiments.Games
import MLKEM.Security.Specification.Algebra.RqBasic
import MLKEM.Security.Specification.MLWE.MLWEDistributions

/-! Concrete right-hand side of Security768.ec and Security1024.ec.
Use Formosa's coefficient-domain Rq multiplication directly. The matrix
is the inverse NTT of the sampled matrix. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

abbrev mul := Rq.mul

def sub (a b : Poly) : Poly := polyAdd a (polyNeg b)

noncomputable def iid {α : Type} (n : ℕ) (d : SubProbability α) : SubProbability (Vector α n) :=
  MLWE.dvector d n >>= fun x => pure (Vector.ofFn x)

-- EC: dshort_R_sample, two CBD(2) coefficients per uniform byte.
noncomputable def shortPoly : SubProbability Poly :=
  dnbytes >>= fun bs => pure (samplePolyCBD 2 bs)

noncomputable def uniformPoly : SubProbability Poly := iid 256 SubProbability.uniform

variable [p : Models.Gaudi.Params]

noncomputable abbrev shortVec := iid kvec shortPoly
noncomputable abbrev uniformVec := iid kvec uniformPoly

abbrev CPA := PKE.Adversary (pkey := PublicKey) (plaintext := Seed) (ciphertext := Ciphertext)
abbrev Corr := PKE.CORR_ADV (pkey := PublicKey) (skey := PKVec) (plaintext := Seed)
abbrev KGOut := Seed × PolyVec × PolyVec
abbrev EncOut := PolyVec × PolyVec × Poly

def dot (a b : PolyVec) : Poly := (Vector.zipWith mul a b).toList.foldr polyAdd zeroPoly

def mv (a : PolyMat) (s : PolyVec) : PolyVec := a.map fun row => dot row s

def transpose (a : PolyMat) : PolyMat :=
  Vector.ofFn fun i => Vector.ofFn fun j => (a[j.val])[i.val]

def pkEncode (rho : Seed) (t : PolyVec) : PublicKey := (encode12Vec (nttv t), rho)
def skEncode (s : PolyVec) : PKVec := encode12Vec (nttv s)

def decrypt (sk : PKVec) (c : Ciphertext) : Seed :=
  encode1 (sub (decodeV c.2) (dot (invnttv (decode12Vec sk)) (decodeU c.1)))

def roundedU (u : PolyVec) : PolyVec :=
  u.map fun a => a.map fun x => decompress du (compress du x)

def noise1 (a : PolyMat) (s e r e1 : PolyVec) (e2 : Poly) : Poly :=
  let u := vecAdd (mv (transpose a) r) e1
  let cu := Vector.zipWith sub (roundedU u) u
  sub (polyAdd (sub (dot e r) (dot s e1)) e2) (dot s cu)

def underBound (x : Poly) : Bool :=
  let b := q / 4 - 1 - roundRatio q (2 ^ (dv + 1))
  x.toList.all fun c => decide (min c.val (q - c.val) ≤ b)

moduletype HAdv {
  proc guess (sd : Seed, t : PolyVec, uv : PolyVec × Poly) -> Bool;
}

variable [Keccak]

def prgKG (d : Seed) : KGOut :=
  let (rho,sigma) := gCoinsDS d
  (rho, noiseVec eta1 sigma 0, noiseVec eta1 sigma kvec)

def prgEnc (r : Seed) : EncOut :=
  (noiseVec eta1 r 0, noiseVec eta2 r kvec, noise eta2 r (2*kvec))

def matrix (rho : Seed) : PolyMat := ((Models.Functional.matrix rho false).getD zeroMat).map invnttv

def kg (x : KGOut) : PublicKey × PKVec :=
  let (rho,s,e) := x
  (pkEncode rho (vecAdd (mv (matrix rho) s) e), skEncode s)

def encrypt (pk : PublicKey) (m : Seed) (x : EncOut) : Ciphertext :=
  let (r,e1,e2) := x
  let t := invnttv (decode12Vec pk.1)
  let u := vecAdd (mv (transpose (matrix pk.2)) r) e1
  let v := polyAdd (polyAdd (dot t r) e2) (decode1 m)
  (encodeU u, encodeV v)

-- EC: MLWE_PKE_Hash.CorrectnessBound.
module CorrectnessBound {
  proc main () : Bool {
    var sd : Seed, r : PolyVec, s : PolyVec, e : PolyVec, e1 : PolyVec, e2 : Poly;
    sd <$ srand;
    r <$ shortVec;
    s <$ shortVec;
    e <$ shortVec;
    e1 <$ shortVec;
    e2 <$ shortPoly;
    return !(underBound (noise1 (matrix $sd) $s $e $r $e1 $e2))
  };
}

-- EC: MLWE_H, B1 and B2. The true branch selects independent uniform samples.
module MLWE_H using (D : HAdv) {
  proc main (tr : Bool, b : Bool) : Bool {
    var sd : Seed, s : PolyVec, e : PolyVec, a : PolyMat, u0 : PolyVec, u1 : PolyVec,
      t : PolyVec, e' : Poly, v0 : Poly, v1 : Poly, b' : Bool;
    sd <$ srand;
    s <$ shortVec;
    e <$ shortVec;
    a <- if $tr then transpose (matrix $sd) else matrix $sd;
    u0 <- vecAdd (mv $a $s) $e;
    u1 <$ uniformVec;
    t <$ uniformVec;
    e' <$ shortPoly;
    v0 <- polyAdd (dot $t $s) $e';
    v1 <$ uniformPoly;
    b' <- call D.guess ($sd, $t, if $b then ($u1,$v1) else ($u0,$v0));
    return $b'
  };
}

module B1 using (A : CPA) : HAdv {
  proc guess (sd : Seed, _t : PolyVec, uv : PolyVec × Poly) : Bool {
    var pk : PublicKey, m0 : Seed, m1 : Seed, b : Bool, b' : Bool,
      r : PolyVec, e1 : PolyVec, e2 : Poly;
    pk <- pkEncode $sd ($uv).1;
    m0, m1 <- call A.choose ($pk);
    b <$ dbool;
    r <$ shortVec;
    e1 <$ shortVec;
    e2 <$ shortPoly;
    b' <- call A.guess (encrypt $pk (if $b then $m1 else $m0) ($r,$e1,$e2));
    return decide ($b' = $b)
  };
}

module B2 using (A : CPA) : HAdv {
  proc guess (sd : Seed, t : PolyVec, uv : PolyVec × Poly) : Bool {
    var m0 : Seed, m1 : Seed, b : Bool, b' : Bool, v : Poly;
    m0, m1 <- call A.choose (pkEncode $sd $t);
    b <$ dbool;
    v <- polyAdd ($uv).2 (decode1 (if $b then $m1 else $m0));
    b' <- call A.guess ((encodeU ($uv).1, encodeV $v));
    return decide ($b' = $b)
  };
}

noncomputable def mlweGaps (A : CPA) (mem : VariableAssignment) : ℝ :=
  |Pr[ MLWE_H(B1(A)).main (false,false) @ &mem : §res ] -
    Pr[ MLWE_H(B1(A)).main (false,true) @ &mem : §res ]| +
  |Pr[ MLWE_H(B2(A)).main (true,false) @ &mem : §res ] -
    Pr[ MLWE_H(B2(A)).main (true,true) @ &mem : §res ]|

noncomputable def failure (mem : VariableAssignment) : ℝ :=
  Pr[ CorrectnessBound.main () @ &mem : §res ]

end MLKEM.Security.Specification.Formosa
