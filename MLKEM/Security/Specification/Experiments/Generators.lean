import MLKEM.Security.Specification.Experiments.Challenges
import MLKEM.Security.Specification.Games.FLPRG
import MLKEM.Security.Specification.Games.PRF

/-! Security768.ec and Security1024.ec, k1–k7 and e1–e7.
Both D and DC run their experiment using the supplied coin triples.
The variables private to MLWE_PKE_HASH_PRG are local inputs here. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params]

moduletype Trial {
  proc test (x : KGOut, y : EncOut) -> Bool;
}

variable [Keccak]

module D using (A : CPA) : Trial {
  proc test (x : KGOut, y : EncOut) : Bool {
    var pk : PublicKey, m0 : Seed, m1 : Seed, b : Bool, b' : Bool, c : Ciphertext;
    pk <- (kg $x).1;
    m0, m1 <- call A.choose ($pk);
    b <$ dbool;
    c <- encrypt $pk (if $b then $m1 else $m0) $y;
    b' <- call A.guess ($c);
    return decide ($b' = $b)
  };
}

module DC using (A : Corr) : Trial {
  proc test (x : KGOut, y : EncOut) : Bool {
    var pk : PublicKey, sk : PKVec, m : Seed, c : Ciphertext;
    pk, sk <- kg $x;
    m <- call A.find ($pk, $sk);
    c <- encrypt $pk $m $y;
    return decide (decrypt $sk $c ≠ $m)
  };
}

clone MLKEM.Security.Specification.FLPRG as HS with
  type seed <- Seed, type output <- Reply, op dseed <- srand,
  op dout <- dRO, op prg <- gCoinsDS

abbrev Block := Bytes 128

clone MLKEM.Security.Specification.PRFGames as Noise with
  type D <- UInt8, type R <- Block, type K <- Seed,
  op dR <- fun _ => dnbytes, op dK <- srand, op F <- fun k i => prf 2 k i.toNat
  proof * by first | exact srand_ll | exact fun _ => dnbytes_ll

abbrev NoiseOracle := @PRFGames.PRF_Oracles UInt8 Block
abbrev NoiseTest := @PRFGames.Distinguisher UInt8 Block

-- EC: CBD2_PRF and MLKEM_PRGs_O. Each component consumes one nonce.
module Sampler using (O : NoiseOracle) {
  proc vec (start : Nat) : PolyVec {
    var v : PolyVec, i : Nat, bs : Block;
    v <- zeroVec;
    i <- 0;
    while ($i < kvec) {
      bs <- call O.f (($start + $i).toUInt8);
      v <- Vector.setIfInBounds $v $i (samplePolyCBD 2 $bs);
      i <- $i + 1;
    }
    return $v
  };
}

module B_HS_KG using (T : Trial) : HS.Distinguisher {
  proc distinguish (x : Reply) : Bool {
    var s : PolyVec, e : PolyVec, coins : Seed, b : Bool;
    Noise.PRF.k <- ($x).2;
    s <- call Sampler(Noise.PRF).vec ((0 : Nat));
    e <- call Sampler(Noise.PRF).vec (kvec);
    coins <$ srand;
    b <- call T.test ((($x).1,$s,$e), prgEnc $coins);
    return $b
  };
}

variable (T : Trial)

module B_PRF_KG using (O : NoiseOracle) : PRFGames.Test {
  proc distinguish () : Bool {
    var x : Reply, s : PolyVec, e : PolyVec, coins : Seed, b : Bool;
    x <$ dRO;
    s <- call Sampler(O).vec ((0 : Nat));
    e <- call Sampler(O).vec (kvec);
    coins <$ srand;
    b <- call T.test ((($x).1,$s,$e), prgEnc $coins);
    return $b
  };
}

module B_PRF_ENC using (O : NoiseOracle) : PRFGames.Test {
  proc distinguish () : Bool {
    var r : PolyVec, e1 : PolyVec, bs : Block, rho : Seed, s : PolyVec, e : PolyVec, b : Bool;
    r <- call Sampler(O).vec ((0 : Nat));
    e1 <- call Sampler(O).vec (kvec);
    bs <- call O.f ((2*kvec).toUInt8);
    rho <$ srand;
    s <$ shortVec;
    e <$ shortVec;
    b <- call T.test (($rho,$s,$e), ($r,$e1,samplePolyCBD 2 $bs));
    return $b
  };
}

/-- Three inequalities per reduction, grouped by the trial they test. -/
noncomputable def generatorBounds (mem : VariableAssignment)
    (hsadv prfadv : ℝ) : Prop :=
  |Pr[ HS.IND(HS.PRGr,B_HS_KG(T)).main () @ &mem : §res ] -
    Pr[ HS.IND(HS.PRGi,B_HS_KG(T)).main () @ &mem : §res ]| ≤ hsadv ∧
  |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG T)).main () @ &mem : §res ] -
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG T)).main () @ &mem : §res ]| ≤ prfadv ∧
  |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC T)).main () @ &mem : §res ] -
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC T)).main () @ &mem : §res ]| ≤ prfadv

end MLKEM.Security.Specification.Formosa
