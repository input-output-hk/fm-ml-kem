import MLKEM.Security.Specification.FO_TT.Tight
import MLKEM.Security.Specification.Games.KEM_ROM

/-! FO_UU.ec 1–120. Two-oracle transform with a keyed rejection function. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]

variable {key K : Type} [Inhabited key] [Inhabited K]

theory_params where
  dplaintext : SubProbability plaintext
  dplaintext_fu : is_full dplaintext
  dplaintext_ll : is_lossless dplaintext
  dplaintext_uni : is_uniform dplaintext
  randd : SubProbability randomness
  randd_ll : is_lossless randd
  kg : SubProbability (pkey × skey)
  kg_ll : is_lossless kg
  enc : randomness → pkey → plaintext → ciphertext
  dec : skey → ciphertext → Option plaintext
  qH : ℤ
  ge0_qH : 0 ≤ qH
  qV : ℤ
  ge0_qV : 0 ≤ qV
  qP : ℤ
  ge0_qP : 0 ≤ qP
  qHC : ℤ
  ge0_qHC : 0 ≤ qHC
  dkey : SubProbability key
  dkey_ll : is_lossless dkey
  dkey_uni : is_uniform dkey
  dkey_fu : is_full dkey
  dK : SubProbability K
  dK_ll : is_lossless dK
  F : K → ciphertext → key
  qHT : ℤ
  ge0_qHT : 0 ≤ qHT
  qHU : ℤ
  ge0_qHU : 0 ≤ qHU
  qD : ℤ
  ge0_qD : 0 ≤ qD

-- EC: clone import FO_TT as TT.
-- The clone includes the preceding correctness and recovery reductions.
set_option maxHeartbeats 3000000 in
clone MLKEM.Security.Specification.FO_TT as T with
  type plaintext <- plaintext, type pkey <- pkey, type skey <- skey,
  type ciphertext <- ciphertext, type randomness <- randomness,
  op dplaintext <- dplaintext, op randd <- randd, op kg <- kg,
  op enc <- enc, op dec <- dec, op qH <- qH, op qP <- qP, op qV <- qV, op qHC <- qHC
  proof * by first | exact dplaintext_ll | exact dplaintext_fu | exact dplaintext_uni | exact randd_ll | exact kg_ll | exact ge0_qH | exact ge0_qV | exact ge0_qP | exact ge0_qHC

clone MLKEM.Security.Specification.KEM_ROM_x2 as KEMROMx2 with
  type in_t <- plaintext, type out_t <- randomness, type in₂ <- plaintext, type out₂ <- key,
  type pkey <- pkey, type skey <- (pkey × skey) × K, type key <- key,
  type ciphertext <- ciphertext, op dkey <- dkey
  proof * by first | exact dkey_ll | exact dkey_uni | exact dkey_fu

clone GaudisCrypt.EC.PROM.FullRO as RO1 with
  type in_t <- plaintext, type out_t <- randomness,
  op dout <- fun _ => randd, type d_in_t <- Unit, type d_out_t <- Bool

clone GaudisCrypt.EC.PROM.FullRO as RO2 with
  type in_t <- plaintext, type out_t <- key,
  op dout <- fun _ => dkey, type d_in_t <- Unit, type d_out_t <- Bool

module HT using (H : KEMROMx2.POracle_x2) : T.Hash {
  proc get = H.get1;
}

module UU using (H : KEMROMx2.POracle_x2) : (KEM.Scheme (pkey := pkey)
    (skey := (pkey × skey) × K) (ciphertext := ciphertext) (key := key)) {
  proc kg () : (pkey × ((pkey × skey) × K)) {
    var kp : pkey × skey, k : K;
    kp <$ kg;
    k <$ dK;
    return (($kp).1, ($kp, $k))
  };
  proc enc (pk : pkey) : (ciphertext × key) {
    var m : plaintext, c : ciphertext, k : key;
    m <$ dplaintext;
    c <- call T.TT(HT(H)).enc ($pk, $m);
    k <- call H.get2 ($m);
    return ($c, $k)
  };
  proc dec (sk : (pkey × skey) × K, c : ciphertext) : (Option key) {
    var m' : Option plaintext, k : key;
    k <- default;
    m' <- call T.TT(HT(H)).dec (($sk).1, $c);
    if ($m' = none) {
      k <- F ($sk).2 $c;
    } else {
      k <- call H.get2 (@oget plaintext _ $m');
    }
    return some $k
  };
}

module B_UC using (H : T.Hash) : (PKE.CORR_ADV (pkey := pkey)
    (skey := pkey × skey) (plaintext := plaintext)) {
  proc find (_pk : pkey, _sk : pkey × skey) : plaintext {
    var m : plaintext;
    m <$ dplaintext;
    return $m
  };
}

-- Resume this theory in a new file. Gaudí matches section variables by name.
set_option hygiene false in
scoped macro "uu_variables" : command =>
  `(variable {plaintext randomness pkey skey ciphertext : Type}
    [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
    [Inhabited skey] [Inhabited ciphertext]
    [DecidableEq plaintext] [Fintype plaintext]
    {key K : Type} [Inhabited key] [Inhabited K]
    (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
      (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K)))

end MLKEM.Security.Specification.FO_UU
