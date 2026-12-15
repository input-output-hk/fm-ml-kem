import MLKEM.Security.Specification.Games.KEM
import GaudisCrypt.Lib.EC.PROM

/-! KEM_ROM.ec, theories KEM_ROM and KEM_ROM_x2. The scheme and adversary receive only
the get projection of the oracle. The game has access to init as well. -/

set_option ec.strict true
namespace MLKEM.Security.Specification
open GaudisCrypt GaudisCrypt.EC

variable {in_t out_t : Type}

moduletype Oracle {
  proc init () -> Unit;
  proc get (x : in_t) -> out_t;
}

moduletype POracle {
  proc get (x : in_t) -> out_t;
}

module_subtype (@Oracle in_t out_t) <: (POracle (in_t := in_t) (out_t := out_t))
module_subtype (@PROM.FullRO.RO_T in_t out_t) <: (Oracle (in_t := in_t) (out_t := out_t))
module_subtype (@PROM.FullRO.FRO_T in_t out_t) <: (Oracle (in_t := in_t) (out_t := out_t))

namespace KEM_ROM
variable {pkey skey key ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited key] [Inhabited ciphertext]
open scoped Classical

theory_params where
  dkey : SubProbability key
  dkey_ll : is_lossless dkey
  dkey_uni : is_uniform dkey
  dkey_fu : is_full dkey

abbrev Scheme := (@POracle in_t out_t) →ₘ
  (KEM.Scheme (pkey := pkey) (skey := skey) (key := key) (ciphertext := ciphertext))

module Correctness using (H : @Oracle in_t out_t, S : Scheme) {
  proc main () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, k : key, k' : Option key;
    _ <- call H.init ();
    pk, sk <- call S(H).kg ();
    c, k <- call S(H).enc ($pk);
    k' <- call S(H).dec ($sk, $c);
    return decide ($k' ≠ some $k)
  };
}

abbrev CCA_ADV := (@POracle in_t out_t) ×ₘ (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) →ₘ
  (KEM.Adversary (pkey := pkey) (key := key) (ciphertext := ciphertext))

module_var CCA.cstar : Option ciphertext
module_var CCA.sk : skey

module CCA.O using (H : @Oracle in_t out_t, S : Scheme) : (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {
  proc dec (c : ciphertext) : (Option key) {
    var k : Option key;
    k <- none;
    if (some $c ≠ $CCA.cstar) {
      k <- call S(H).dec ($CCA.sk, $c);
    }
    return $k
  };
}

module CCA using (H : @Oracle in_t out_t, S : Scheme, A : CCA_ADV) {
  proc main () : Bool {
    var pk : pkey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    _ <- call H.init ();
    CCA.cstar <- none;
    pk, CCA.sk.intoGlobal <- call S(H).kg ();
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call S(H).enc ($pk);
    CCA.cstar <- some ($ck0).1;
    b' <- call A(H,CCA.O(H,S)).guess ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
}

end KEM_ROM


namespace KEM_ROM_x2
variable {in₂ out₂ : Type}

moduletype Oracle_x2 {
  proc init () -> Unit;
  proc get1 (x : in_t) -> out_t;
  proc get2 (x : in₂) -> out₂;
}

moduletype POracle_x2 {
  proc get1 (x : in_t) -> out_t;
  proc get2 (x : in₂) -> out₂;
}

module_subtype (@Oracle_x2 in_t out_t in₂ out₂) <:
  (POracle_x2 (in_t := in_t) (out_t := out_t) (in₂ := in₂) (out₂ := out₂))

module RO_x2 using (H1 : @PROM.FullRO.RO_T in_t out_t, H2 : @PROM.FullRO.RO_T in₂ out₂) :
    (@Oracle_x2 in_t out_t in₂ out₂) {
  proc init () : Unit {
    _ <- call H1.init ();
    _ <- call H2.init ();
    return ()
  };
  proc get1 = H1.get;
  proc get2 = H2.get;
}

variable {pkey skey key ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited key] [Inhabited ciphertext]
open scoped Classical

theory_params where
  dkey : SubProbability key
  dkey_ll : is_lossless dkey
  dkey_uni : is_uniform dkey
  dkey_fu : is_full dkey

abbrev Scheme := (@POracle_x2 in_t out_t in₂ out₂) →ₘ
  (KEM.Scheme (pkey := pkey) (skey := skey) (key := key) (ciphertext := ciphertext))

module Correctness using (H : @Oracle_x2 in_t out_t in₂ out₂, S : Scheme) {
  proc main () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, k : key, k' : Option key;
    _ <- call H.init ();
    pk, sk <- call S(H).kg ();
    c, k <- call S(H).enc ($pk);
    k' <- call S(H).dec ($sk, $c);
    return decide ($k' ≠ some $k)
  };
}

abbrev CCA_ADV := (@POracle_x2 in_t out_t in₂ out₂) ×ₘ (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) →ₘ
  (KEM.Adversary (pkey := pkey) (key := key) (ciphertext := ciphertext))

module_var CCA.cstar : Option ciphertext
module_var CCA.sk : skey

module CCA.O using (H : @Oracle_x2 in_t out_t in₂ out₂, S : Scheme) : (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {
  proc dec (c : ciphertext) : (Option key) {
    var k : Option key;
    k <- none;
    if (some $c ≠ $CCA.cstar) {
      k <- call S(H).dec ($CCA.sk, $c);
    }
    return $k
  };
}

module CCA using (H : @Oracle_x2 in_t out_t in₂ out₂, S : Scheme, A : CCA_ADV) {
  proc main () : Bool {
    var pk : pkey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    _ <- call H.init ();
    CCA.cstar <- none;
    pk, CCA.sk.intoGlobal <- call S(H).kg ();
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call S(H).enc ($pk);
    CCA.cstar <- some ($ck0).1;
    b' <- call A(H,CCA.O(H,S)).guess ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
}

end KEM_ROM_x2

end MLKEM.Security.Specification
