import MLKEM.Models.Functional.MLKEM
import MLKEM.Security.Specification.Instantiation.Distributions
import MLKEM.Security.Specification.Games.KEM_ROM

/-! MLKEMSecurity.ec, SPEC_MODEL and MLKEM_Op. Both games use the
same encoding of the public interface and the same oracle. Split the
deterministic code at the single call to G on (message, public key hash).
The standalone source game has no dependency on Aeneas. -/

set_option ec.strict true
namespace MLKEM.Security.Specification
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

abbrev Query := Seed × Seed
abbrev Reply := Seed × Seed

variable [p : Models.Gaudi.Params]

structure Operations where
  keygen : Seed → Seed → PublicKey × SecretKey
  validEk : PublicKey → Bool
  validDk : SecretKey → Ciphertext → Bool
  encQuery : PublicKey → Seed → Query
  decQuery : SecretKey → Ciphertext → Query
  encaps : PublicKey → Seed → Reply → Ciphertext × Seed
  decaps : SecretKey → Ciphertext → Reply → Seed

section
variable [Keccak]

/-- The termination fact proved for SHAKE in Correctness.ec. Our abstract
Keccak interface by itself permits streams containing only rejections. -/
def MatrixTotal : Prop := ∀ (rho : Seed) (tr : Bool), ∃ a, Models.Functional.matrix rho tr = some a

def source : Operations where
  keygen d z := (Models.Functional.keygen d z).getD default
  validEk := checkEk
  validDk sk _ := checkDk sk
  encQuery pk m := (m, hPk pk)
  decQuery sk c := (Models.Functional.KPKE.decrypt sk.1 c, sk.2.2.1)
  encaps pk m kr := ((Models.Functional.KPKE.encrypt pk m kr.2).getD ctZero, kr.1)
  decaps sk c kr :=
    let m := Models.Functional.KPKE.decrypt sk.1 c
    let expected := (Models.Functional.KPKE.encrypt sk.2.1 m kr.2).getD ctZero
    if expected != c then rejectKey sk.2.2.2 c else kr.1

theorem keygen_some (total : MatrixTotal) (d z : Seed) :
    Models.Functional.keygen d z = some (source.keygen d z) := by
  obtain ⟨a, ha⟩ := total (gCoinsDS d).1 false
  simp [source, Models.Functional.keygen, Models.Functional.KPKE.keygen, ha]

theorem encrypt_some (total : MatrixTotal) (pk : PublicKey) (m r : Seed) :
    ∃ c, Models.Functional.KPKE.encrypt pk m r = some c := by
  obtain ⟨a, ha⟩ := total pk.2 true
  simp [Models.Functional.KPKE.encrypt, ha]

end

namespace Games

clone MLKEM.Security.Specification.KEM_ROM as Model with
  type in_t <- Query, type out_t <- Reply,
  type pkey <- PublicKey, type skey <- SecretKey, type key <- Seed,
  type ciphertext <- Ciphertext, op dkey <- srand
  proof * by first | exact srand_ll | exact srand_uni | exact srand_fu

clone GaudisCrypt.EC.PROM.FullRO as RO with
  type in_t <- Query, type out_t <- Reply,
  op dout <- fun _ => dRO, type d_in_t <- Unit, type d_out_t <- Bool

abbrev Hash := @POracle Query Reply
abbrev Adversary := KEM_ROM.CCA_ADV (in_t := Query) (out_t := Reply)
  (pkey := PublicKey) (key := Seed) (ciphertext := Ciphertext)

variable (impl : Operations)

module Scheme using (O : Hash) : (KEM.Scheme (pkey := PublicKey) (skey := SecretKey)
    (key := Seed) (ciphertext := Ciphertext)) {
  proc kg () : (PublicKey × SecretKey) {
    var d : Seed, z : Seed;
    d <$ srand;
    z <$ srand;
    return impl.keygen $d $z
  };
  proc enc (pk : PublicKey) : (Ciphertext × Seed) {
    var m : Seed, kr : Reply, ck : Ciphertext × Seed;
    m <$ srand;
    ck <- (ctZero, ssZero);
    if (impl.validEk $pk) {
      kr <- call O.get (impl.encQuery $pk $m);
      ck <- impl.encaps $pk $m $kr;
    }
    return $ck
  };
  proc dec (sk : SecretKey, c : Ciphertext) : (Option Seed) {
    var kr : Reply, k : Seed;
    k <- ssZero;
    if (impl.validDk $sk $c) {
      kr <- call O.get (impl.decQuery $sk $c);
      k <- impl.decaps $sk $c $kr;
    }
    return some $k
  };
}

noncomputable def win (A : Adversary) (mem : VariableAssignment) : ℝ :=
  Pr[ Model.CCA(RO.RO.asRO,(Scheme impl),A).main () @ &mem : §res ]

noncomputable def advantage (A : Adversary) (mem : VariableAssignment) :=
  |win impl A mem - 1/2|

end Games
end MLKEM.Security.Specification
