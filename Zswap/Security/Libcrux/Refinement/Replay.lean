import Zswap.Security.Libcrux.Refinement.Operations

/-! Plug the actual SHA3-512 reply into the very same handler used in
the game. This recovers the original calls even on diverging inputs.
These equalities make no claim that SHA3-512 is a random oracle. -/

namespace Zswap.Security.Libcrux
open Specification
open Models.Gaudi Equivalence.Statements Zswap.Equivalence Zswap.Equivalence.Libcrux Aeneas.Std

variable [p : Params] [Keccak]

def concreteReply (q : Query) : Reply := gMhpk q.1 q.2

theorem replay_encaps (h : HashAgreement) (pk : PublicKey) (m : Seed) :
    (do let q ← encInput pk m
        encapsWith (answer q (concreteReply q)) ((portable p).packEk pk) (packSeed m)) =
      (portable p).encaps ((portable p).packEk pk) (packSeed m) := by
  rw [enc_input h, bind_tc_ok,
    encaps_reply h pk m _ _ (answer_at (source.encQuery pk m) _), split_join,
    rustToPure.encapsulate h]
  rfl

theorem replay_decaps (h : HashAgreement) (sk : SecretKey) (ct : Ciphertext) :
    (do let q ← decInput sk ct
        decapsWith (answer q (concreteReply q)) ((portable p).packDk sk) ((portable p).packCt ct)) =
      (portable p).decaps ((portable p).packDk sk) ((portable p).packCt ct) := by
  rw [dec_input, bind_tc_ok,
    decaps_reply h sk ct _ _ (answer_at (source.decQuery sk ct) _), split_join,
    rustToPure.decapsulate h]
  rfl

/-- Equality of the entire Gaudi scheme, including its interaction
with any oracle supplied by the surrounding game. -/
theorem scheme_eq (h : HashAgreement) (t : MatrixTotal) :
    Games.Scheme (rust h t) = Games.Scheme source := by rw [rust_eq]

end Zswap.Security.Libcrux
