import Zswap.Equivalence.Statements.Wire

/-! Hypotheses about the extracted hash primitives. These mention only the hash
interfaces. In particular they impose no bound on rejection sampling. -/

namespace Zswap.Equivalence.Statements
open Models.Gaudi Models.Libcrux.libcrux_sha3.portable
open Aeneas.Std (Slice U8 Result)

abbrev ByteSlice := Slice U8

def readBytes (xs : ByteSlice) : List UInt8 :=
  xs.val.map fun b => UInt8.ofBitVec b.bv

def Writes {n : Nat} (result : Result ByteSlice) (expected : Bytes n) : Prop :=
  ∃ out, result = .ok out ∧ out.val = expected.toList.map byte

variable [Keccak]

/-- The private-key validator needs only SHA3-256. -/
def Hash256Agreement : Prop :=
  ∀ dst src : ByteSlice, dst.val.length = 32 →
    Writes (sha256 dst src) (Keccak.sha3_256 (readBytes src))

/-- The first Rust squeeze reads three consecutive Gaudi blocks. Only the
post-squeeze states need to be related for subsequent single-block calls. -/
def Shake128Agreement : Prop :=
  ∃ (initial : KeccakState) (related : KeccakState → State → Prop),
    incremental.shake128_init = .ok initial ∧
    (∀ input dst : ByteSlice, input.val.length = 34 → dst.val.length = 504 →
      let s₀ := Keccak.shake128Absorb (readBytes input)
      let (s₁, b₁) := Keccak.shake128Squeeze s₀
      let (s₂, b₂) := Keccak.shake128Squeeze s₁
      let (s₃, b₃) := Keccak.shake128Squeeze s₂
      ∃ absorbed next out,
        incremental.shake128_absorb_final initial input = .ok absorbed ∧
        incremental.shake128_squeeze_first_three_blocks absorbed dst = .ok (next, out) ∧
        out.val = (b₁ ++ b₂ ++ b₃).toList.map byte ∧ related next s₃) ∧
    (∀ rust spec (dst : ByteSlice), related rust spec → dst.val.length = 168 →
      let (spec', block) := Keccak.shake128Squeeze spec
      ∃ next out,
        incremental.shake128_squeeze_next_block rust dst = .ok (next, out) ∧
        out.val = block.toList.map byte ∧ related next spec')

structure HashAgreement : Prop where
  h : Hash256Agreement
  g : ∀ dst src : ByteSlice, dst.val.length = 64 →
    Writes (sha512 dst src) (Keccak.sha3_512 (readBytes src))
  shake : ∀ dst src : ByteSlice,
    Writes (shake256 dst src) (Keccak.shake256 (readBytes src) dst.val.length)
  xof : Shake128Agreement

end Zswap.Equivalence.Statements
