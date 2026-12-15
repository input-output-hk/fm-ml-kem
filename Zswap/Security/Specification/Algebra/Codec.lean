import Zswap.Security.Specification.Algebra.NTTInverse
import Zswap.Models.Gaudi.Serialization

/-! Serialization.ec. Read a bit from a packed word and reconstruct a
word from its low bits. This works at every ML-KEM compression width. -/

namespace Zswap.Security.Specification.Codec
open Models.Gaudi Rq

def bits (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map fun i => f i * 2^i).sum

theorem bits_succ (n : ℕ) (f : ℕ → ℕ) :
    bits (n+1) f = bits n f + f n * 2^n := by
  simp [bits, List.range_succ]

theorem bits_lt (n : ℕ) {f : ℕ → ℕ} (h : ∀ i, f i < 2) : bits n f < 2^n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits_succ, pow_succ]
    have := h n
    interval_cases v : f n <;> simp <;> omega

theorem read (n k : ℕ) {f : ℕ → ℕ} (h : ∀ i, f i < 2) (hk : k < n) :
    bits n f / 2^k % 2 = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bits_succ]
    by_cases he : k = n
    · subst k
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (bits_lt _ h),
        Nat.zero_add, Nat.mod_eq_of_lt (h n)]
    · have hp : 2^k * 2 ∣ (2:ℕ)^n := by
        rw [← pow_succ]; exact pow_dvd_pow _ (by omega)
      obtain ⟨d,hd⟩ := hp
      rw [hd, show f n * (2^k * 2 * d) = (f n * d * 2) * 2^k by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact ih (by omega)

theorem restore (x n : ℕ) : bits n (fun j => x / 2^j % 2) = x % 2^n := by
  induction n with
  | zero => simp [bits, Nat.mod_one]
  | succ n ih =>
    rw [bits_succ, ih, pow_succ, Nat.mod_mul, Nat.mul_comm (_ % 2)]


def digit {n : ℕ} (w : ℕ) (xs : Vector ℕ n) (i : ℕ) :=
  xs.getD (i/w) 0 / 2^(i%w) % 2

def stream {s : ℕ} (b : Bytes s) (i : ℕ) :=
  (b.getD (i/8) 0).toNat / 2^(i%8) % 2

theorem encoded {n s : ℕ} (w : ℕ) (xs : Vector ℕ n) (i : ℕ) (hi : i < s) :
    ((byteEncode w xs s).getD i 0).toNat = bits 8 (fun j => digit w xs (8*i+j)) := by
  rw [at_index _ _ hi, byteEncode, Vector.getElem_ofFn]
  exact Nat.mod_eq_of_lt (bits_lt 8 (fun _ => Nat.mod_lt _ (by decide)))

theorem decoded {n s : ℕ} (w : ℕ) (b : Bytes s) (i : ℕ) (hi : i < n) :
    (byteDecode w b n).getD i 0 = bits w (fun j => stream b (w*i+j)) := by
  rw [at_index _ _ hi, byteDecode, Vector.getElem_ofFn]
  rfl

theorem decoded_lt {n s : ℕ} (w : ℕ) (b : Bytes s) (i : ℕ) (hi : i < n) :
    (byteDecode w b n)[i] < 2^w := by
  rw [← at_index _ 0 hi, decoded w b i hi]
  exact bits_lt _ (fun _ => Nat.mod_lt _ (by decide))

theorem stream_encode {n s : ℕ} (w : ℕ) (xs : Vector ℕ n) (i : ℕ) (hi : i < 8*s) :
    stream (byteEncode w xs s) i = digit w xs i := by
  rw [stream, encoded w xs _ (by omega), read 8 (i%8) (f := fun j => digit w xs (8*(i/8)+j)) (fun _ => Nat.mod_lt _ (by decide)) (by omega),
    Nat.div_add_mod]

theorem digit_decode {n s : ℕ} (w : ℕ) (hw : 0 < w) (b : Bytes s) (i : ℕ) (hi : i < w*n) :
    digit w (byteDecode w b n) i = stream b i := by
  rw [digit, decoded w b _ ((Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])),
    read w (i%w) (f := fun j => stream b (w*(i/w)+j)) (fun _ => Nat.mod_lt _ (by decide)) (Nat.mod_lt i hw), Nat.div_add_mod]

theorem decode_encode {n s : ℕ} (w : ℕ) (hw : 0 < w) (len : w*n = 8*s)
    (xs : Vector ℕ n) (bound : ∀ i (hi : i < n), xs[i] < 2^w) :
    byteDecode w (byteEncode w xs s) n = xs := by
  apply Vector.ext
  intro i hi
  rw [← at_index _ 0 hi, decoded w _ _ hi]
  have h : bits w (fun j => stream (byteEncode w xs s) (w*i+j)) =
      bits w (fun j => xs[i] / 2^j % 2) := by
    apply congrArg List.sum
    refine List.map_congr_left ?_
    intro j hj
    have hj' := List.mem_range.mp hj
    have hm := Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ] at hm
    dsimp only
    rw [stream_encode (s := s) w xs (w*i+j) (by omega), digit, Nat.mul_add_div hw,
      Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj', at_index _ _ hi]
  rw [h, restore, Nat.mod_eq_of_lt (bound i hi)]

theorem encode_decode {n s : ℕ} (w : ℕ) (hw : 0 < w) (len : w*n = 8*s) (b : Bytes s) :
    byteEncode w (byteDecode w b n) s = b := by
  apply Vector.ext
  intro i hi
  apply UInt8.toNat_inj.mp
  rw [← at_index _ 0 hi, encoded w _ _ hi]
  have h : bits 8 (fun j => digit w (byteDecode w b n) (8*i+j)) =
      bits 8 (fun j => b[i].toNat / 2^j % 2) := by
    apply congrArg List.sum
    refine List.map_congr_left ?_
    intro j hj
    have hj' := List.mem_range.mp hj
    dsimp only
    rw [digit_decode (n := n) w hw b (8*i+j) (by omega), stream, Nat.mul_add_div (by decide : 8 > 0),
      Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj', at_index _ _ hi]
  rw [h, restore, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

end Zswap.Security.Specification.Codec
