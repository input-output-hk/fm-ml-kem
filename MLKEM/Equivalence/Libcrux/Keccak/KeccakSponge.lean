import MLKEM.Equivalence.Libcrux.Keccak.KeccakOutput

/-! Relate the extracted input loop to the specification by tracking the
unprocessed suffix. After padding, the Rust state has already undergone
the first squeeze permutation. The output proof accounts for that step. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202
open Equivalence.Statements (byte readBytes Writes HashAgreement)
open generic_keccak.portable
attribute [local instance] keccak

private abbrev loader := KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1
private abbrev single (src : Buf) := Aeneas.Std.Array.make 1#usize [src] (by simp)

private def inputBlock (rate : Nat) (xs : List UInt8) (i : Nat) :=
  if i < rate then xs[i]?.getD 0 else 0

private theorem etaState (a : State64) : (⟨a.st⟩ : State64) = a := rfl

private theorem absorbBlock (s : Models.Gaudi.State) (rate : Usize) (src : Buf) (off : Usize)
    (le : rate.val ≤ 200) (al : rate.val % 8 = 0)
    (fits : off.val+rate.val ≤ src.val.length) :
    KeccakState.absorb_block rate item loader (encode s) (single src) off =
      ok (encode (keccakF (injectBlock s (inputBlock rate.val ((readBytes src).drop off.val))))) := by
  have one : (single src).index_usize 0#usize = ok src := rfl
  have block : simd.portable.load_block rate (encode s).st src off =
      ok (encode (injectBlock s (inputBlock rate.val ((readBytes src).drop off.val)))).st := by
    apply loadBlock _ _ _ _ _ le al fits
    · intro i hi
      have hh : off.val+i < src.val.length := by omega
      rw [inputBlock, if_pos hi, List.getElem?_drop, readBytes, List.getElem?_map,
        List.getElem?_eq_getElem hh, getElem!_pos src.val (off.val+i) hh]
      rfl
    · intro i hi
      exact if_neg (by omega)
  simp [KeccakState.absorb_block, KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_block,
    one, block, etaState, keccakF_eq]

private theorem absorbLast (s : Models.Gaudi.State) (d : UInt8) (dom : d = 6 ∨ d = 31)
    (rate : Usize) (src : Buf) (off len : Usize)
    (le : rate.val ≤ 200) (al : rate.val % 8 = 0)
    (lt : len.val < rate.val) (eq : off.val+len.val = src.val.length) :
    KeccakState.absorb_final rate (byte d) item loader (encode s) (single src) off len =
      ok (encode (keccakF (injectBlock s (padded rate.val d ((readBytes src).drop off.val))))) := by
  have one : (single src).index_usize 0#usize = ok src := rfl
  have last := loadLast s d dom rate src off len le al lt eq
  simp [KeccakState.absorb_final, KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_last,
    one, last, etaState, keccakF_eq]

private def Remaining (r : Nat) (d : UInt8) (xs : List UInt8) (q i : Nat) (a : State64) : Prop :=
  ∃ s, a = encode s ∧
    absorbBlocks r d (q-i) (xs.drop (i*r)) s = absorb r d xs

theorem keccak1_eq (rate : Usize) (d : UInt8) (dom : d = 6 ∨ d = 31) (src dst : Buf)
    (hr : 0 < rate.val) (le : rate.val ≤ 200) (al : rate.val % 8 = 0) :
    Writes (keccak1 rate (byte d) src dst) (sponge rate.val d (readBytes src) dst.val.length) := by
  obtain ⟨q,hq,eq⟩ := UScalar.div_spec src.len (y := rate) (by omega)
  obtain ⟨rem,hm,em⟩ := spec_imp_exists (UScalar.rem_spec src.len (y := rate) (by omega))
  change q.val = src.val.length / rate.val at eq
  change rem.val = src.val.length % rate.val at em
  have lt : rem.val < rate.val := em.trans_lt (Nat.mod_lt _ hr)
  have size : q.val*rate.val + rem.val = src.val.length := by
    rw [eq,em,Nat.mul_comm,Nat.div_add_mod]
  apply spec_imp_exists
  simp only [keccak1, new_eq, bind_ok, hq, hm, keccak1_loop0]
  have init : Remaining rate.val d (readBytes src) q.val 0 (encode initialState) := by
    refine ⟨_,rfl,?_⟩
    simp [absorb,readBytes,eq,initialState]
  apply WP.spec_bind (Pₘ := Remaining rate.val d (readBytes src) q.val q.val)
  swap
  · intro b hb
    obtain ⟨s,hs,done⟩ := hb
    rw [Nat.sub_self, absorbBlocks] at done
    have eo := wrapSub src.len rem (by change rem.val ≤ src.val.length; omega)
    change _ = src.val.length - rem.val at eo
    have last := absorbLast s d dom rate src (Usize.wrapping_sub src.len rem) rem le al lt (by omega)
    rw [show (Usize.wrapping_sub src.len rem).val = q.val*rate.val by omega, done] at last
    obtain ⟨out,ho,hv⟩ := finish_eq rate d (readBytes src) dst hr le
    rw [hs, lift, bind_ok, last, bind_ok]
    change finish rate dst (encode (keccakF (absorb rate.val d (readBytes src)))) ⦃ z =>
      z.val = (sponge rate.val d (readBytes src) dst.val.length).toList.map byte ⦄
    rw [ho, WP.spec_ok]
    exact hv
  apply Matrix.forRange q _ (Remaining rate.val d (readBytes src) q.val) _ _ init
  · intro r b _ _ hn hb
    unfold Matrix.Next at hn
    simp [keccak1_loop0.body, hn, hb]
  · intro r r' b hi _ hn hb
    unfold Matrix.Next at hn
    obtain ⟨s,hs,hb⟩ := hb
    have fit := Nat.mul_le_mul_right rate.val hi
    rw [Nat.succ_mul] at fit
    have mx := sliceBound src
    have he := wrapMul r.start rate (by omega)
    have block := absorbBlock s rate src (Usize.wrapping_mul r.start rate) le al (by omega)
    rw [he] at block
    have step : Remaining rate.val d (readBytes src) q.val (r.start.val+1)
        (encode (keccakF (injectBlock s (inputBlock rate.val ((readBytes src).drop (r.start.val*rate.val)))))) := by
      refine ⟨_,rfl,?_⟩
      rw [show q.val-r.start.val = q.val-(r.start.val+1)+1 by omega, absorbBlocks, List.drop_drop] at hb
      rw [Nat.succ_mul]
      exact hb
    simp [keccak1_loop0.body, hn, hs, lift, block, step]

/-- The SHA-3 and SHAKE implementations used by portable libcrux agree
with the executable FIPS 202 instance, including incremental SHAKE128. -/
theorem hashAgreement : HashAgreement := by
  constructor
  · intro dst src len
    have h := keccak1_eq 136#usize 6 (.inl rfl) src dst (by decide) (by decide) (by decide)
    rw [len] at h
    exact h
  · intro dst src len
    have h := keccak1_eq 72#usize 6 (.inl rfl) src dst (by decide) (by decide) (by decide)
    rw [len] at h
    exact h
  · intro dst src
    exact keccak1_eq 136#usize 31 (.inr rfl) src dst (by decide) (by decide) (by decide)
  · exact shake128_agreement

end MLKEM.Equivalence.Libcrux.SHA3
