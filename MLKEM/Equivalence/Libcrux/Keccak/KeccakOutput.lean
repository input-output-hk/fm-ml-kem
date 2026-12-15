import MLKEM.Equivalence.Libcrux.Keccak.KeccakShake

/-! The output phase of the extracted one-shot sponge. Emitted records
the prefix already written and the stream produced by any future number
of squeezes, so the final partial block uses the same permutation orbit. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202
open Equivalence.Statements (byte readBytes)
open generic_keccak.portable
abbrev Buf := Equivalence.Statements.ByteSlice
abbrev squeezeBytes := KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze

private def stream (r t : Nat) (s : Models.Gaudi.State) := (blocks r t s).map byte

private theorem stream_len (r t : Nat) (s : Models.Gaudi.State) : (stream r t s).length = t*r := by
  induction t generalizing s with
  | zero => simp [stream, blocks]
  | succ t ih =>
    unfold stream at *
    rw [blocks]
    simp only [squeeze, List.map_append, List.length_append, List.length_map, Vector.length_toList]
    simp only [List.length_map] at ih
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem stream_step (r t : Nat) (s : Models.Gaudi.State) :
    stream r (t+1) s = (output r (keccakF s)).toList.map byte ++ stream r t (keccakF s) := by
  simp [stream, blocks, squeeze]

private theorem ceil_eq (n r : Nat) (hr : 0 < r) :
    (n+r-1)/r = n/r + (if n%r = 0 then 0 else 1) := by
  have hd := Nat.div_add_mod n r
  have hm := Nat.mod_lt n hr
  rw [show n+r-1 = r*(n/r) + (n%r+r-1) by omega, Nat.mul_add_div hr]
  split
  · rw [Nat.div_eq_of_lt (show n%r+r-1 < r by omega)]
  · have eq : (n%r+r-1)/r = 1 := by
      rw [Nat.div_eq_sub_div hr (by omega), Nat.div_eq_of_lt (by omega)]
    rw [eq]

private theorem sponge_eq (r : Nat) (d : UInt8) (xs : List UInt8) (n : Nat) (hr : 0 < r) :
    (sponge r d xs n).toList.map byte =
      (stream r (n/r + if n%r = 0 then 0 else 1) (absorb r d xs)).take n := by
  have h : n ≤ (stream r (n/r + if n%r = 0 then 0 else 1) (absorb r d xs)).length := by
    rw [stream_len, Nat.add_mul, Nat.mul_comm (n/r)]
    have := Nat.div_add_mod n r
    have := Nat.mod_lt n hr
    split <;> simp only [zero_mul, one_mul] <;> omega
  apply List.ext_getElem (by simp [List.length_take,h])
  intro i hi hi'
  rw [List.getElem_map,Vector.getElem_toList,List.getElem_take]
  unfold stream at *
  rw [List.getElem_map]
  simp only [sponge,Vector.getElem_ofFn,ceil_eq _ r hr,List.getElem?_eq_getElem
    (show i < (blocks r (n/r + if n%r = 0 then 0 else 1) (absorb r d xs)).length by
      rw [List.length_map] at h; simp at hi; omega)]
  rfl

private def Emitted (r n : Nat) (s₀ : Models.Gaudi.State) (i : Nat) (pair : Buf × State64) : Prop :=
  ∃ s, pair.2 = encode s ∧ pair.1.val.length = n ∧
    ∀ t, stream r (i+t) s₀ = pair.1.val.take (i*r) ++ stream r t s

private theorem squeezeLoop (s₀ : Models.Gaudi.State) (rate q : Usize) (dst : Buf) (s : State64)
    (n : Nat) (le : rate.val ≤ 200) (hq : 1 ≤ q.val) (hf : q.val*rate.val ≤ n)
    (hs : Emitted rate.val n s₀ 1 (dst,s)) :
    keccak1_loop0_loop0 rate ⟨1#usize,q⟩ dst s ⦃ r => Emitted rate.val n s₀ q.val r ⦄ := by
  unfold keccak1_loop0_loop0
  apply Matrix.forInterval 1#usize q hq _ (Emitted rate.val n s₀) _ _ hs
  · intro r b _ _ hn hb
    unfold Matrix.Next at hn
    rcases b with ⟨b,st⟩
    simp [keccak1_loop0_loop0.body, hn,hb]
  · intro r r' pair hi _ hn hp
    unfold Matrix.Next at hn
    obtain ⟨b,st⟩ := pair
    obtain ⟨a,ha,bl,hb⟩ := hp
    change st = encode a at ha
    change b.val.length = n at bl
    have fit := Nat.mul_le_mul_right rate.val hi
    rw [Nat.succ_mul] at fit
    have mx := sliceBound b
    have hm := wrapMul r.start rate (by omega)
    obtain ⟨out,ho,ol,ov⟩ := storeBlock (keccakF a) b (Usize.wrapping_mul r.start rate)
      rate rate le (by omega)
    have hnext : Emitted rate.val n s₀ (r.start.val+1) (out,encode (keccakF a)) := by
      refine ⟨_,rfl,ol.trans bl,?_⟩
      intro t
      rw [hm] at ov
      rw [show r.start.val+1+t = r.start.val+(t+1) by omega, hb, stream_step, Nat.succ_mul, ov, List.append_assoc]
    simp [keccak1_loop0_loop0.body, hn, ha, keccakF_eq, lift,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze,ho,hnext]

private abbrev zeroState := KeccakState.Insts.Libcrux_secretsZeroizationZeroize.zeroize item

private theorem clear_state (s : State64) : ∃ t, zeroState s = ok t := by
  obtain ⟨a, ha⟩ := clear_eq s.st 0#u64
  change ∃ t, (do
    let x ← Models.Libcrux.Externals.clear (fun _ => ok 0#u64) s.st
    ok (⟨x⟩ : State64)) = ok t
  rw [ha]
  exact ⟨_,rfl⟩

abbrev Exit := ControlFlow (Portable.Range × State64) Buf

private def tailOutput (rate len rem : Usize) (out : Buf) (s : State64) :
    Result (Buf × State64) :=
  if rem != 0#usize then do
    let t ← KeccakState.keccakf1600 item s
    let off ← lift (Usize.wrapping_sub len rem)
    let b ← squeezeBytes rate t out off rem
    ok (b,t)
  else ok (out,s)

def finish (rate : Usize) (dst : Buf) (s : State64) : Result Exit := do
  let q ← dst.len / rate
  let rem ← dst.len % rate
  if q = 0#usize then
    let b ← squeezeBytes rate s dst 0#usize dst.len
    let _ ← zeroState s
    ok (.done b)
  else
    let b ← squeezeBytes rate s dst 0#usize rate
    let (b',s') ← keccak1_loop0_loop0 rate ⟨1#usize,q⟩ b s
    let (b'',s'') ← tailOutput rate dst.len rem b' s'
    let _ ← zeroState s''
    ok (.done b'')

private theorem storeAll (s : Models.Gaudi.State) (dst : Buf) (off rate len : Usize)
    (le : len.val ≤ 200) (hf : off.val+len.val = dst.val.length) :
    ∃ out, squeezeBytes rate (encode s) dst off len = ok out ∧
      out.val = dst.val.take off.val ++ (output len.val s).toList.map byte := by
  obtain ⟨out,ho,hl,hv⟩ := storeBlock s dst off rate len le hf.le
  rw [List.take_of_length_le (by omega)] at hv
  exact ⟨out,ho,hv⟩

private theorem lastOut (r n : Nat) (s₀ : Models.Gaudi.State) (q : Nat) (rate len rem : Usize)
    (b : Buf) (t : State64) (er : rate.val = r) (el : len.val = n)
    (eq : q*r + rem.val = n) (lt : rem.val < r) (le : r ≤ 200)
    (h : Emitted r n s₀ q (b,t)) :
    ∃ out st, tailOutput rate len rem b t = ok (out,st) ∧
      out.val = (stream r (q + if rem.val = 0 then 0 else 1) s₀).take n := by
  obtain ⟨s,hs,lb,hb⟩ := h
  change t = encode s at hs
  change b.val.length = n at lb
  by_cases hz : rem.val = 0
  · have ez : rem = 0#usize := UScalar.eq_of_val_eq hz
    refine ⟨b,t,by simp [tailOutput, ez],?_⟩
    rw [if_pos hz, hb, show q*r = n by omega]
    simp [stream, blocks, List.take_of_length_le lb.le]
  · have nz : rem ≠ 0#usize := by intro e; exact hz (congrArg UScalar.val e)
    have eo := wrapSub len rem (by omega)
    obtain ⟨out,ho,hv⟩ := storeAll (keccakF s) b (Usize.wrapping_sub len rem) rate rem
      (by omega) (by omega)
    refine ⟨out,encode (keccakF s),?_,?_⟩
    · simp [tailOutput, nz, hs, keccakF_eq, lift, ho]
    · rw [if_neg hz, hb, stream_step, hv, show (Usize.wrapping_sub len rem).val = q*r by omega]
      have hlen : (b.val.take (q*r)).length = q*r := by rw [List.length_take]; omega
      change _ = (b.val.take (q*r) ++ (_ ++ stream r 0 _)).take n
      rw [show stream r 0 (keccakF s) = [] by simp [stream,blocks], List.append_nil,
        ← eq, List.take_append, hlen, Nat.add_sub_cancel_left, output_prefix _ _ _ lt.le]
      simp [List.take_of_length_le (show (b.val.take (q*r)).length ≤ q*r+rem.val by omega)]

theorem finish_eq (rate : Usize) (d : UInt8) (xs : List UInt8) (dst : Buf)
    (hr : 0 < rate.val) (le : rate.val ≤ 200) :
    ∃ out, finish rate dst (encode (keccakF (absorb rate.val d xs))) = ok (.done out) ∧
      out.val = (sponge rate.val d xs dst.val.length).toList.map byte := by
  let s := absorb rate.val d xs
  obtain ⟨q,hq,eq⟩ := UScalar.div_spec dst.len (y := rate) (by omega)
  obtain ⟨rem,hm,em⟩ := WP.spec_imp_exists (UScalar.rem_spec dst.len (y := rate) (by omega))
  change q.val = dst.val.length / rate.val at eq
  change rem.val = dst.val.length % rate.val at em
  have lt : rem.val < rate.val := em.trans_lt (Nat.mod_lt _ hr)
  have size : q.val*rate.val + rem.val = dst.val.length := by
    rw [eq,em,Nat.mul_comm,Nat.div_add_mod]
  simp only [sponge_eq _ _ _ _ hr, ← eq, ← em]
  by_cases z : q = 0#usize
  · have zero : q.val = 0 := by rw [z]; rfl
    have short : rem.val = dst.val.length := by simpa [zero] using size
    obtain ⟨b,hb,hv⟩ := storeAll (keccakF s) dst 0#usize rate dst.len
      (by change dst.val.length ≤ _; omega) (by simp)
    obtain ⟨_,hc⟩ := clear_state (encode (keccakF s))
    refine ⟨b,?_,?_⟩
    · unfold s at hb hc
      simp [finish,hq,hm,z,hb,hc]
    · rw [hv,zero,short]
      change dst.val.take 0 ++ (output dst.val.length (keccakF s)).toList.map byte =
        (stream rate.val (0 + if dst.val.length = 0 then 0 else 1) s).take dst.val.length
      split
      · rename_i h
        simp [h,stream,blocks]
      · rw [Nat.zero_add, stream_step _ 0, show stream rate.val 0 (keccakF s) = [] by simp [stream,blocks],
          List.append_nil, output_prefix _ _ _ (by omega)]
        simp
  · have pos : 1 ≤ q.val := Nat.one_le_iff_ne_zero.mpr (fun e => z (UScalar.eq_of_val_eq e))
    have fit : rate.val ≤ dst.val.length := by
      have := Nat.mul_le_mul_right rate.val pos
      rw [one_mul] at this
      omega
    obtain ⟨b,hb,bl,bv⟩ := storeBlock (keccakF s) dst 0#usize rate rate le (by simpa)
    have h : Emitted rate.val dst.val.length s 1 (b,encode (keccakF s)) := by
      refine ⟨_,rfl,bl,?_⟩
      intro i
      simp only [Nat.one_mul, Nat.add_comm 1 i, stream_step]
      simpa using congrArg (fun l => l ++ stream rate.val i (keccakF s)) bv.symm
    obtain ⟨⟨b',t⟩,ht,hp⟩ := WP.spec_imp_exists (squeezeLoop s rate q b _ _ le pos (by omega) h)
    obtain ⟨out,st,ho,hv⟩ := lastOut rate.val dst.val.length s q.val rate dst.len rem b' t
      rfl rfl size lt le hp
    obtain ⟨_,hc⟩ := clear_state st
    refine ⟨out,?_,hv⟩
    change squeezeBytes rate (encode (keccakF s)) dst 0#usize rate = ok b at hb
    unfold s at hb ht
    simp [finish,hq,hm,z,hb,ht,ho,hc]

end MLKEM.Equivalence.Libcrux.SHA3
