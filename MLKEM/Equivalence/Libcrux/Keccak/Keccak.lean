import MLKEM.Equivalence.Libcrux.Matrix.MatrixRange
import MLKEM.Models.Libcrux.Sha3
import MLKEM.Models.Gaudi.KeccakPermutation

/-! The portable permutation from the optimized Rust extraction.
The Rust theta step returns the five column corrections. Rho applies
them before rotating each lane. Chi reads neighbours from a saved copy
and writes the output one lane at a time. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202

abbrev State64 := KeccakState U64 1#usize
abbrev item := U64.Insts.Libcrux_sha3TraitsKeccakItem1
abbrev word (v : Word) : U64 := ⟨v⟩

def encode (s : Models.Gaudi.State) : State64 :=
  ⟨.from (List.ofFn (fun i : Fin 25 => word s[i.val].toBitVec)) (by simp)⟩

def deltas (s : Models.Gaudi.State) : Aeneas.Std.Array U64 5#usize :=
  .from (List.ofFn (fun i : Fin 5 => word (delta s i))) (by simp)

private def small (x : Nat) : Usize :=
  if h : x < 128 then UScalar.ofNatCore x (by scalar_tac) else 0#usize

private theorem small_val {x : Nat} (h : x < 128) : (small x).val = x := by
  simp [small, h]

private theorem wmul (i j : Usize) (h : i.val * j.val < 128) :
    Usize.wrapping_mul i j = small (i.val * j.val) := by
  apply UScalar.eq_of_val_eq
  rw [small_val h]
  change (i.bv * j.bv).toNat = _
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
  · rfl
  · change i.val * j.val < 2 ^ System.Platform.numBits
    cases System.Platform.numBits_eq with
    | inl e | inr e => rw [e]; omega

private theorem wadd (i j : Usize) (h : i.val + j.val < 128) :
    Usize.wrapping_add i j = small (i.val + j.val) := by
  apply UScalar.eq_of_val_eq
  rw [small_val h]
  change (i.bv + j.bv).toNat = _
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
  · rfl
  · change i.val + j.val < 2 ^ System.Platform.numBits
    cases System.Platform.numBits_eq with
    | inl e | inr e => rw [e]; omega

private theorem indexE (s : State64) (i j : Usize) :
    KeccakState.Insts.CoreOpsIndexIndexPairUsizeUsizeT.index item s (i,j) =
      Aeneas.Std.Array.index_usize s.st (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) j) := by
  simp only [KeccakState.Insts.CoreOpsIndexIndexPairUsizeUsizeT.index,
    traits.get_ij, uncurry_apply_pair, lift, bind_ok]

set_option maxRecDepth 8192

theorem state_ext (a b : State64) (h : ∀ i : Fin 25, Matrix.atIdx a.st i = Matrix.atIdx b.st i) : a = b := by
  cases a
  cases b
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro i hi _
    exact h ⟨i, by simpa using hi⟩

private theorem coord (i j : Usize) (hi : i.val < 5) (hj : j.val < 5) :
    (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) j).val = j.val + 5 * i.val := by
  rw [wmul _ _ (by scalar_tac)]
  have he : (small ((5#usize).val * i.val)).val = 5 * i.val := small_val (by scalar_tac)
  rw [wadd _ _ (by omega), small_val (by omega), he, Nat.add_comm]

private theorem indexAt (a : State64) (i j : Usize) (hi : i.val < 5) (hj : j.val < 5) :
    KeccakState.Insts.CoreOpsIndexIndexPairUsizeUsizeT.index item a (i,j) =
      ok (Matrix.atIdx a.st (idx ⟨j.val, hj⟩ ⟨i.val, hi⟩)) := by
  rw [indexE, Matrix.readAt _ _ (by rw [coord i j hi hj]; change _ < 25; omega)]
  simp only [coord i j hi hj, idx]

/-- A functional view for the unrolled in-place writes in pi and rho. -/
private abbrev Lanes := Fin 25 → U64

private def repr (a : Lanes) : State64 := ⟨.from (List.ofFn a) (by simp)⟩

private def cells (s : Models.Gaudi.State) : Lanes := fun i => word s[i.val].toBitVec

private theorem toRepr (s : Models.Gaudi.State) : encode s = repr (cells s) := rfl

private theorem atRepr (a : Lanes) (i : Fin 25) : Matrix.atIdx (repr a).st i = a i := by
  simp only [Matrix.atIdx, repr, Array.from_val, List.getElem_ofFn]

private def put (a : Lanes) (k : Nat) (v : U64) : Lanes :=
  fun i => if i.val = k then v else a i

private theorem setRepr (a : Lanes) (i j : Usize) (v : U64)
    (hi : i.val < 5) (hj : j.val < 5) :
    KeccakState.set item (repr a) i j v = ok (repr (put a (j.val + 5 * i.val) v)) := by
  have hc := coord i j hi hj
  simp only [KeccakState.set, traits.set_ij, lift, bind_ok,
    Matrix.updateAt (repr a).st (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) j)
      (show (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) j).val < 25 by omega)]
  apply congrArg ok
  apply state_ext
  intro k
  rw [Matrix.atSet, hc, atRepr, atRepr]
  rfl

private theorem put_skip (a : Lanes) (k : Nat) (v : U64) (i : Fin 25) (h : i.val ≠ k) :
    put a k v i = a i := by simp [put, h]

private theorem xorE (a b : U64) : U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor a b = ok (word (a.bv ^^^ b.bv)) := rfl
private theorem rotE (a b : U64) (n m : I32) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor_and_rotate n m a b = ok (word ((a.bv ^^^ b.bv).rotateLeft (IScalar.hcast UScalarTy.U32 n).val)) := by
  simp only [U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor_and_rotate, simd.portable._vxarq_u64,
    simd.portable.rotate_left, lift, bind_ok]
  rfl

private theorem atDelta (s : Models.Gaudi.State) (i : Fin 5) :
    Matrix.atIdx (deltas s) i = word (delta s i) := by
  simp only [Matrix.atIdx, deltas, Array.from_val, List.getElem_ofFn]

private theorem xor5E (a b c d e : U64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor5 a b c d e = ok (a ^^^ b ^^^ c ^^^ d ^^^ e) := by
  change simd.portable._veor5q_u64 a b c d e = _
  simp only [simd.portable._veor5q_u64, lift, bind_ok]

private theorem rot1E (a b : U64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.rotate_left1_and_xor a b = ok (word (a.bv ^^^ b.bv.rotateLeft 1)) := by
  change simd.portable._vrax1q_u64 a b = _
  simp only [simd.portable._vrax1q_u64, simd.portable.rotate_left, lift, bind_ok]
  rfl

private theorem mod5 (i : Usize) :
    i % 5#usize = ok (small (i.val % 5)) := by
  obtain ⟨j, h, hj⟩ := spec_imp_exists (UScalar.rem_spec i (y := 5#usize) (by decide))
  rw [h]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [small_val (by omega), hj]
  rfl

set_option maxHeartbeats 800000 in
theorem theta_eq (s : Models.Gaudi.State) :
    KeccakState.theta item (encode s) = ok (deltas s, encode s) := by
  simp (config := { maxSteps := 100000 }) (disch := decide +kernel) only
    [KeccakState.theta, indexE, lift, bind_ok, wmul, wadd, Matrix.readAt, xor5E, mod5, rot1E]
  simp only [Matrix.atIdx, Array.make_val, encode, Array.from_val, List.getElem_ofFn]
  rfl

private theorem cells_assemble (f : Fin 5 → Fin 5 → Word) :
    cells (assemble f) = fun k => word (f (col k) (row k)) := by
  funext k
  simp [cells, assemble]

theorem pi_eq (s : Models.Gaudi.State) :
    KeccakState.pi item (encode s) = ok (encode (pi s)) := by
  simp (disch := decide +kernel) only [KeccakState.pi, KeccakState.pi_0, KeccakState.pi_1,
    KeccakState.pi_2, KeccakState.pi_3, KeccakState.pi_4, toRepr, indexAt, atRepr,
    setRepr, bind_ok]
  apply congrArg ok
  apply congrArg repr
  funext k
  rw [pi, cells_assemble]
  fin_cases k <;> rfl

theorem rho_eq (s : Models.Gaudi.State) :
    KeccakState.rho item (encode s) (deltas s) = ok (encode (rho (theta s))) := by
  simp (disch := decide +kernel) only [KeccakState.rho, KeccakState.rho_0, KeccakState.rho_1,
    KeccakState.rho_2, KeccakState.rho_3, KeccakState.rho_4, toRepr, indexAt, atRepr,
    setRepr, bind_ok, Matrix.readAt, atDelta, xorE, rotE, put_skip]
  apply congrArg ok
  apply congrArg repr
  funext k
  rw [rho, cells_assemble]
  simp only [theta, lane_assemble]
  fin_cases k
  · change word (lane s 0 0 ^^^ delta s 0) = word ((lane s 0 0 ^^^ delta s 0).rotateLeft 0)
    congr 1
    simp [BitVec.rotateLeft_def]
    have hz (x : Word) : x >>> 64 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.isLt]
      rfl
    rw [hz]
    exact BitVec.or_zero.symm
  all_goals rfl

/-- The first n words have been overwritten by chi. -/
private def progressAt (s : Models.Gaudi.State) (n : Nat) (a : State64) : Prop :=
  ∀ k : Fin 25, Matrix.atIdx a.st k =
    if k.val < n then Matrix.atIdx (encode (chi s)).st k else Matrix.atIdx (encode s).st k

private theorem atEncode (s : Models.Gaudi.State) (x y : Fin 5) :
    Matrix.atIdx (encode s).st (idx x y) = word (lane s x y) := by
  simp only [Matrix.atIdx, encode, Array.from_val, List.getElem_ofFn, lane]

private theorem neighbour (j d : Usize) (hj : j.val < 5) (hd : d.val < 5) :
    ∃ r : Usize, (Usize.wrapping_add j d) % 5#usize = ok r ∧ r.val = (j.val + d.val) % 5 := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists
    (UScalar.rem_spec (Usize.wrapping_add j d) (y := 5#usize) (by decide))
  exact ⟨r, hr, by rw [hp, wadd _ _ (by omega), small_val (by omega)]; rfl⟩

private theorem chiStep (s : Models.Gaudi.State) (i j : Usize) (hi : i.val < 5) (hj : j.val < 5)
    (a : State64) (ha : progressAt s (j.val + 5 * i.val) a) :
    ∃ a', KeccakState.set item a i j
      (word (lane (chi s) ⟨j.val, hj⟩ ⟨i.val, hi⟩)) = ok a' ∧
        progressAt s (j.val + 5*i.val + 1) a' := by
  have hc := coord i j hi hj
  simp only [KeccakState.set, traits.set_ij, lift, bind_ok,
    Matrix.updateAt a.st (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) j) (show (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) j).val < 25 by omega)]
  refine ⟨_, rfl, ?_⟩
  intro k
  rw [Matrix.atSet, hc]
  split
  · rename_i e
    have eq : k = idx ⟨j.val,hj⟩ ⟨i.val,hi⟩ := Fin.ext e
    rw [if_pos (by omega), eq, atEncode]
  · rw [ha]
    simp only [show (k.val < j.val + 5*i.val + 1) = (k.val < j.val + 5*i.val) from propext (by omega)]

private theorem andE (a b c : U64) : U64.Insts.Libcrux_sha3TraitsKeccakItem1.and_not_xor a b c =
    ok (word (a.bv ^^^ (~~~ c.bv &&& b.bv))) := by
  rw [BitVec.and_comm]
  simp only [U64.Insts.Libcrux_sha3TraitsKeccakItem1.and_not_xor, simd.portable._vbcaxq_u64, lift, bind_ok]
  rfl

private theorem chiRow (s : Models.Gaudi.State) (i : Usize) (hi : i.val < 5)
    (a : State64) (ha : progressAt s (5*i.val) a) :
    ∃ b, KeccakState.chi_loop0_loop0 item ⟨0#usize,5#usize⟩ a (encode s) i = ok b ∧
        progressAt s (5*(i.val+1)) b := by
  apply spec_imp_exists
  unfold KeccakState.chi_loop0_loop0
  apply Matrix.forRange 5#usize _ (fun j => progressAt s (j + 5*i.val)) _ _ (by simpa)
  · intro r b _ _ hn hb
    unfold Matrix.Next at hn
    simp only [KeccakState.chi_loop0_loop0.body, hn, bind_ok]
    have eq : (5#usize).val + 5*i.val = 5*(i.val+1) := by scalar_tac
    rw [eq] at hb
    simp [hb]
  · intro r r' b hj _ hn hb
    change r.start.val < 5 at hj
    unfold Matrix.Next at hn
    obtain ⟨u, hu, eu⟩ := neighbour r.start 2#usize hj (by decide)
    obtain ⟨v, hv, ev⟩ := neighbour r.start 1#usize hj (by decide)
    have h1 : u.val < 5 := by omega
    have h2 : v.val < 5 := by omega
    have cur := hb (idx ⟨r.start.val,hj⟩ ⟨i.val,hi⟩)
    rw [if_neg (by simp [idx]), atEncode] at cur
    obtain ⟨c, hc, hp⟩ := chiStep s i r.start hi hj b hb
    let x : Fin 5 := ⟨r.start.val,hj⟩
    have ux : (⟨u.val,h1⟩ : Fin 5) = x + 2 := Fin.ext eu
    have vx : (⟨v.val,h2⟩ : Fin 5) = x + 1 := Fin.ext ev
    rw [chi, lane_assemble] at hc
    simp [KeccakState.chi_loop0_loop0.body, hn, lift, hu, hv,
      indexAt b i r.start hi hj, indexAt (encode s) i u hi h1, indexAt (encode s) i v hi h2,
      cur, atEncode, andE, ux, vx, x, word]
    simp only [word] at hc
    rw [hc]
    have eq : r.start.val + 1 + 5*i.val = r.start.val + 5*i.val + 1 := by omega
    rw [eq]
    simp [hp]

theorem chi_eq (s : Models.Gaudi.State) : KeccakState.chi item (encode s) = ok (encode (chi s)) := by
  suffices hh : KeccakState.chi item (encode s) ⦃ r => r = encode (chi s) ⦄ by
    obtain ⟨_, h, rfl⟩ := spec_imp_exists hh
    exact h
  unfold KeccakState.chi KeccakState.chi_loop0
  apply Matrix.forRange 5#usize _ (fun i => progressAt s (5*i)) _ _ (by simp [progressAt])
  · intro r b _ _ hn hb
    unfold Matrix.Next at hn
    have eq : b = encode (chi s) := by
      apply state_ext
      intro k
      exact (hb k).trans (if_pos k.isLt)
    simp [KeccakState.chi_loop0.body, hn, eq]
  · intro r r' b hi _ hn hb
    unfold Matrix.Next at hn
    obtain ⟨c, hc, hp⟩ := chiRow s r.start hi b hb
    simp [KeccakState.chi_loop0.body, hn, hc, hp]

private theorem rc_eq (i : Usize) (hi : i.val < roundConstants.length) :
    constants.ROUNDCONSTANTS.index_usize i = ok (word roundConstants[i.val]) := by
  rw [Matrix.readAt _ _ (by exact hi)]
  have he : constants.ROUNDCONSTANTS.val = roundConstants.map word := by
    unfold constants.ROUNDCONSTANTS
    rfl
  simp only [Matrix.atIdx, he, List.getElem_map]

private theorem xorConst (a b : U64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor_constant a b = ok (word (a.bv ^^^ b.bv)) := rfl

theorem iota_eq (s : Models.Gaudi.State) (i : Usize) (hi : i.val < roundConstants.length) :
    KeccakState.iota item (encode s) i = ok (encode (iota s roundConstants[i.val])) := by
  simp (disch := decide +kernel) only [KeccakState.iota, toRepr, indexAt, atRepr,
    rc_eq i hi, bind_ok, xorConst, setRepr]
  apply congrArg ok
  apply congrArg repr
  rw [iota, cells_assemble]
  funext k
  by_cases hk : k.val = 0
  · have eq : k = 0 := Fin.ext hk
    subst k
    rfl
  · have hxy : ¬ (col k = 0 ∧ row k = 0) := by
      simp only [col, row, Fin.ext_iff]
      change ¬ (k.val % 5 = 0 ∧ k.val / 5 = 0)
      omega
    rw [show (0#usize).val + 5*(0#usize).val = 0 by rfl, put_skip _ _ _ _ hk, if_neg hxy]
    have eq : idx (col k) (row k) = k := Fin.ext (Nat.mod_add_div k.val 5)
    simp only [lane, eq, cells]
    exact congrArg word BitVec.xor_zero.symm

private theorem oneRound (s : Models.Gaudi.State) (r r' : Portable.Range) (le : r.start.val < roundConstants.length)
    (hn : Matrix.Next r = ok (some r.start,r')) :
    KeccakState.keccakf1600_loop.body item r (encode s) =
      ok (.cont (r', encode (round s roundConstants[r.start.val]))) := by
  unfold Matrix.Next at hn
  simp [KeccakState.keccakf1600_loop.body, hn, theta_eq, rho_eq, pi_eq, chi_eq,
    iota_eq _ _ le, round]

/-- The portable Rust loop executes the 24 FIPS 202 rounds in order. -/
theorem keccakF_eq (s : Models.Gaudi.State) :
    KeccakState.keccakf1600 item (encode s) = ok (encode (keccakF s)) := by
  suffices hh : KeccakState.keccakf1600 item (encode s) ⦃ r => r = encode (keccakF s) ⦄ by
    obtain ⟨_, h, rfl⟩ := spec_imp_exists hh
    exact h
  unfold KeccakState.keccakf1600 KeccakState.keccakf1600_loop
  apply Matrix.forRange 24#usize _
    (fun n a => a = encode ((roundConstants.take n).foldl round s)) _ _ (by rfl)
  · intro r b _ _ hn hb
    unfold Matrix.Next at hn
    have e : roundConstants.take (24#usize).val = roundConstants :=
      List.take_of_length_le (by decide)
    rw [e] at hb
    simp [KeccakState.keccakf1600_loop.body, hn, hb, keccakF]
  · intro r r' b hi _ hn hb
    unfold Matrix.Next at hn
    have le : r.start.val < roundConstants.length := hi
    simp only [hb, oneRound _ _ _ le hn]
    rw [List.take_succ_eq_append_getElem le, List.foldl_append]
    simp

end MLKEM.Equivalence.Libcrux.SHA3
