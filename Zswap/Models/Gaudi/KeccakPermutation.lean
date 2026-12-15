import Zswap.Models.Gaudi.Keccak

/-! Injectivity of Keccak-f[1600], corresponding to Keccakf1600_Perm.ec.
The theta argument squares the recurrence on column parity differences
six times, eliminating the rotation by periodicity of the 64-bit lanes. -/

namespace Zswap.Models.Gaudi.FIPS202

private theorem coords (x y : Fin 5) : col (idx x y) = x ∧ row (idx x y) = y := by
  revert x y
  decide +kernel

@[simp] theorem lane_assemble (f : Fin 5 → Fin 5 → Word) (x y : Fin 5) :
    lane (assemble f) x y = f x y := by
  simp [lane, assemble, (coords x y).1, (coords x y).2]

private theorem state_ext {a b : State} (h : ∀ x y, lane a x y = lane b x y) : a = b := by
  have inv : ∀ i : Fin 25, idx (col i) (row i) = i := by decide +kernel
  apply Vector.ext
  intro i hi
  have e := h (col ⟨i,hi⟩) (row ⟨i,hi⟩)
  simp only [lane, inv] at e
  exact congrArg UInt64.ofBitVec e

private theorem rot_bit (a : Word) (n : Nat) (z : Fin 64) :
    (a.rotateLeft n).getLsbD z.val = a.getLsbD (z - (Fin.ofNat 64 n)).val := by
  rw [BitVec.getLsbD_rotateLeft, Fin.val_sub, Fin.val_ofNat]
  simp only [z.isLt, decide_true, Bool.true_and]
  by_cases h : z.val < n % 64
  · simp only [h, decide_true, Bool.cond_true]
    congr 1
    omega
  · simp only [h, decide_false, Bool.cond_false]
    congr 1
    omega

private def Rule (p : Fin 5 → Fin 64 → Bool) (d : Fin 5) (k : Fin 64) :=
  ∀ x z, p x z = (p (x-d) z ^^ p (x+d) (z-k))

private theorem Rule.double {p d k} (h : Rule p d k) : Rule p (d+d) (k+k) := by
  intro x z
  have cancel : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
  have e := h x z
  rw [h (x-d) z, h (x+d) (z-k), sub_add_cancel, add_sub_cancel_right,
    sub_sub, sub_sub, add_assoc, cancel] at e
  exact e

private theorem rule_zero {p} (h : Rule p 1 1) (x : Fin 5) (z : Fin 64) :
    p x z = false := by
  have h64 : Rule p 4 0 := h.double.double.double.double.double.double
  have e (i : Fin 5) := h64 i z
  simp only [sub_zero] at e
  have kill : ∀ a b c d f : Bool, a = (b ^^ f) → b = (c ^^ a) → c = (d ^^ b) →
      d = (f ^^ c) → f = (a ^^ d) →
      a = false ∧ b = false ∧ c = false ∧ d = false ∧ f = false := by decide +kernel
  obtain ⟨ha,hb,hc,hd,hf⟩ := kill (p 0 z) (p 1 z) (p 2 z) (p 3 z) (p 4 z)
    (e 0) (e 1) (e 2) (e 3) (e 4)
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases cases5 x with rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem xor_swap (a b c d : Word) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by ac_rfl

theorem theta_injective : Function.Injective theta := by
  intro a b h
  have hd (x y : Fin 5) : lane a x y ^^^ lane b x y = delta a x ^^^ delta b x := by
    have e := congrArg (fun s => lane s x y) h
    simp only [theta, lane_assemble] at e
    apply (BitVec.xor_left_inj (delta a x ^^^ delta b x)).mp
    rw [xor_swap, e, BitVec.xor_self, BitVec.xor_self]
  have hp (x : Fin 5) : parity a x ^^^ parity b x = delta a x ^^^ delta b x := by
    unfold parity
    rw [xor_swap, xor_swap _ (lane a x 3), xor_swap _ (lane a x 2), xor_swap _ (lane a x 1)]
    simp only [hd, BitVec.xor_self, BitVec.zero_xor]
  let p := fun x (z : Fin 64) => (parity a x ^^^ parity b x).getLsbD z.val
  have r : Rule p 1 1 := by
    intro x z
    unfold p
    rw [hp x, delta, delta, xor_swap]
    simp only [BitVec.getLsbD_xor, rot_bit]
    rfl
  apply state_ext
  intro x y
  have hz : lane a x y ^^^ lane b x y = 0#64 := by
    rw [hd, ← hp]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_zero]
    exact rule_zero r x ⟨i,hi⟩
  exact (BitVec.xor_left_inj (lane b x y)).mp (by rw [hz, BitVec.xor_self])

theorem rho_injective : Function.Injective rho := by
  intro a b h
  apply state_ext
  intro x y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let z : Fin 64 := ⟨i,hi⟩
  let n := offsets[(idx x y).val]
  have e := congrArg (fun s => (lane s x y).getLsbD (z + (Fin.ofNat 64 n)).val) h
  simp only [rho, lane_assemble, rot_bit, n, add_sub_cancel_right] at e
  exact e

theorem pi_injective : Function.Injective pi := by
  intro a b h
  apply state_ext
  intro x y
  have inv : ∀ i j : Fin 5, j + 3 * (2 * i + 3 * j) = i := by decide +kernel
  have e := congrArg (fun s => lane s y (2 * x + 3 * y)) h
  simpa only [pi, lane_assemble, inv] using e

private def unchi (s : State) (x y : Fin 5) : Word :=
  lane s x y ^^^ (~~~(lane s (x+1) y) &&&
    (lane s (x+2) y ^^^ (~~~(lane s (x+3) y) &&& lane s (x+4) y)))

private theorem unchi_chi (s : State) (x y : Fin 5) : unchi (chi s) x y = lane s x y := by
  let f := fun a b c : Bool => a ^^ (!b && c)
  have inv : ∀ a b c d e : Bool,
      f (f a b c) (f b c d) (f (f c d e) (f d e a) (f e a b)) = a := by
    unfold f
    decide +kernel
  have wrap : ∀ i : Fin 5, i + 5 = i := by decide
  have wrap' : ∀ i : Fin 5, i + 6 = i + 1 := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [unchi, chi, lane_assemble, add_assoc,
    show (1:Fin 5)+1 = 2 from rfl, show (1:Fin 5)+2 = 3 from rfl,
    show (2:Fin 5)+1 = 3 from rfl, show (2:Fin 5)+2 = 4 from rfl,
    show (3:Fin 5)+1 = 4 from rfl, show (3:Fin 5)+2 = 5 from rfl,
    show (4:Fin 5)+1 = 5 from rfl, show (4:Fin 5)+2 = 6 from rfl, wrap, wrap',
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  exact inv _ _ _ _ _

theorem chi_injective : Function.Injective chi := by
  intro a b h
  apply state_ext
  intro x y
  rw [← unchi_chi a, h, unchi_chi]

theorem iota_injective (rc : Word) : Function.Injective (fun s => iota s rc) := by
  intro a b h
  apply state_ext
  intro x y
  have e := congrArg (fun s => lane s x y) h
  simpa only [iota, lane_assemble, BitVec.xor_left_inj] using e

theorem keccakF_injective : Function.Injective keccakF := by
  suffices ∀ cs : List Word, Function.Injective (fun s => cs.foldl round s) from this _
  intro cs
  induction cs with
  | nil => exact Function.injective_id
  | cons c cs ih =>
    have hr : Function.Injective (fun s => round s c) :=
      (iota_injective c).comp (chi_injective.comp
        (pi_injective.comp (rho_injective.comp theta_injective)))
    exact ih.comp hr

end Zswap.Models.Gaudi.FIPS202
