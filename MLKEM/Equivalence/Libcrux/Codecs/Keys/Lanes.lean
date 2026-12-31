import MLKEM.Equivalence.Libcrux.Codecs.Keys.Block

/-! A range loop updates one lane at a time. The prefix satisfies Q and
the suffix still satisfies P. Apply this invariant to conditional subtraction,
then to the shift, mask and addition used for unsigned conversion. -/

namespace MLKEM.Equivalence.Libcrux.Portable
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Packing
open Models.Libcrux.vector.portable

abbrev Range := core.ops.range.Range Usize
abbrev Flow (α : Type) := ControlFlow (Range × α) α

def RangeBody {α : Type} (f : Usize → Range → α → Result (Flow α))
    (p : Range × α) : Result (Flow α) := do
  let (o, r) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize p.1
  match o with
  | none => .ok (.done p.2)
  | some i => f i r p.2

theorem sweep {α : Type} (n : Nat) (inv : Nat → α → Prop)
    (f : Usize → Range → α → Result (Flow α)) (a : α) (endIdx : Usize)
    (he : endIdx.val = n) (ha : inv 0 a)
    (advance : ∀ (i : Usize) (r : Range) (v : α), i.val < n → inv i.val v →
      f i r v ⦃ out => ∃ w, out = .cont (r, w) ∧ inv (i.val+1) w ⦄) :
    loop (RangeBody f) (⟨0#usize, endIdx⟩, a) ⦃ b => inv n b ⦄ := by
  apply loop.spec_decr_nat (measure := fun p : Range × α => n - p.1.start.val)
    (inv := fun p => p.1.end.val = n ∧ p.1.start.val ≤ n ∧ inv p.1.start.val p.2)
  · rintro ⟨r,v⟩ ⟨hr, hi, h⟩
    simp only [RangeBody] at *
    obtain ⟨⟨o,r'⟩, eqNext, hnext, hend⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec r)
    rw [eqNext, bind_ok, uncurry_apply_pair]
    split at hnext
    · obtain ⟨ho, hstart⟩ := hnext
      simp only [ho]
      obtain ⟨_, eq, w, rfl, hw⟩ := spec_imp_exists (advance r.start r' v (by omega) h)
      rw [eq, spec_ok]
      dsimp only
      exact ⟨⟨by rw [hend, hr], by omega, by rw [hstart]; exact hw⟩, by omega⟩
    · obtain ⟨ho, _⟩ := hnext
      simp only [ho]
      rwa [show n = r.start.val by omega, spec_ok]
  · simpa [he] using ha

def Partial (P Q : Nat → I16 → Prop) (i : Nat) (v : PV) : Prop :=
  ∀ j : Nat, j < 16 → if j < i then Q j v.elements.val[j]! else P j v.elements.val[j]!

theorem mapLanes (P Q : Nat → I16 → Prop) (v : PV) (hv : Lanes P v)
    (f : Usize → Range → PV → Result (Flow PV))
    (advance : ∀ (i : Usize) (r : Range) (x : PV), i.val < 16 → P i.val x.elements.val[i.val]! →
      f i r x ⦃ out => ∃ y : PV, out = .cont (r, y) ∧ Q i.val y.elements.val[i.val]! ∧
        ∀ j : Nat, j ≠ i.val → y.elements.val[j]! = x.elements.val[j]! ⦄) :
    loop (RangeBody f) (⟨0#usize, vector.traits.FIELD_ELEMENTS_IN_VECTOR⟩, v)
      ⦃ y => Lanes Q y ⦄ := by
  apply spec_mono (sweep 16 (Partial P Q) f v _ (by unfold vector.traits.FIELD_ELEMENTS_IN_VECTOR; scalar_tac)
    (by simpa [Partial, Lanes] using hv) ?_)
  · intro y hy j hj
    simpa [hj] using hy j hj
  · intro i r x hi hx
    obtain ⟨_, eq, y, rfl, hq, same⟩ := spec_imp_exists
      (advance i r x hi (by simpa using hx i.val hi))
    rw [eq, spec_ok]
    refine ⟨y, rfl, ?_⟩
    intro j hj
    by_cases h : j = i.val
    · subst j; simpa using hq
    · rw [same j h, if_congr (show j < i.val+1 ↔ j < i.val by omega) rfl rfl]
      exact hx j hj

theorem updated (x : PV) (i : Usize) (hi : i.val < 16)
    (a : I16) (P : I16 → Prop) (h : P a) :
    P ((x.elements.set i a).val[i.val]!) ∧
    ∀ j : Nat, j ≠ i.val → (x.elements.set i a).val[j]! = x.elements.val[j]! := by
  have hl : i.val < x.elements.val.length := by scalar_tac
  rw [Array.set_val_eq]
  constructor
  · simpa [List.getElem?_set_self hl] using h
  · intro j hj
    simp_lists

def sign (x : I16) : Int := if x.val < 0 then -1 else 0
def correction (x : I16) : Int := if x.val < 0 then 3329 else 0

theorem shift (v : PV) :
    arithmetic.shift_right 15#i32 v ⦃ y =>
      Lanes (fun j x => x.val = sign v.elements.val[j]!) y ⦄ := by
  apply mapLanes (fun j x => x = v.elements.val[j]!) _ v (fun _ _ => rfl) (fun i r x => do
    let a ← Array.index_usize x.elements i
    let b ← a >>> 15#i32
    let t ← Array.update x.elements i b
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  step as ⟨a, ha⟩
  step as ⟨b, hb, _⟩
  step as ⟨t, ht⟩
  subst t
  refine ⟨_, rfl, updated x i hi b (fun z => z.val = sign v.elements.val[i.val]!) ?_⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← ha] at hp
  rw [← hp, hb, Int.shiftRight_eq_div_pow]
  unfold sign
  split <;> scalar_tac

theorem mask (v w : PV) (hw : Lanes (fun j x => x.val = sign v.elements.val[j]!) w) :
    arithmetic.bitwise_and_with_constant w vector.traits.FIELD_MODULUS ⦃ y =>
      Lanes (fun j x => x.val = correction v.elements.val[j]!) y ⦄ := by
  apply mapLanes _ _ w hw (fun i r x => do
    let a ← Array.index_usize x.elements i
    let b ← lift (a &&& vector.traits.FIELD_MODULUS)
    let t ← Array.update x.elements i b
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  step as ⟨a, ha⟩
  step as ⟨b, _, hb⟩
  step as ⟨t, ht⟩
  subst t
  refine ⟨_, rfl, updated x i hi b (fun z => z.val = correction v.elements.val[i.val]!) ?_⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← ha] at hp
  unfold sign at hp
  unfold correction
  split
  · have hn : a = ⟨-1⟩ := by
      rw [IScalar.eq_equiv]
      change a.val = (-1 : Int)
      split at hp <;> omega
    rw [IScalar.val, hb, hn]
    unfold vector.traits.FIELD_MODULUS
    decide
  · have hz : a = 0#i16 := by split at hp <;> scalar_tac
    rw [IScalar.val, hb, hz]
    unfold vector.traits.FIELD_MODULUS
    decide

variable [Params]

def Signed (b : PKVec) (i : Nat) (x : I16) :=
  x.val + correction x = ↑(digit b i)

omit [Params] in
theorem correctLanes (target : Nat → Int) (v w : PV)
    (hw : Lanes (fun j x => x.val = correction v.elements.val[j]!) w)
    (hv : Lanes (fun j a => a.val + correction a = target j) v) :
    arithmetic.add v w ⦃ y => Lanes (fun j a => a.val = target j) y ⦄ := by
  apply mapLanes (fun j x => x = v.elements.val[j]!) _ v (fun _ _ => rfl) (fun i r x => do
    let a ← Array.index_usize w.elements i
    let b ← Array.index_usize x.elements i
    let d ← b + a
    let t ← Array.update x.elements i d
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hz := hw i.val hi
  rw [getElem!_pos w.elements.val i.val (by scalar_tac), ← ha] at hz
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← hb] at hp
  have good := hv i.val hi
  rw [← hp] at hz good
  unfold correction at hz
  have lower : 0 ≤ a.val := by split at hz <;> omega
  have safe : b.val + a.val ≤ 32767 := by split at hz <;> scalar_tac
  step as ⟨d, hd⟩
  step as ⟨t, ht⟩
  subst t
  refine ⟨_, rfl, updated x i hi d (fun a => a.val = target i.val) ?_⟩
  rw [hd, hz]
  exact good

theorem correct (key : PKVec) (o : Nat) (v w : PV)
    (hw : Lanes (fun j x => x.val = correction v.elements.val[j]!) w)
    (hv : Lanes (fun j => Signed key (16*o+j)) v) :
    arithmetic.add v w ⦃ y => Lanes (fun j => Good key (16*o+j)) y ⦄ :=
  correctLanes (fun j => (Packing.digit key (16*o+j) : Int)) v w hw hv

theorem reduce (b : PKVec) (o : Nat) (v : PV) (hv : Lanes (fun j => Raw b (16*o+j)) v) :
    ops.cond_subtract_3329 v ⦃ y => Lanes (fun j => Good b (16*o+j)) y ⦄ := by
  apply mapLanes _ _ v hv (fun i r x => do
    let a ← Array.index_usize x.elements i
    let a₀ ← libcrux_secrets.traits.Declassify.Blanket.declassify I16.Insts.Libcrux_secretsTraitsScalar a
    if a₀ ≥ 3329#i16 then
      let d ← a - 3329#i16
      let t ← Array.update x.elements i d
      .ok (.cont (r, ⟨t⟩))
    else .ok (.cont (r, x)))
  intro i r x hi hp
  step as ⟨a, ha⟩
  have ha' : x.elements.val[i.val]! = a := by
    rw [getElem!_pos x.elements.val i.val (by scalar_tac), ha]
  rw [ha'] at hp
  obtain ⟨hl,hu,hd⟩ := hp
  unfold q at hd
  simp only [libcrux_secrets.traits.Declassify.Blanket.declassify, bind_ok]
  split
  · step as ⟨d,hd'⟩
    step as ⟨t,ht⟩
    subst t
    refine ⟨_, rfl, updated x i hi d (Good b (16*o+i.val)) ?_⟩
    unfold Good
    scalar_tac
  · rw [spec_ok]
    refine ⟨x, rfl, ?_, fun _ _ => rfl⟩
    rw [ha']
    unfold Good
    scalar_tac

theorem signedToUnsigned (b : PKVec) (o : Nat) (v : PV)
    (hv : Lanes (fun j => Signed b (16*o+j)) v) :
    ops.to_unsigned_representative v ⦃ y => Lanes (fun j => Good b (16*o+j)) y ⦄ := by
  change arithmetic.to_unsigned_representative v ⦃ y => Lanes (fun j => Good b (16*o+j)) y ⦄
  unfold arithmetic.to_unsigned_representative
  step with shift v as ⟨w, hw⟩
  step with mask v w hw as ⟨u, hu⟩
  exact correct b o _ _ hu hv

theorem Good.signed {b : PKVec} {i : Nat} {x : I16} (h : Good b i x) : Signed b i x := by
  simp [Signed, correction, show x.val = _ from h]

theorem unsigned (b : PKVec) (o : Nat) (v : PV) (hv : Lanes (fun j => Good b (16*o+j)) v) :
    ops.to_unsigned_representative v ⦃ y => Lanes (fun j => Good b (16*o+j)) y ⦄ :=
  signedToUnsigned b o v (fun j h => (hv j h).signed)

end MLKEM.Equivalence.Libcrux.Portable
