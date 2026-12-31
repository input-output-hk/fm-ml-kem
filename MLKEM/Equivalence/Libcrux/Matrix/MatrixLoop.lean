import MLKEM.Equivalence.Libcrux.Matrix.MatrixShake

/-! Synchronous sampling preserves the pure answer even for streams
that have already finished. A finite maximum bounds successful streams.
Fixed point induction handles divergence of any one stream. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open Models.Libcrux.hash_functions.portable
open KeyGeneration (hasher)

variable {k : Usize} [Keccak]

abbrev Feed (k : Usize) := States k × Stream k
abbrev Machine (k : Usize) := Counts k × Buffers k × PortableHash k × Bool

def stepFeed (p : Feed k) : Feed k :=
  (fun i => advance (p.1 i), fun i => p.2 i ++ Models.Functional.accepted (block (p.1 i)))

def matchesFeed (rel : KS → State → Prop) (p : Feed k) (m : Machine k) :=
  Complete p.2 (m.2.2.2, m.1, m.2.1) ∧ ∀ i, rel (atIdx m.2.2.1.shake128_state i) (p.1 i)

noncomputable def body (m : Machine k) :=
  sampling.sample_from_xof_loop.body ops (hasher k) m.1 m.2.1 m.2.2.1 m.2.2.2

theorem advanceStep {rel : KS → State → Prop} (hk : Valid k) (link : Linked rel)
    (p : Feed k) (m : Machine k) (h : matchesFeed rel p m) (more : ¬Full p.2) :
    ∃ m', body m = .ok (.cont m') ∧ matchesFeed rel (stepFeed p) m' := by
  obtain ⟨c, v, st, d⟩ := m
  obtain ⟨⟨hc, hd, _⟩, hs⟩ := h
  have stop : ¬d = true := mt hd.mp more
  obtain ⟨⟨rand, st'⟩, eq, ready⟩ := spec_imp_exists
    (single hk rel (stepFeed p).1 (fun i => (block (p.1 i)).toList) st
      (fun i => link _ _ (hs i)))
  obtain ⟨⟨d', c', v'⟩, ret, hout⟩ := spec_imp_exists
    (batch rand 7 (by scalar_tac) p.2 (stepFeed p).2 c v hc
      (fun i => ⟨_, (ready i).2, by rw [show 8*7 = 56 by decide, scanBlock]; rfl⟩))
  refine ⟨(c', v', st', d'), ?_, hout, fun i => (ready i).1⟩
  unfold body sampling.sample_from_xof_loop.body
  rw [if_neg stop, eq, bind_ok]
  change (sampling.sample_from_uniform_distribution_next ops rand c v >>= fun r =>
    Result.ok (ControlFlow.cont (β := Buffers k) (r.2.1, r.2.2, st', r.1))) = _
  rw [ret, bind_tc_ok]

omit [Keccak] in
theorem doneStep {rel : KS → State → Prop}
    (p : Feed k) (m : Machine k) (h : matchesFeed rel p m) (done : Full p.2) :
    body m = .ok (.done m.2.1) := by
  have hd : m.2.2.2 = true := h.1.2.1.mpr done
  simp only [body, sampling.sample_from_xof_loop.body, if_pos hd]

def answer (p : Feed k) (i : Fin k.val) := Models.Functional.fillPoly (p.1 i) (p.2 i)

theorem unchanged (p : Feed k) : answer (stepFeed p) = answer p := by
  funext i
  simp only [answer, stepFeed]
  by_cases h : 256 ≤ (p.2 i).length
  · rw [FIPS203.fillPoly.eq_1, dif_pos (by rw [List.length_append]; omega),
      FIPS203.fillPoly.eq_1, dif_pos h]
    simp [List.take_append_of_le_length h]
  · rw [FIPS203.fillPoly.eq_1 (p.1 i), dif_neg h]
    rfl

def eventual (s : State) (xs : List Coeff) (r : Option Poly) : Prop :=
  r ≠ none → ∃ n : Nat, ∀ m ≥ n, ∀ (k : Usize) (p : Feed k) (i : Fin k.val),
    p.1 i = s → p.2 i = xs → 256 ≤ ((stepFeed^[m] p).2 i).length

theorem finite : ∀ s xs, eventual s xs (Models.Functional.fillPoly s xs) := by
  apply FIPS203.fillPoly.fixpoint_induct (fun f => ∀ s xs, eventual s xs (f s xs))
  · refine Lean.Order.admissible_pi_apply (β := fun _ : State => List Coeff → Option Poly)
      (fun s f => ∀ xs, eventual s xs (f xs)) ?_
    intro s
    refine Lean.Order.admissible_pi_apply (β := fun _ : List Coeff => Option Poly) (eventual s) ?_
    intro xs
    exact Lean.Order.admissible_flatOrder (b := (none : Option Poly)) (eventual s xs)
      (fun h => False.elim (h rfl))
  · intro f ih s xs hr
    dsimp only at hr
    split at hr
    · refine ⟨0, fun m _ k p i _ hx => ?_⟩
      subst xs
      induction m with
      | zero => assumption
      | succ m hm =>
        rw [Function.iterate_succ_apply']
        simp only [stepFeed, List.length_append]
        omega
    · obtain ⟨n, hn⟩ := ih (advance s) (xs ++ Models.Functional.accepted (block s)) hr
      refine ⟨n+1, ?_⟩
      rintro (_|m) h k p i hs hx
      · omega
      rw [Function.iterate_succ_apply]
      exact hn m (by omega) k (stepFeed p) i (by simp [stepFeed, hs]) (by simp [stepFeed, hs, hx])

theorem commonBound (p : Feed k) (h : ∀ i, answer p i ≠ none) :
    ∃ n, Full (stepFeed^[n] p).2 := by
  have H (i : Fin k.val) := finite (p.1 i) (p.2 i) (h i)
  choose n hn using H
  exact ⟨Finset.univ.sup n, fun i => hn i _ (Finset.le_sup (Finset.mem_univ _)) k p i rfl rfl⟩

def FlatOk (p : Poly) (a : Slots) := (a.val.take 256).map IScalar.val = values p.toList

def Outputs {X : Type} (f : Fin k.val → Option Poly) (P : Poly → X → Prop)
    (a : Arr X k) := ∀ i, ∃ p, f i = some p ∧ P p (atIdx a i)

theorem finished {rel : KS → State → Prop} (p : Feed k) (m : Machine k)
    (h : matchesFeed rel p m) (done : Full p.2) : Outputs (answer p) FlatOk m.2.1 := by
  intro i
  rw [answer, FIPS203.fillPoly.eq_1, dif_pos (done i)]
  refine ⟨_, rfl, ?_⟩
  have hn := h.1.2.2 i
  have ⟨l, r⟩ := h.1.1 i
  simp only [min_eq_right hn, min_eq_left (done i)] at l
  rw [l] at r
  simpa [FlatOk, values, List.map_take, List.take_take] using r

theorem success {rel : KS → State → Prop} (hk : Valid k) (link : Linked rel)
    (p : Feed k) (m : Machine k) (h : matchesFeed rel p m)
    (n : Nat) (done : Full (stepFeed^[n] p).2) :
    ∃ a, loop body m = .ok a ∧ Outputs (answer p) FlatOk a := by
  induction n generalizing p m with
  | zero =>
    rw [loop.eq_1, doneStep p m h done, bind_ok]
    exact ⟨_, rfl, finished p m h done⟩
  | succ n ih =>
    rw [loop.eq_1]
    by_cases full : Full p.2
    · rw [doneStep p m h full, bind_ok]
      exact ⟨_, rfl, finished p m h full⟩
    obtain ⟨m', eq, hm⟩ := advanceStep hk link p m h full
    rw [eq, bind_ok, ← unchanged p]
    rw [Function.iterate_succ_apply] at done
    exact ih _ _ hm done

def Bad (rel : KS → State → Prop) (m : Machine k) :=
  ∃ p, matchesFeed rel p m ∧ ∃ i, answer p i = none

unseal Aeneas.Std.Result in
theorem divergence {rel : KS → State → Prop} (hk : Valid k) (link : Linked rel) :
    ∀ m : Machine k, Bad rel m → loop body m = .div := by
  apply loop.fixpoint_induct body (fun f => ∀ m : Machine k, Bad rel m → f m = .div)
  · refine Lean.Order.admissible_pi_apply (β := fun _ : Machine k => Result (Buffers k))
      (fun m r => Bad rel m → r = .div) ?_
    intro m c hc closed bad
    have le := Lean.Order.csup_le hc (x := (Result.div : Result (Buffers k)))
      (fun x hx => Lean.Order.PartialOrder.rel_of_eq (closed x hx bad))
    exact Aeneas.Data.Coinductive.ITree.le_div_is_div (E := RustEffect) (R := Buffers k) (Lean.Order.CCPO.csup hc) le
  · rintro f ih m ⟨p, h, i, hi⟩
    have more : ¬Full p.2 := by
      intro done
      rw [answer, FIPS203.fillPoly.eq_1, dif_pos (done i)] at hi
      contradiction
    obtain ⟨m', eq, hm⟩ := advanceStep hk link p m h more
    simp only [eq, bind_ok]
    exact ih m' ⟨_, hm, i, by rw [unchanged, hi]⟩

def Sim {X : Type} (f : Fin k.val → Option Poly) (P : Poly → X → Prop)
    (r : Result (Arr X k)) :=
  (r = .div ∧ ∃ i, f i = none) ∨ ∃ a, r = .ok a ∧ Outputs f P a

theorem simulate {rel : KS → State → Prop} (hk : Valid k) (link : Linked rel)
    (p : Feed k) (m : Machine k) (h : matchesFeed rel p m) :
    Sim (answer p) FlatOk (sampling.sample_from_xof_loop ops (hasher k)
      m.1 m.2.1 m.2.2.1 m.2.2.2) := by
  change Sim (answer p) FlatOk (loop body m)
  by_cases bad : ∃ i, answer p i = none
  · exact Or.inl ⟨divergence hk link m ⟨_, h, bad⟩, bad⟩
  obtain ⟨n, done⟩ := commonBound p (fun i hi => bad ⟨i, hi⟩)
  exact Or.inr (success hk link p m h n done)

def startFeed (s : States k) : Feed k := (s, fun _ => [])

def initBuffers (k : Usize) : Buffers k := Array.repeat k (Array.repeat 272#usize 0#i16)

theorem startBatch (hk : Valid k) {rel : KS → State → Prop} (link : Linked rel)
    (s : States k) (rand : Batch k 504#usize) (st : PortableHash k)
    (ready : Produced rel (fun i => afterThree (s i)) (fun i => (outputThree (s i)).toList)
      (rand, st)) :
    ∃ d c v, sampling.sample_from_uniform_distribution_next ops rand
      (Array.repeat k 0#usize) (initBuffers k) = .ok (d, c, v) ∧
      Sim (answer (startFeed s)) FlatOk
        (sampling.sample_from_xof_loop ops (hasher k) c v st d) := by
  let p := stepFeed (stepFeed (stepFeed (startFeed s)))
  have init : All (fun _ => []) (Array.repeat k 0#usize, initBuffers k) := by
    intro i
    simp [Slot, Holds, atRepeat, values]
  obtain ⟨⟨d, c, v⟩, eq, h⟩ := spec_imp_exists (batch rand 21 (by scalar_tac) _ p.2 _ _ init
    (fun i => ⟨_, (ready i).2, by rw [scanThree]; rfl⟩))
  have ok := simulate hk link p (c, v, st, d) ⟨h, fun i => (ready i).1⟩
  simp only [p, unchanged] at ok
  exact ⟨d, c, v, eq, ok⟩

end MLKEM.Equivalence.Libcrux.Matrix
