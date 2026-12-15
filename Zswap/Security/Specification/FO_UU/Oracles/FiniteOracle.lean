import GaudisCrypt.Logic.ECWhileRel
import Zswap.Security.Specification.FO_UU.FO_UU

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

/-! PROM.ec 853–1043, restricted to distinguishers with init and get.
FunRO samples its finite table in enumeration order, then exposes it
as a total function. This fuses FinRO with the conversion to FunRO. -/

noncomputable def enum : List plaintext := Finset.univ.toList

module GenFinRO using (O : RO1.RO_T) : (@Oracle plaintext randomness) {
  proc init () : Unit {
    var l : List plaintext;
    l <- enum;
    _ <- call O.init ();
    while (!(List.isEmpty $l)) {
      _ <- call O.sample (List.headD $l (default : plaintext));
      l <- List.tail $l;
    }
    return ()
  };
  proc get = O.get;
}

module_var FunRO.f : plaintext → randomness

module FunRO : (@Oracle plaintext randomness) {
  proc init () : Unit {
    var l : List plaintext, m : FMap plaintext randomness, x : plaintext, r : randomness;
    l <- enum;
    m <- FMap.empty;
    while (!(List.isEmpty $l)) {
      x <- List.headD $l (default : plaintext);
      r <$ randd;
      if (¬ FMap.dom $m $x) {
        m <- FMap.set $m $x $r;
      }
      l <- List.tail $l;
    }
    FunRO.f <- fun z => oget (FMap.get $m z);
    return ()
  };
  proc get (x : plaintext) : randomness {
    return $FunRO.f $x
  };
}

theorem RO_LFinRO_init :
    equiv[ RO1.RO.asRO.init ~ GenFinRO(RO1.LRO).init :
      ={RO1.RO.m} ==> ={res, RO1.RO.m} ] := by
  -- EC: proc; inline *. while{2} true (size l{2}); auto.
  equiv_proc; stmt_inline*
  equiv_while{2} (True) ((§l{2}).length)
  · while_ll_phoare
    intro σ
    ec_auto
  · intro σ z
    ec_auto
    rintro (_|⟨x,l⟩) <;> simp
    omega
  ec_auto

theorem GFinRO_RO_init :
    equiv[ GenFinRO(RO1.RO.asRO).init ~ FunRO.init :
      True ==> ∀ x, FMap.dom §RO1.RO.m{1} x ∧
        oget (FMap.get §RO1.RO.m{1} x) = §FunRO.f{2} x ] := by
  -- EC: while ( ={l, RO.m} /\ (forall x, x \in RO.m \/ x \in l){1}).
  equiv_proc; stmt_inline*; stmt_wp
  equiv_while (={l} ∧ §RO1.RO.m{1} = §m{2} ∧
    ∀ x, FMap.dom §RO1.RO.m{1} x ∨ x ∈ §l{1})
  · ec_auto; ec_prep
    refine ⟨rfl, ?_⟩
    cases l₂ with
    | nil => contradiction
    | cons y ys =>
      intro x
      simp only [List.headD, List.tail_cons]
      split <;> grind [FMap.mem_set]
  ec_auto; ec_prep
  constructor
  · simp [enum]
  · rintro s t _ _ ⟨_, hm, h⟩ hl _ x
    have e := List.isEmpty_iff.mp hl
    exact ⟨(h x).resolve_right (by simp [e]), by rw [hm]⟩

theorem GFinRO_RO_get :
    equiv[ GenFinRO(RO1.RO.asRO).get (x) ~ FunRO.get (x) :
      ={x} ∧ (∀ z, FMap.dom §RO1.RO.m{1} z ∧
        oget (FMap.get §RO1.RO.m{1} z) = §FunRO.f{2} z) ==>
      ={res} ∧ (∀ z, FMap.dom §RO1.RO.m{1} z ∧
        oget (FMap.get §RO1.RO.m{1} z) = §FunRO.f{2} z) ] := by
  -- EC: proc; rcondf{1} ^if; auto => />; 1: smt(); move=> ??; apply dout_ll.
  equiv_proc; stmt_wp; equiv_rnd{1}; ec_auto; ec_prep
  have := (is_lossless_iff_expected _).mp randd_ll
  grind

end Zswap.Security.Specification.FO_UU
