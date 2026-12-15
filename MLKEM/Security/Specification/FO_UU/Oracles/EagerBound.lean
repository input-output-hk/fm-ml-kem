import MLKEM.Security.Specification.FO_UU.Oracles.EagerGame

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

theorem overwrite {α β : Type} (x : Lens α VariableAssignment) (y : Lens β VariableAssignment)
    [Lens.Disjoint y x] (g : VariableAssignment) (a b : α) (c : β) :
    x.set a (y.set c (x.set b g)) = x.set a (y.set c g) := by
  rw [Lens.set_outward x y, x.set_set]

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f}

theorem Gm1_real (mem : VariableAssignment) :
    Pr[ Gm1(RealRO,A).main () @ &mem : §res ] =
    Pr[ FinMain(RO1.RO.asRO,DG1).main () @ &mem : §res ] := by
  -- EC: by byequiv => //;proc;inline *;sim.
  rw [← PairU_real]
  byequiv
  equiv_proc; stmt_inline{2} 1
  stmt_inline{1} 1; stmt_inline{2} 2
  equiv_sim
  stmt_inline*; ec_auto; ec_prep; rw [overwrite]

theorem Gm1_eager (mem : VariableAssignment) :
    Pr[ Gm1(RO_x2E,A).main () @ &mem : §res ] =
    Pr[ FinMain(FunRO,DG1).main () @ &mem : §res ] := by
  -- EC: by rewrite /idfun /=;byequiv => //;proc;inline *;sim.
  rw [← PairU_eager]
  byequiv
  equiv_proc; stmt_inline{2} 1
  stmt_inline{1} 1; stmt_inline{2} 2
  equiv_sim
  stmt_inline*; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
  equiv_while (§l{1} = §l0{2} ∧ §m{1} = §m0{2} ∧
    ∀ f, FunRO.f.set f §allGlobals{1} = FunRO.f.set f §allGlobals{2})
  · ec_auto; ec_progress
  stmt_wp
  -- EC: apply MUniFinFun.dfun_ll. The extra initialization writes only
  -- a local table during the loop. Its final global write is overwritten.
  equiv_while{2} (={allGlobals}) ((§l{2}).length)
  · while_ll_phoare
    intro σ
    phoare_auto
    exact fun _ _ _ => randd_ll
  · intro σ z
    hoare_auto
    rintro t l m ⟨he, hn, rfl⟩ a _
    cases l <;> simp_all
  ec_auto
  intros
  refine ⟨by assumption, ?_⟩
  intro t _ he _
  constructor
  · intro f
    rw [overwrite, he]
  · rintro t₁ t₂ _ _ ⟨_, hm, hs⟩ _ _ a _ b _ c _
    rw [hm, hs]

theorem uu_goal_eager [Countable randomness] (mem : VariableAssignment) :
    Pr[ Gm1(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),A).main () @ &mem : §res ] =
    Pr[ Gm1(RO_x2E,A).main () @ &mem : §res ] := by
  rw [← realRO_eq, Gm1_real mem, Gm1_eager mem]
  letI : Module.Declared DG1 (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ FunRO.f.footprint) :=
    ⟨by fp_finite, fvP_DG1.trans (by fp_disjoint)⟩
  exact pr_RO_FunRO_D DG1 mem

end
end MLKEM.Security.Specification.FO_UU
