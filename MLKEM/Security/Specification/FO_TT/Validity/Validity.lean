import MLKEM.Security.Specification.FO_TT.Validity.ValidityGames
import MLKEM.Security.Specification.FO_TT.Correctness.LazyOracle
import MLKEM.Security.Specification.Gaudi.MixedFootprint

/-! FO_TT.ec, lines 981–1009 and 1049–1085. Gaudi's adversary
call rule requires countable query types, including ciphertexts.
The actual fixed-length ML-KEM types are finite. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc}

section
variable [Countable randomness]

module G_PCO using (O : RO.RO_T) {
  proc distinguish = G(A,PCO(O),O).distinguish;
}
module G_PCO1 using (O : RO.RO_T) {
  proc distinguish = G(A,PCO1(O),O).distinguish;
}

@[fp_bound] theorem fvP_G_PCO : FVP.fvP G_PCO.distinguish ≤ FVP.fvP A ⊔
    (PKEROM.OW_PCVA.sk.footprint ⊔ PKEROM.OW_PCVA.cc.footprint) := by
  fp_module_mixed (Lens.pair PKEROM.OW_PCVA.sk PKEROM.OW_PCVA.cc)

@[fp_bound] theorem fvP_G_PCO1 : FVP.fvP G_PCO1.distinguish ≤ FVP.fvP A ⊔
    (PKEROM.OW_PCVA.sk.footprint ⊔ PKEROM.OW_PCVA.cc.footprint) := by
  fp_module_mixed (Lens.pair PKEROM.OW_PCVA.sk PKEROM.OW_PCVA.cc)

end

variable [Countable ciphertext]

-- Inline all three oracle bodies in the call rule.
set_option maxHeartbeats 600000 in
theorem OW_PCVA_G_PCO (mem : VariableAssignment) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ G(A,PCO(RO.LRO),RO.LRO).distinguish () @ &mem : §res ] := by
  -- EC: byequiv => //; proc. seq 5 6: (={m', glob OW_PCVA}).
  byequiv
  equiv_proc
  equiv_seq 5 6 : (={m', PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc})
  · -- EC: call (: ={glob RO.RO, glob OW_PCVA}).
    equiv_call (_ : ={RO.RO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc})
    · equiv_proc; stmt_inline*; stmt_sp; stmt_if
      · ec_auto
      · stmt_sp; stmt_if <;> ec_auto; ec_prep; grind
      · ec_auto
    · -- EC: proc; inline{1} 1; sp; wp. if => //; 2: by inline *; auto.
      equiv_proc; stmt_inline*; stmt_sp; stmt_if
      · ec_prep; grind
      · stmt_if{2} <;> ec_auto <;> ec_prep
        · rename_i h1 h2 h3
          cases h2
          rw [h1]
          simp [oget]
        · rename_i h1 h2 h3
          cases h2
          grind
      · ec_auto; ec_prep; grind
    · simp only [POracle.get.mk_simp]
      equiv_proc; ec_auto
    -- EC: inline{1} 4; wp. call (: ={glob RO.RO}); 1: by sim.
    stmt_inline*; ec_auto; ec_prep; grind
  -- EC: inline{1} 1; inline{1} 3; sp; wp. if{1}; 2: by auto => /> ? ->.
  -- EC: wp; call{1} (: true ==> true); 1: by islossless.
  have hll := (is_lossless_iff_expected _).mp randd_ll
  stmt_inline*; stmt_sp; stmt_if{1} <;> ec_auto; ec_prep
  refine ⟨hll, ?_⟩
  intro r _ h
  cases m'₂ <;> simp at h; grind

variable [Countable randomness]

-- The two simulations and both oracle comparisons share this proof budget.
set_option maxHeartbeats 1000000 in
/-- Every checked message now receives an oracle entry, even on failure. -/
theorem PCO_PCO2 (mem : VariableAssignment) :
    Pr[ G(A,PCO(RO.LRO),RO.LRO).distinguish () @ &mem : §res ] =
    Pr[ G(A,PCO2(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ] := by
  -- EC: have hll : forall (_ : plaintext), is_lossless randd by move=> _; apply randd_ll.
  have hll := fun _ : plaintext => randd_ll
  -- EC: have <- : Pr[G_PCO(RO.RO).distinguish() @ &m : res] = ...
  trans Pr[ G(A,PCO(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ]
  · symm
    -- EC: by byequiv (RO.FullEager.RO_LRO_D (<:G_PCO) hll).
    have H := RO.FullEager.RO_LRO_D G_PCO.distinguish hll
    simp only [G_PCO.distinguish.apply_simp] at H
    byequiv H
  trans Pr[ G(A,PCO1(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ]
  · -- EC: byequiv => //.
    -- EC: sim (G_PCO(RO.RO).O.pco ~ G_PCO1(RO.RO).O.pco : ={glob RO.RO, glob OW_PCVA}).
    byequiv
    equiv_proc; stmt_wp
    equiv_call (_ : ={RO.RO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc})
    · equiv_proc; stmt_inline*; stmt_sp; stmt_if
      · ec_auto
      · stmt_sp; stmt_if <;> ec_auto; ec_prep; grind
      · ec_auto
    · equiv_proc; stmt_inline*; stmt_sp; stmt_if
      · ec_prep; grind
      · stmt_if
        · ec_prep; grind
        · ec_auto; ec_prep; grind
        · -- EC: call (: ={x, glob RO.RO} ==> ={glob RO.RO});1: by proc; inline *; sim.
          equiv_seq 4 4 : (={glob A, RO.RO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, m', rv})
          · ec_auto; ec_prep; grind
          · ec_auto; ec_prep
      · ec_auto; ec_prep; grind
    · simp only [POracle.get.mk_simp]
      equiv_proc; ec_auto
    stmt_inline*; ec_auto; ec_prep; grind
  trans Pr[ G(A,PCO1(RO.LRO),RO.LRO).distinguish () @ &mem : §res ]
  · -- EC: by byequiv (RO.FullEager.RO_LRO_D (<:G_PCO1) hll).
    have H := RO.FullEager.RO_LRO_D G_PCO1.distinguish hll
    simp only [G_PCO1.distinguish.apply_simp] at H
    byequiv H
  -- EC: sim (G_PCO1(RO.LRO).O.pco ~ G_PCO2.O.pco : ={glob RO.RO, glob OW_PCVA}).
  byequiv
  equiv_proc; stmt_wp
  equiv_call (_ : ={RO.RO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc})
  · equiv_proc; stmt_inline*; stmt_sp; stmt_if
    · ec_auto
    · stmt_sp; stmt_if <;> ec_auto; ec_prep; grind
    · ec_auto
  · -- EC: proc; sp. if{1}; last first.
    equiv_proc; stmt_inline*; stmt_sp; stmt_if{1}
    · stmt_if{1} <;> ec_auto <;> ec_prep <;> grind
    · ec_auto; ec_prep; grind
  · simp only [POracle.get.mk_simp]
    equiv_proc; ec_auto
  stmt_inline*; ec_auto; ec_prep; grind

theorem OW_PCVA_G_PCO2 (mem : VariableAssignment) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ G(A,PCO2(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ] :=
  le_trans (OW_PCVA_G_PCO mem) (PCO_PCO2 mem).le

end
end MLKEM.Security.Specification.FO_TT
