import MLKEM.Security.Specification.FO_MLKEM.CombinedCount
import MLKEM.Security.Specification.FO_MLKEM.PairedQueries
import GaudisCrypt.Logic.ECEcallEquiv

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

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m}

@[fp_bound] theorem fvP_B1x2 : FVP.fvP B1x2 ≤ FVP.fvP A ⊔
    (B1x2.hash.footprint ⊔ (CountH.c_h.footprint ⊔ RO.RO.m.footprint)) := by
  fp_module (Lens.pair B1x2.hash (Lens.pair CountH.c_h RO.RO.m))

variable [Countable ciphertext] [Countable randomness] [Countable key] [Countable pkhash]

-- Inline the adapter and apply the framed oracle specifications.
set_option maxHeartbeats 1500000 in
/-- FO_MLKEM.ec, same_scheme. The CCA game with the single product
oracle agrees exactly with the UU game against the adapter. -/
theorem same_scheme (mem : VariableAssignment) :
    Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,B1x2).main () @ &mem : §res ] =
    Pr[ KEMROM.CCA(RO.RO.asRO,FO_K,A).main () @ &mem : §res ] := by
  -- EC: rewrite (go_parametric (B1x2(A)) &m).
  letI : Module.Declared B1x2 (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      KEMROM.CCA.sk.footprint ⊔ KEMROM.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
      RO1.FRO.m.footprint ⊔ RO2.FRO.m.footprint ⊔ RO2.RO.m.footprint) :=
    ⟨by fp_finite, fvP_B1x2.trans (by fp_disjoint)⟩
  rw [go_parametric B1x2 mem]
  -- EC: byequiv => //. proc. inline {1} 9;wp.
  byequiv
  equiv_proc
  stmt_inline{1} 4; stmt_wp
  equiv_call (_ : ={KEMROM.CCA.sk,KEMROM.CCA.cstar} ∧
    §B1x2.hash{1} = pkh (§KEMROM.CCA.sk{2}).1.1 ∧
    linked §RO.RO.m{1} §B1x2.hash{1} §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2})
  · -- EC: proc;sp;if;1,3: by auto.
    equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · equiv_ecall (pair_dec (§KEMROM.CCA.sk{2}).1.1 §RO.RO.m{1})
      ec_auto; ec_progress
    · ec_auto
  · equiv_proc_to_stmt; equiv_call paired_get; ec_auto; ec_progress
  · stmt_inline{1} 4; stmt_wp
    equiv_ecall (pair_enc §pk{1} FMap.empty)
    stmt_inline*; ec_auto
    intros
    simp [FMap.mem_empty,linked,otherHashes]
    grind

end
end MLKEM.Security.Specification.FO_UU
