import MLKEM.Security.Specification.FO_UU.Oracles.Regions
import MLKEM.Security.Specification.FO_MLKEM.CombinedCount
import MLKEM.Security.Specification.FO_MLKEM.PairedQueries
import GaudisCrypt.Logic.ECEcallEquiv

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m}

variable [Countable ciphertext] [Countable randomness] [Countable key] [Countable pkhash]

local instance : Module.Declared B1x2
    (by ec_region KEMROMx2.CCA.sk, KEMROMx2.CCA.cstar, KEMROM.CCA.sk, KEMROM.CCA.cstar,
      RO1.RO.m, RO1.FRO.m, RO2.FRO.m, RO2.RO.m) :=
  declared_of_region (by ec_region A, B1x2.hash, CountH.c_h, RO.RO.m)

-- Inline the adapter and apply the framed oracle specifications.
set_option maxHeartbeats 1500000 in
/-- FO_MLKEM.ec, same_scheme. The CCA game with the single product
oracle agrees exactly with the UU game against the adapter. -/
theorem same_scheme (mem : VariableAssignment) :
    Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,B1x2).main () @ &mem : §res ] =
    Pr[ KEMROM.CCA(RO.RO.asRO,FO_K,A).main () @ &mem : §res ] := by
  -- EC: rewrite (go_parametric (B1x2(A)) &m).
  rw [go_parametric(B1x2) mem]
  -- EC: byequiv => //. proc. inline {1} 9;wp.
  byequiv
  equiv_proc
  stmt_inline{1} 4; stmt_wp
  equiv_call (_ : ={KEMROM.CCA.sk,KEMROM.CCA.cstar} ∧
    §B1x2.hash{1} = pkh (§KEMROM.CCA.sk{2}).1.1 ∧
    linked §RO.RO.m{1} §B1x2.hash{1} §RO1.RO.m{1} §RO2.RO.m{1} §RO.RO.m{2})
  · -- EC: proc;sp;if;1,3: by auto.
    equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · equiv_ecall (pair_dec (§KEMROM.CCA.sk{2}).1.1 §RO.RO.m{1})
      equiv_auto; ec_progress
    · equiv_auto
  · equiv_proc_to_stmt; equiv_call paired_get; equiv_auto; ec_progress
  · stmt_inline{1} 4; stmt_wp
    equiv_ecall (pair_enc §pk{1} FMap.empty)
    stmt_inline*; equiv_auto
    intros
    simp [FMap.mem_empty,linked,otherHashes]
    grind only

end
end MLKEM.Security.Specification.FO_UU
