import MLKEM.Security.Specification.FO_UU.Inversion.InversionGame
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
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

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

/-- The unique matching query is also the message accepted by TT. -/
def recovered (sk : pkey × skey) (c : Option ciphertext) (f : plaintext → randomness)
    (ro : FMap plaintext key) : Prop :=
  let m := dec sk.2 (oget c)
  c ≠ none ∧ m ≠ none ∧ oget c = enc (f (oget m)) sk.1 (oget m) ∧
    uniqueQuery sk.1 (oget c) f ro = m

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc}

variable [Countable ciphertext]

-- EC: call(_: ={RO2.RO.m, RO1E.FunRO.f, CCA.cstar, UU2.lD} /\ ...).
-- Keep the public key and challenge fixed even when the dummy secret key differs.
set_option maxHeartbeats 600000 in
theorem invert_ow_guess (pk₀ : pkey) :
    equiv[ A(H2BOW(FunRO),KEMROMx2.CCA.O(H2BOW(FunRO),UU2)).guess (pk,c,k) ~
      A(BOWHash(FunRO),KEMROMx2.CCA.O(BOWHash(FunRO),UU2)).guess (pk,c,k) :
      ={arg} ∧ ={glob A} ∧ ={RO2.RO.m,FunRO.f,KEMROMx2.CCA.cstar,UU2.lD} ∧
      (§KEMROMx2.CCA.sk{1}).1.1 = pk₀ ∧ (§KEMROMx2.CCA.sk{2}).1.1 = pk₀ ∧
      §T.PKEROM.OW_PCVA.sk{2} = (§KEMROMx2.CCA.sk{1}).1 ∧
      §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2} ==>
      ={RO2.RO.m,FunRO.f} ∧ (§KEMROMx2.CCA.sk{1}).1.1 = pk₀ ∧
      §T.PKEROM.OW_PCVA.sk{2} = (§KEMROMx2.CCA.sk{1}).1 ∧
      §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2} ∧ ={KEMROMx2.CCA.cstar} ] := by
  equiv_proc_to_stmt
  equiv_call (_ : ={RO2.RO.m,FunRO.f,KEMROMx2.CCA.cstar,UU2.lD} ∧
      (§KEMROMx2.CCA.sk{1}).1.1 = pk₀ ∧ (§KEMROMx2.CCA.sk{2}).1.1 = pk₀ ∧
      §T.PKEROM.OW_PCVA.sk{2} = (§KEMROMx2.CCA.sk{1}).1 ∧
      §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
    · ec_auto
  · equiv_proc; ec_auto
  · equiv_proc; stmt_inline*; ec_auto
    simp (disch := fp_disjoint) only [touched_set_of_le_compl, touched_getter_get_ite, ite_self]
    ec_prep
    grind
  · ec_auto; ec_progress

-- EC: have <- : ... byequiv => //. proc;inline *;wp;rnd{1}.
-- Couple the eager loop and move the target before the key samples.
set_option maxHeartbeats 600000 in
theorem invert_ow (mem : VariableAssignment) :
    Pr[ Gm3(H2BOW(FunRO),UU2,A).main () @ &mem :
      recovered (§KEMROMx2.CCA.sk).1 §KEMROMx2.CCA.cstar §FunRO.f §RO2.RO.m ] =
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] := by
  byequiv
  equiv_proc; stmt_swap{1} 12 -3
  equiv_seq 19 5 : (={FunRO.f} ∧ §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2} ∧
    (§KEMROMx2.CCA.sk{1}).1 = §T.PKEROM.OW_PCVA.sk{2} ∧
    §m'{2} = uniqueQuery (§KEMROMx2.CCA.sk{1}).1.1 §T.PKEROM.OW_PCVA.cc{2} §FunRO.f{1} §RO2.RO.m{1})
  · stmt_inline*; stmt_wp
    equiv_ecall (invert_ow_guess §pk1{2})
    stmt_wp; equiv_rnd; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
    equiv_while (={l} ∧ §m{1} = §m0{2} ∧ ={glob A} ∧ ¬ §H1.bad{1} ∧ §H2.merr{1} = none ∧
      ¬ §H2.invert{1} ∧ §J.RF.m{1} = FMap.empty)
    · ec_auto; ec_progress
    ec_auto; intros
    constructor
    · grind
    intros
    constructor
    · grind
    intros; grind [oget]
  stmt_inline*; stmt_wp; equiv_rnd{1}
  ec_auto; intros
  have hb := (is_lossless_iff_expected _).mp dbool_ll
  refine ⟨hb, ?_⟩
  intro _ _
  rename_i m'₂ h b hmem
  cases m'₂ <;> simp only [Option.getD, ite_self] <;> grind [recovered, oget]

end
end MLKEM.Security.Specification.FO_UU
