import MLKEM.Security.Specification.FO_UU.Inversion.InversionGame
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationGuess
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

section
variable {plaintext randomness pkey skey ciphertext key K : Type}
  [DecidableEq plaintext] (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

/-! FO_UU.ec 1090–1148. Describe the filtered set pointwise.
Until a correctness failure it is empty or the singleton target. -/

def seen (t : plaintext) (pk : pkey) (c : ciphertext) (f : plaintext → randomness)
    (ro : FMap plaintext key) (inv : Bool) : Prop :=
  ∀ m, m ∈ candidates pk c f ro ↔ m = t ∧ inv = true

variable {t : plaintext} {pk : pkey} {c : ciphertext} {f : plaintext → randomness}
    {ro : FMap plaintext key} {inv : Bool}

theorem seen_update (h : seen t pk c f ro inv) (sk : skey)
    (hc : enc (f t) pk t = c) (hd : dec sk c = some t)
    (m : plaintext) (hm : dec sk (enc (f m) pk m) = some m) (k : key) :
    seen t pk c f (if ¬FMap.dom ro m then FMap.set ro m k else ro)
      (if m = t then true else inv) := by
  simp only [seen, candidates, Finset.mem_filter, FMap.mem_fdom] at h ⊢
  intro x
  have := h x
  split
  · simp only [FMap.mem_set]; grind
  · grind

omit [DecidableEq plaintext] in
theorem seen_unique [Inhabited plaintext] (h : seen t pk c f ro inv) :
    uniqueQuery pk c f ro = some t ↔ inv = true := by
  cases inv
  · have hs : candidates pk c f ro = ∅ := by ext m; simp [h m]
    simp [uniqueQuery, hs]
  · have hs : candidates pk c f ro = {t} := by ext m; simp [h m]
    simp [uniqueQuery, hs]

end

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

-- EC: proc;inline *; case (m{1} \notin RO2.RO.m{1}).
-- Expand the two oracle implementations and check their filtered sets.
theorem invert_get :
    equiv[ H2BOW(FunRO).get2 (x) ~ H2(FunRO).get2 (x) :
      ={arg} ∧ ¬ §H1.bad{2} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2} ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={res} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}) ] := by
  equiv_proc; stmt_inline*; equiv_auto; ec_prep
  rename_i hbad hd h
  intro hi
  have hm : dec sk₂.1.2 (enc (f₂ m₂) sk₂.1.1 m₂) = some m₂ := by grind
  simp [hm, hbad, hd]
  simpa using seen_update h sk₂.1.2 rfl hd m₂ hm
    (if assoc lD₂ (enc (f₂ m₂) sk₂.1.1 m₂) ≠ none then
      oget (assoc lD₂ (enc (f₂ m₂) sk₂.1.1 m₂)) else a)

noncomputable abbrev counterVars : Finset VariableName :=
  simulationVars ∪ (by ec_region CountHx2.c_ht) ∪ (by ec_region CountHx2.c_hu)

noncomputable abbrev inversionVars : Finset VariableName :=
  counterVars ∪ (by ec_region T.PKEROM.OW_PCVA.sk) ∪ (by ec_region T.PKEROM.OW_PCVA.cc)

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A inversionVars]
variable (Z : Module.Varset) [Module.Declared Z inversionVars]

variable [Countable ciphertext]

-- EC: wp;call(:H1.bad, ... , ={H1.bad}).
-- Couple the three callbacks while no correctness failure has occurred.
set_option maxHeartbeats 3200000 in
theorem invert_guess (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-A,-Z}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-A,-Z}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    equiv[ A(H2BOW(FunRO),KEMROMx2.CCA.O(H2BOW(FunRO),UU2)).guess (pk,c,k) ~
      A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) :
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={arg} ∧ ={glob A} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}) ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}) ] := by
  equiv_proc_to_stmt
  equiv_call (_ : §H1.bad, ={glob A} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}, ={H1.bad}) (lossless := A_ll)
  case pre => equiv_auto; ec_progress; grind only
  case oracle =>
    equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · stmt_inline*; stmt_sp; stmt_if
      · ec_progress
      all_goals equiv_auto
    · equiv_auto; ec_progress
  case oracle =>
    equiv_proc; equiv_auto; ec_progress
  case oracle =>
    simp only [KEM_ROM_x2.POracle_x2.get2.mk_simp]
    equiv_conseq_frame invert_get
    ec_globs; ec_progress
  all_goals try (solve | islossless)
  all_goals try (solve | phoare_conseq (by islossless) (by
    hoare_proc; stmt_inline*; hoare_auto))
  upto_left_oracles
  all_goals hoare_proc; stmt_inline*; hoare_auto

end
end MLKEM.Security.Specification.FO_UU
