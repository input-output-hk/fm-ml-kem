import MLKEM.Security.Specification.FO_MLKEM.SameScheme
import MLKEM.Security.Specification.FO_UU.CCAConclusion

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

/-- Globals of the single-oracle game and its two-oracle adapter. -/
noncomputable abbrev adapterState :=
  restrictions {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
    -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar, -RO1.RO.m,
    -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m}

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : Footprint.Restricted RA uuState]
  [ht : Footprint.Restricted RA ttState]

include hu in
theorem adapter_declared : Module.Declared B1x2 uuState := by
  have ag : Module.ECGlob A RA := inferInstance
  exact ⟨by fp_finite, fvP_B1x2.trans (sup_le (ag.le.trans hu.restr) (by fp_disjoint))⟩

local notation "RB" => RA ⊔ (B1x2.hash.footprint ⊔ (CountH.c_h.footprint ⊔ RO.RO.m.footprint))

theorem adapter_glob : Module.ECGlob B1x2 RB :=
  extendGlob A B1x2 (by fp_finite) fvP_B1x2

include ht in
theorem adapter_restricted : Footprint.Restricted RB ttState :=
  ⟨ht.finite.sup (by fp_finite), sup_le ht.restr (by fp_disjoint)⟩

attribute [local instance] adapter_declared adapter_glob adapter_restricted

-- Specialize the five UU reductions to the same adapter. These aliases
-- retain the original procedures and their oracle arguments.
noncomputable abbrev K_D :=
  letI := adapter_declared
  D B1x2

noncomputable abbrev K_BUUC := BUUC B1x2

noncomputable abbrev K_BUUCI := BUUCI B1x2

noncomputable abbrev K_BUUOWMod := BUUOWMod B1x2

noncomputable abbrev K_RecoveryCorr := RecoveryCorr B1x2

variable [Countable pkey] [Countable skey] [Countable ciphertext]
  [Countable randomness] [Countable key] [Countable pkhash]

/-- FO_MLKEM.ec, conclusion_fo_mlkem. IND-CCA reduction for a single
random oracle indexed by the plaintext and the public key hash. -/
theorem conclusion_fo_mlkem (mem : VariableAssignment) (qHK : ℤ)
    (qt : qHT = qHK) (qu : qHU = qHK)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H0 <: KHash {-CountH.c_h,-RA}),
      ∀ (D <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountH.c_h,-RA}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ])
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    |Pr[ KEMROM.CCA(RO.RO.asRO,FO_K,A).main () @ &mem : §res ] - 1/2| ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(K_BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(K_BUUOWMod))).main () @ &mem : §res ] - 1/2| +
      ((2 * qHK + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(K_BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((2 * qHK + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(K_BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((2 * qHK + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(K_RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(K_BUUOWMod))).main () @ &mem : §res ] +
      |Pr[ J.IND(J.PRF,K_D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,K_D).main () @ &mem : §res ]| +
      2 * ((2 * qHK + 2 : ℤ) : ℝ) * T.Base.eps_msg := by
  -- EC: have := Top.UU.conclusion_cpa (B1x2(A)) &m qHv qV0 qP0 qHCv pHCsmall _ _.
  rw [← same_scheme mem]
  have sum : qHT + qHU = 2 * qHK := by rw [qt,qu,two_mul]
  rw [← sum]
  haveI := adapter_declared
  refine conclusion_cpa(cloneName, params, B1x2, (RB)) mem qh v0 p0 hc small ?_ ?_
  · -- EC: move => RO O;apply (countB1x2 RO O qHTHK qHUHK A_count) => //.
    intro H _ O _
    exact countB1x2(cloneName, params, pkh, A, RA, H, O) qHK qt qu A_count
  · -- EC: move => H O Odec_ll Hget1_ll Hget2_ll.
    intro H _ O _ od h1 h2
    exact B1x2_ll(cloneName, params, pkh, A, RA, H, O) od h1 h2 A_ll

end
end MLKEM.Security.Specification.FO_UU
