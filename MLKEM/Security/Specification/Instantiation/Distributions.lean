import MLKEM.Models.Gaudi.Serialization
import MLKEM.Security.Specification.Games.PKE_ROM

/-! MLKEMSecurity.ec, lines 19–82. We realize the finite byte-array
distribution directly as the uniform distribution on vectors. EasyCrypt
constructs it by mapping lists of independent bytes to arrays. Full support,
uniformity and losslessness characterize the law used in the reductions. -/

set_option ec.strict true
namespace MLKEM.Security.Specification
open GaudisCrypt GaudisCrypt.EC MLKEM.Models.Gaudi
open scoped Classical

theorem kvec_le4 [p : Models.Gaudi.Params] : kvec ≤ 4 := by
  cases p with
  | mk v => cases v <;> decide

theorem dv_vals [p : Models.Gaudi.Params] : dv = 4 ∨ dv = 5 := by
  cases p with
  | mk v => cases v <;> decide

/-- EC's eta_vals is a hypothesis of the security theory.
Its two concrete interpretations are theorems here. -/
def EtaVals [Models.Gaudi.Params] : Prop := eta1 = 2 ∧ eta2 = 2

theorem eta_vals768 : @EtaVals params768 := by constructor <;> rfl
theorem eta_vals1024 : @EtaVals params1024 := by constructor <;> rfl
theorem eta_vals512_fails : ¬ @EtaVals params512 := by unfold EtaVals; decide

def bytesEquiv (n : Nat) : (Fin n → Fin 256) ≃ Bytes n where
  toFun f := Vector.ofFn fun i => UInt8.ofFin (f i)
  invFun v i := (v[i.val]).toFin
  left_inv f := by funext i; simp
  right_inv v := by apply Vector.ext; intro i hi; simp

noncomputable scoped instance (n : Nat) : Fintype (Bytes n) :=
  Fintype.ofEquiv _ (bytesEquiv n)

theorem card_seed : Fintype.card Seed = 2^256 := by
  rw [← Fintype.card_congr (bytesEquiv 32), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  decide

-- EC: abbrev srand = darray32 W8.dword.
noncomputable abbrev srand : SubProbability Seed := SubProbability.uniform
theorem srand_ll : is_lossless srand := uniform_ll
theorem srand_fu : is_full srand := uniform_fu
theorem srand_uni : is_uniform srand := funi_uni uniform_funi

-- EC: abbrev dRO = darray32 W8.dword `*` darray32 W8.dword.
noncomputable abbrev dRO := dprod srand srand
theorem dRO_ll : is_lossless dRO := dprod_ll srand_ll srand_ll

-- EC: abbrev dnbytes = darray128 W8.dword.
noncomputable abbrev dnbytes : SubProbability (Bytes 128) := SubProbability.uniform
theorem dnbytes_ll : is_lossless dnbytes := uniform_ll

noncomputable def msgParams : PKE.Params (plaintext := Seed) :=
  ⟨srand, srand_ll, srand_fu, srand_uni⟩

theorem eps_seed : PKE.eps_msg (plaintext := Seed) = 1 / (2 : ℝ)^256 := by
  rw [PKE.eps_msg, card_seed, Nat.cast_pow, Nat.cast_ofNat]

theorem srand_point (x : Seed) : mu1 srand x = 1 / (2 : ℝ)^256 :=
  (PKE.eps_msgE msgParams x).trans eps_seed

theorem seed_list_bound (l : List Seed) (MAX : ℤ) (hMAX : 0 ≤ MAX) :
    mu srand (fun x => (l.length : ℤ) ≤ MAX ∧ x ∈ l) ≤
      (MAX : ℝ) * (1 / (2 : ℝ)^256) := by
  rw [← eps_seed]
  exact PKE.OWvsIND.boundl msgParams l MAX hMAX

end MLKEM.Security.Specification
