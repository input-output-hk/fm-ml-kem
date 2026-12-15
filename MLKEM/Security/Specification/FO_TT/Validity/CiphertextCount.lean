import MLKEM.Security.Specification.FO_TT.Validity.CiphertextState
import MLKEM.Security.Specification.Gaudi.HoareAnd
import GaudisCrypt.Logic.ECHoareCallOracles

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

@[fp_bound] theorem fvP_CountH : FVP.fvP CountH ≤ CountO.c_h.footprint := by
  fp_module CountO.c_h
@[fp_bound] theorem fvP_CountO : FVP.fvP CountO ≤ CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint := by
  fp_module (Lens.pair CountO.c_cvo CountO.c_pco)
@[fp_bound] theorem fvP_G0_O : FVP.fvP G0.O ≤
    (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔ (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ Gm.log.footprint)))) := by
  fp_module (Lens.pair PKEROM.OW_PCVA.sk (Lens.pair PKEROM.OW_PCVA.cc (Lens.pair Gm.m (Lens.pair Gm.r Gm.log))))

instance Orclb_bound : Module.GlobBound Orclb RO.RO.m.footprint :=
  ⟨fvP_Orclb,by fp_finite⟩

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0} with glob RA

variable [Countable ciphertext]
/-- Every hybrid call is made inside a ciphertext validity call.
The other two procedures leave both counters unchanged. -/
theorem G0_calls
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    hoare[ Hybrid0.Rn(Orclb,G0).main : True ==> §Hybrid0.Count.c ≤ qV ] := by
  -- EC: proc. inline 2.
  hoare_proc
  stmt_inline 1
  stmt_wp
  -- EC: conseq (_ : Count.c <= CountO.c_cvo) (_: CountO.c_cvo <= qV); 1: smt().
  hoare_conseq (: _ ==> §Hybrid0.Count.c ≤ §CountO.c_cvo ∧ §CountO.c_cvo ≤ qV)
  case post => rintro _ _ _ _ ⟨h,h'⟩; exact le_trans h h'
  apply hoare_and
  · -- EC: wp; call (: Count.c <= CountO.c_cvo).
    hoare_call (: §Hybrid0.Count.c ≤ §CountO.c_cvo)
    · hoare_proc; stmt_inline*; ec_auto; ec_progress
    · hoare_proc; stmt_inline*; ec_auto; ec_progress
    · hoare_proc; stmt_inline*; ec_auto; ec_progress
    · stmt_inline*; ec_auto; ec_progress
  · -- EC: wp; call (A_count (<:G0(Orclb, OrclCount(O)).H) (<: G0(Orclb, OrclCount(O)).O)).
    have H := @A_count (H(G0.RO(Orclb))) ⟨by fp_finite,by fp_disjoint⟩
      (G0.O(Orclb,Hybrid0.OrclCount(Hybrid0.R(Orclb)))) ⟨by fp_finite,by fp_disjoint⟩
    hoare_call H
    stmt_inline*; ec_auto

end
end MLKEM.Security.Specification.FO_TT
