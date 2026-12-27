import MLKEM.Security.Specification.Instantiation.MLWEAlgebraicCCA

/-! MLKEMSecurity.ec, dvector_poly2alg. The same coefficient bijection
transports both the short and the uniform product distributions. -/

namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical Matrix

variable [Params]

theorem iid_mass (d : SubProbability Poly) (v : PolyVec) :
    (iid kvec d).1 {v} = ∏ i : Fin kvec, d.1 {v[i.val]} := by
  obtain ⟨f,rfl⟩ := (ofFnEquiv kvec).surjective v
  have he := map_mu1_inj (MLWE.dvector d kvec) (ofFnEquiv kvec).injective f
  rw [MLWE.dvector1E] at he
  refine he.trans ?_
  simp [ofFnEquiv]

theorem dvector_poly2alg (d : SubProbability Poly) :
    MLWE.dvector (d >>= fun p => pure (poly2polyr p)) kvec =
      (iid kvec d >>= fun v => pure (poly2alg v)) := by
  apply SubProbability.ext_singleton
  intro x
  obtain ⟨v,rfl⟩ := vecEquiv.surjective x
  refine Eq.trans ?_ (map_mu1_inj (iid kvec d) vecEquiv.injective v).symm
  rw [MLWE.dvector1E, iid_mass]
  exact Finset.prod_congr rfl fun i _ => map_mu1_inj d coeffEquiv.injective v[i.val]

theorem noise_bound_eq (v : Poly) :
    noiseParams.under_noise_bound (poly2polyr v) (noiseParams.max_noise - noiseParams.cv_bound_max)
      = underBound v := by
  change withinBound (polyr2poly (poly2polyr v)) (831 - (roundRatio q (2^(dv+1)) : ℤ)) = _
  rw [poly2polyrK]
  have hb : roundRatio q (2^(dv+1)) ≤ 831 := by
    rcases dv_vals with h | h <;> rw [h] <;> decide
  unfold withinBound underBound
  apply congrArg (List.all v.toList)
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, norm, q] at *
  omega

theorem noise1_eq (a : PolyMat) (s e r e1 : PolyVec) (e2 : Poly) :
    MLWE_PKE_Hash.noise_exp_part1 noiseParams (poly2almat a) (poly2alg s) (poly2alg e)
      (poly2alg r) (poly2alg e1) (poly2polyr e2) = poly2polyr (noise1 a s e r e1 e2) := by
  let u := vecAdd (mv (transpose a) r) e1
  have he : poly2alg (Vector.zipWith sub (roundedU u) u) =
      noiseParams.rnd_err_u (poly2alg u) := by
    change _ = poly2alg (roundedU (alg2poly (poly2alg u))) - poly2alg u
    rw [poly2algK]
    funext i
    simp only [poly2alg, Vector.getElem_zipWith, subE, Pi.sub_apply]
  simp only [noise1, subE, addE, poly2alg_dot, MLWE_PKE_Hash.noise_exp_part1,
    ← poly2almat_trmx, ← poly2alg_mmul, ← poly2alg_add]
  rw [he]

variable [Keccak]

theorem short_law :
    MLWE_PKE_Hash.L.dshort mlwe = (shortVec >>= fun v => pure (poly2alg v)) :=
  dvector_poly2alg shortPoly

theorem uniform_law :
    MLWE_PKE_Hash.L.duni mlwe = (uniformVec >>= fun v => pure (poly2alg v)) :=
  dvector_poly2alg uniformPoly

theorem failure_eq (mem : VariableAssignment) : failure mem = algebraicFailure mem := by
  unfold failure algebraicFailure
  byequiv
  equiv_proc
  equiv_rnd poly2polyr
  equiv_rnd poly2alg
  equiv_rnd poly2alg
  equiv_rnd poly2alg
  equiv_rnd poly2alg
  stmt_wp
  equiv_rnd; equiv_auto
  ec_prep
  have hs : MLWE_PKE_Hash.dseed mlwe = srand := rfl
  have hd : MLWE_PKE_Hash.dshort_R mlwe =
      (shortPoly >>= fun x => pure (poly2polyr x)) := rfl
  have hm : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  simp only [hs, hd, hm, short_law, noise1_eq, noise_bound_eq, true_and, iff_self, implies_true]

end MLKEM.Security.Specification.Formosa
