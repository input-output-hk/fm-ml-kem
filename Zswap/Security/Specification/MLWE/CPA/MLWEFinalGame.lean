import GaudisCrypt.Logic.ECRnd
import Zswap.Security.Specification.MLWE.CPA.MLWESecondHop

/-! MLWE_PKE_Hash.ec, final game analysis. The random shift of the
last coordinate hides the selected message exactly. -/

set_option ec.strict true
namespace Zswap.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

module Game2 using (A : Adversary) {
  proc main () : Bool {
    var sd : seed, s : vector, t : vector, m0 : plaintext, m1 : plaintext,
      u : vector, v : R, b : Bool, b' : Bool;
    sd <$ dseed;
    s <$ L.dshort;
    t <$ L.duni;
    m0, m1 <- call A.choose (pk_encode ($sd, $t));
    u <$ L.duni;
    v <$ duni_R;
    b' <- call A.guess (c_encode ($u, $v));
    b <$ dbool;
    return decide ($b = $b')
  };
}

declare module A <: Adversary

theorem game2_equiv (mem : VariableAssignment) :
    Pr[ PKE.CPA(MLWE_PKE_HASH2,A).main () @ &mem : §res ] =
    Pr[ Game2(A).main () @ &mem : §res ] := by
  -- EC: proc; inline *. swap {2} 8 -3. call(_: true); wp.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} 8 -3
  equiv_call (_ : True); stmt_wp
  -- EC: rnd (fun z, z &+ m_encode (if b then m1 else m0){2})
  -- EC:     (fun z, z &- m_encode (if b then m1 else m0){2}).
  equiv_rnd (fun z => z + m_encode (if §b{2} then §m1{2} else §m0{2}))
    (fun z => z - m_encode (if §b{2} then §m1{2} else §m0{2}))
  -- EC: auto; call (_:true). auto => /> *; split => *; [ ring | split => *; [ring | smt()]].
  ec_auto; equiv_call (_ : True)
  ec_auto; ec_prep
  have hf : ∀ x, x ∈ duni_R.support :=
    fun x => SubProbability.mem_support_of_ne_zero (duni_R_fu x).ne'
  have hu : ∀ x y, mu1 duni_R x = mu1 duni_R y :=
    fun x y => congrArg ENNReal.toReal (L.duni_R_funi x y)
  grind

theorem game2_prob (mem : VariableAssignment)
    (Ag : islossless A.guess) (Ac : islossless A.choose) :
    Pr[ Game2(A).main () @ &mem : §res ] = 1/2 := by
  -- EC: byphoare => //. proc. rnd (pred1 b')=> //=.
  byphoare; phoare_proc
  phoare_rnd (pred1 §b')
  -- EC: conseq (: _ ==> true). + by move=> />; apply DBool.dbool1E.
  phoare_conseq (: _ ==> True)
  · simp [mu_pred1, dbool1E_mu1, pred1]
  -- EC: by islossless; smt(duni_ll dshort_ll).
  islossless <;> first | exact Ag | exact Ac

end Zswap.Security.Specification.MLWE_PKE_Hash
