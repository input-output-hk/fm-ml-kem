import MLKEM.Security.Specification.MLWE.CPA.MLWEFirstHop

/-! MLWE_PKE_Hash.ec, hop2_left and hop2_right. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

declare module A <: Adversary

theorem hop2_left (mem : VariableAssignment) :
    Pr[ PKE.CPA(MLWE_PKE_HASH1,A).main () @ &mem : §res ] =
    Pr[ L.MLWE_H(B2(A)).main (true,false) @ &mem : §res ] := by
  -- EC: byequiv => //. proc. inline *.
  byequiv
  equiv_proc; stmt_inline*
  -- EC: swap {2} 7 -5. swap {2} [11..12] -8. swap {2} [14..17] -9.
  -- Gaudi assigns all three B2 inputs at once. Bring the independent
  -- encryption draws before choose on the CPA side instead.
  stmt_swap{2} 7 -5
  stmt_swap{1} [9..11] -4
  -- EC: wp; call(_: true); ... rnd;call(_: true); auto; smt(duni_ll).
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd
  equiv_call (_ : True)
  stmt_wp; equiv_rnd{2}; stmt_wp; equiv_rnd; equiv_rnd{2}; stmt_wp
  equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; equiv_rnd{1}
  equiv_auto; ec_prep
  have hu := (is_lossless_iff_expected _).mp L.duni_ll
  have hs := (is_lossless_iff_expected _).mp L.dshort_ll
  have hr := (is_lossless_iff_expected _).mp duni_R_ll
  have hk : ∀ x, pk_decode (pk_encode x) = x := pk_encodeK
  grind

theorem hop2_right (mem : VariableAssignment) :
    Pr[ L.MLWE_H(B2(A)).main (true,true) @ &mem : §res ] =
    Pr[ PKE.CPA(MLWE_PKE_HASH2,A).main () @ &mem : §res ] := by
  -- EC: byequiv => //. proc; inline *. swap {1} 7 -5.
  byequiv
  equiv_proc; stmt_inline*
  stmt_swap{1} 7 -5
  stmt_swap{2} [9..10] -4
  -- EC: wp; call(_: true);wp;rnd;wp;rnd{1};rnd;wp;rnd{1};rnd{1};wp;rnd;
  -- EC: call(_: true); auto;smt(duni_ll dshort_ll).
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd
  equiv_call (_ : True)
  stmt_wp; equiv_rnd; stmt_wp; equiv_rnd{1}; equiv_rnd; stmt_wp
  equiv_rnd{1}; equiv_rnd{1}; equiv_rnd; equiv_rnd{2}
  equiv_auto; ec_prep
  have hs := (is_lossless_iff_expected _).mp L.dshort_ll
  have he := (is_lossless_iff_expected _).mp dshort_R_ll
  grind

end MLKEM.Security.Specification.MLWE_PKE_Hash
