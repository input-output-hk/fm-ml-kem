import Zswap.Equivalence.Libcrux.Arithmetic
import Zswap.Equivalence.Libcrux.NTT.Forward.WideLayers
import Zswap.Equivalence.Libcrux.NTT.Forward.InnerLayers

/-! The complete extracted forward transform on binomial samples.
The proof is independent of the ML-KEM rank and all hash functions. -/

namespace Zswap.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable


theorem sampled (f : Poly) (x : RE) (hx : Binomial.Centered 3 f x) :
    ntt.ntt_binomially_sampled_ring_element ops x
      ⦃ r => Binomial.Centered 1664 (Models.Gaudi.ntt f) r ⦄ := by
  obtain ⟨g2, g3, g4, g5, g6, a, b, c, d, e, l⟩ :=
    (schedule f (Models.Gaudi.ntt f)).mpr rfl
  unfold ntt.ntt_binomially_sampled_ring_element
  step with layer7 f x hx as ⟨x1, h1⟩
  step with layer6 a (by decide) 1#usize (by decide) x1 h1 11207#usize as ⟨z2, x2, hz2, h2⟩
  step as ⟨i, _⟩
  step with layer5 b (by decide) z2 hz2 x2 h2 i as ⟨z3, x3, hz3, h3⟩
  step
  step as ⟨j, _⟩
  step with layer4 c (by decide) z3 hz3 x3 h3 j as ⟨z4, x4, hz4, h4⟩
  step
  step as ⟨k, _⟩
  step with layer3 d (by decide) z4 hz4 x4 h4 k as ⟨z5, x5, hz5, h5⟩
  step
  step as ⟨p, _⟩
  step with layer2 e (by decide) z5 hz5 x5 h5 p as ⟨z6, x6, hz6, h6⟩
  step
  step as ⟨q, _⟩
  step with layer1 l (by decide) z6 hz6 x6 h6 q as ⟨_, x7, _, h7⟩
  have final : Binomial.Centered 31625 (Models.Gaudi.ntt f) x7 := by
    intro i hi le j hj
    obtain ⟨lo, up, eq⟩ := h7 i hi le j hj
    exact ⟨by omega, by omega, eq⟩
  exact Reduction.reduce _ _ final

variable [Params]

theorem forward : Noise.Forward (Binomial.Centered eta1) (Binomial.Centered 1664) := by
  intro f x hx
  have sm : eta1 ≤ 3 := by unfold eta1; split <;> decide
  apply spec_imp_exists
  apply sampled
  intro i hi le j hj
  obtain ⟨hl, hu, eq⟩ := hx i hi le j hj
  exact ⟨by omega, by omega, eq⟩

abbrev ProductSpec := KeyGeneration.ComputeSpec (Noise.VecRep (Binomial.Centered 1664))
  KeyGeneration.Encodable

theorem sufficesForKeygen [Keccak] (mul : ProductSpec) : Keygen :=
  KeyGeneration.keygenFromArithmetic Binomial.cbd forward
    (fun _ _ h => Reduction.serializable h) mul

omit [Params] in
theorem sufficesForAll (mul : ∀ [Params], ProductSpec)
    (enc : ∀ [Params] [Keccak], Encryption.CoreSpec)
    (dec : ∀ [Params], Decapsulation.UnpackedSpec) : AllVariants := by
  apply allFromArithmetic
  intro p h
  exact ⟨Binomial.Centered 1664, forward, fun _ _ b => Reduction.serializable b,
    @mul p, @enc p h, @dec p⟩

end Zswap.Equivalence.Libcrux.Transform
