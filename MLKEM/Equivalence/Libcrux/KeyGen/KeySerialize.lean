import MLKEM.Equivalence.Libcrux.Noise.NoiseVector
import MLKEM.Equivalence.Libcrux.Codecs.Keys.Roundtrip

/-! Rust serializes either sign of a representative by adding q to
negative lanes. The two K-PKE outputs use the same coefficient layout. -/

namespace MLKEM.Equivalence.Libcrux.KeyGeneration
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing
open Matrix (K rankEq)

def Representative (f : Poly) (x : RE) : Prop :=
  Filled (fun j => Lanes (fun k a =>
    a.val + correction a = ↑(f.getD (16*j+k) 0).val)) 16 x.coefficients.val

variable [p : Params]

abbrev Encodable := Noise.VecRep Representative

theorem writable (v : PolyVec) (x : KeyGeneration.Rings) (h : Encodable v x) :
    Filled (SignedRing (encode12Vec v)) kvec x.val := by
  intro i hi hx
  let idx : Fin K.val := ⟨i, by rw [rankEq]; exact hi⟩
  have good : Representative v[i] x.val[i] := h idx
  intro j hj hj' k hk
  unfold Signed
  rw [show 16*(16*i+j)+k = 256*i+(16*j+k) by omega, digitIndex _ _ _ hi (by omega)]
  have he := good j hj hj' k hk
  dsimp only at he
  rw [Packing.getD _ _ (by omega)] at he
  exact he

theorem serialize : SerializeSpec Encodable Encodable := by
  intro rho a s x t y sx ty
  obtain ⟨pk, ret, hp⟩ := spec_imp_exists (writeSignedKey (encode12Vec t) K (portable p).ekSize
    rankEq (portable p).ekLength.symm y (writable t y ty) (packSeed rho).to_slice (by scalar_tac))
  rw [roundtrip] at hp
  have key : pk = ((portable p).packEk (encode12Vec t, rho)).value := by
    apply Aeneas.Std.Array.ext
    rw [hp]
    simp [Equivalence.Statements.Portable.packEk, publicBytes, pack, packSeed, Array.val_to_slice, Array.from_val]
  let init := Array.repeat (config p).privateSize 0#u8
  have len : init.to_slice.val.length = 384*kvec := by
    rw [Array.val_to_slice]
    exact init.property.trans (config p).size.symm
  obtain ⟨buf, eq, hl, ok⟩ := spec_imp_exists (writeSignedVec (encode12Vec s) K rankEq x
    (writable s x sx) init.to_slice len)
  have out := writtenBytes _ _ hl ok
  rw [roundtrip] at out
  have sec : init.from_slice buf = pack (encode12Vec s) (config p).size := by
    rw [Array.from_slice, dif_pos (hl.trans (config p).size)]
    apply Aeneas.Std.Array.ext
    simpa only [pack, Array.from_val] using out
  unfold ind_cpa.serialize_unpacked_secret_key
  simp only [lift, bind_ok, ret, key]
  change (ind_cpa.serialize_vector ops x init.to_slice >>= fun z =>
    Result.ok (init.from_slice z, ((portable p).packEk (encode12Vec t, rho)).value)) = _
  rw [eq, bind_tc_ok, sec]

theorem canSerialize {R T : Relation}
    (secret : ∀ s x, R s x → Encodable s x)
    (pubKey : ∀ t y, T t y → Encodable t y) : SerializeSpec R T :=
  fun rho a s x t y sx ty => serialize rho a s x t y (secret s x sx) (pubKey t y ty)

theorem keygenFromArithmetic [Keccak] {B R : Noise.PolyRel}
    (cbd : Noise.CBD B) (forward : Noise.Forward B R)
    (bounded : ∀ f a, R f a → Representative f a)
    (mul : ComputeSpec (Noise.VecRep R) Encodable) : Keygen :=
  Noise.keygen cbd forward mul (canSerialize
    (fun _ _ h j => bounded _ _ (h j)) (fun _ _ h => h))

end MLKEM.Equivalence.Libcrux.KeyGeneration
