import MLKEM.Equivalence.Checked
import MLKEM.Equivalence.Coverage

/-! The two extracted ind_cca functions already take a hash dictionary.
Replace just G during encapsulation and decapsulation. The exported
functions are recovered definitionally with the portable G. -/

namespace MLKEM.Security.Libcrux
open Models.Gaudi Equivalence.Statements Models.Libcrux MLKEM.Equivalence MLKEM.Equivalence.Libcrux Aeneas Aeneas.Std WP
open Equivalence.Libcrux.Portable Equivalence.Libcrux.KeyGeneration Equivalence.Libcrux.Decapsulation
open Equivalence.Libcrux.Matrix (K)
open Equivalence.Libcrux.Encryption (sizes)
variable [p : Params]

abbrev DigestFn := Equivalence.Statements.ByteSlice → Result (Equivalence.Statements.Buffer 64#usize)

noncomputable def withG (g : DigestFn) (k : Usize) :=
  { hasher k with G := g }

noncomputable def encapsWith (g : DigestFn)
    (pk : types.MlKemPublicKey (portable p).ekSize) (m : Equivalence.Statements.Buffer 32#usize) := do
  let result ← ind_cca.encapsulate (portable p).ctSize (config p).privateSize
    sizes.c1 sizes.c2 sizes.u sizes.v sizes.block (config p).eta (config p).randomSize
    2#usize 128#usize ops (withG g K) scheme pk m
  let _ ← Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize m
  .ok result

noncomputable def decapsWith (g : DigestFn)
    (sk : types.MlKemPrivateKey (portable p).dkSize) (ct : types.MlKemCiphertext (portable p).ctSize) :=
  ind_cca.decapsulate (config p).privateSize (portable p).ekSize (config p).privateSize
    sizes.c1 sizes.c2 sizes.u sizes.v sizes.block (config p).eta (config p).randomSize
    2#usize 128#usize inputSize ops (withG g K) scheme sk ct

theorem portable_encaps (pk : types.MlKemPublicKey (portable p).ekSize) (m : Equivalence.Statements.Buffer 32#usize) :
    encapsWith (hasher K).G pk m = (portable p).encaps pk m := by
  rcases p with ⟨_ | _ | _⟩ <;> rfl

theorem portable_decaps (sk : types.MlKemPrivateKey (portable p).dkSize)
    (ct : types.MlKemCiphertext (portable p).ctSize) :
    decapsWith (hasher K).G sk ct = (portable p).decaps sk ct := by
  rcases p with ⟨_ | _ | _⟩ <;> rfl

theorem encrypt_unchanged (g : DigestFn) :
    ind_cpa.encrypt (portable p).ctSize (config p).privateSize
      sizes.c1 sizes.c2 sizes.u sizes.v sizes.block (config p).eta (config p).randomSize
      2#usize 128#usize ops (withG g K) = Encryption.encrypt := by rfl

omit p in
theorem split_join (x y : Seed) : split64 (x ++ y) = (x,y) := by
  apply Prod.ext <;> apply Vector.ext <;> intro i hi <;>
    simp only [split64, Vector.getElem_ofFn] <;>
    rw [Packing.getD _ _ (by omega), Vector.getElem_append] <;>
    split <;> first | rfl | omega | simp

end MLKEM.Security.Libcrux
