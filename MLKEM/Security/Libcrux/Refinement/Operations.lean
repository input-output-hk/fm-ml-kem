import MLKEM.Security.Libcrux.Refinement.Queries

/-! Lift the extracted operations to the Gaudi game only after proving
success for every input and every oracle answer. The wire inverses cover
all buffers of the indicated lengths, including malformed keys. -/

namespace MLKEM.Security.Libcrux
open Specification
open Models.Gaudi Equivalence.Statements Models.Libcrux MLKEM.Equivalence MLKEM.Equivalence.Libcrux Aeneas Aeneas.Std WP
open Equivalence.Libcrux.Portable Equivalence.Libcrux.KeyGeneration Equivalence.Libcrux.Decapsulation
open Equivalence.Libcrux.Matrix (K)
open Equivalence.Libcrux.Encryption (sizes)
variable [p : Params]

noncomputable section

def runEnc (pk : PublicKey) (m : Seed) (kr : Reply) := do
  let query ← encInput pk m
  let out ← encapsWith (answer query kr) ((portable p).packEk pk) (packSeed m)
  .ok (unpackCt out.1, unpackSeed out.2)

def runDec (sk : SecretKey) (ct : Ciphertext) (kr : Reply) := do
  let query ← decInput sk ct
  let out ← decapsWith (answer query kr) ((portable p).packDk sk) ((portable p).packCt ct)
  .ok (unpackSeed out)

variable [Keccak]

theorem run_enc (h : HashAgreement) (t : MatrixTotal)
    (pk : PublicKey) (m : Seed) (kr : Reply) :
    runEnc pk m kr = .ok (source.encaps pk m kr) := by
  obtain ⟨ct,hc⟩ := encrypt_some t pk m kr.2
  rw [runEnc, enc_input h, bind_tc_ok,
    encaps_reply h pk m _ _ (answer_at (source.encQuery pk m) kr), split_join, hc]
  have inv : unpackCt ((portable p).packCt ct) = ct :=
    (Equiv.ofBijective _ (ctBijective (portable p))).symm_apply_apply _
  simp [source, rustResult, hc, inv]

theorem run_dec (h : HashAgreement) (t : MatrixTotal)
    (sk : SecretKey) (ct : Ciphertext) (kr : Reply) :
    runDec sk ct kr = .ok (source.decaps sk ct kr) := by
  obtain ⟨c,hc⟩ := encrypt_some t sk.2.1 (Models.Functional.KPKE.decrypt sk.1 ct) kr.2
  rw [runDec, dec_input, bind_tc_ok,
    decaps_reply h sk ct _ _ (answer_at (source.decQuery sk ct) kr), split_join, hc]
  simp [source, rustResult, hc]

/-- Discard the Result tag only with a proof that this call returned ok. -/
def success {α : Type} (r : Result α) (ok : ∃ v, r = .ok v) : α := Classical.choose ok

omit p [Keccak] in
theorem success_eq {α : Type} {r : Result α} {v : α} (e : r = .ok v) (ok : ∃ v, r = .ok v) :
    success r ok = v := Result.ok_injective ((Classical.choose_spec ok).symm.trans e)

def rust (h : HashAgreement) (t : MatrixTotal) : Operations where
  keygen d z := unpackPair (success ((portable p).keygen (packCoins d z))
    (by rw [rustToPure.keygen h, keygen_some t]; exact ⟨_,rfl⟩))
  validEk pk := success ((portable p).checkEk ((portable p).packEk pk)) ⟨_,validatePublicKey pk⟩
  validDk sk c := success ((portable p).checkDk ((portable p).packDk sk) ((portable p).packCt c))
    ⟨_,validatePrivateKey h.h sk c⟩
  encQuery pk m := success (encInput pk m) ⟨_,enc_input h pk m⟩
  decQuery sk c := success (decInput sk c) ⟨_,dec_input sk c⟩
  encaps pk m kr := success (runEnc pk m kr) ⟨_,run_enc h t pk m kr⟩
  decaps sk c kr := success (runDec sk c kr) ⟨_,run_dec h t sk c kr⟩

theorem rust_eq (h : HashAgreement) (t : MatrixTotal) : rust h t = source := by
  have kg (d z : Seed) : (portable p).keygen (packCoins d z) =
      .ok ((portable p).packPair (source.keygen d z)) := by
    rw [rustToPure.keygen h, keygen_some t]; rfl
  have inv (x : PublicKey × SecretKey) : unpackPair ((portable p).packPair x) = x :=
    (Equiv.ofBijective _ (pairBijective (portable p))).symm_apply_apply _
  unfold rust
  simp only [success_eq (kg _ _), inv, success_eq (validatePublicKey _),
    success_eq (validatePrivateKey h.h _ _), success_eq (enc_input h _ _),
    success_eq (dec_input _ _), success_eq (run_enc h t _ _ _), success_eq (run_dec h t _ _ _)]
  rfl

/-- Identical success probabilities for arbitrary initial memory and any
adaptive adversary, with no counting or losslessness premise. -/
theorem cca_win_eq (h : HashAgreement) (t : MatrixTotal) (A : Games.Adversary)
    (mem : GaudisCrypt.VariableAssignment) :
    Games.win (rust h t) A mem = Games.win source A mem := by
  rw [rust_eq]

theorem transfer (h : HashAgreement) (t : MatrixTotal) (A : Games.Adversary)
    (mem : GaudisCrypt.VariableAssignment) (bound : ℝ)
    (src : Games.advantage source A mem ≤ bound) :
    Games.advantage (rust h t) A mem ≤ bound := by
  rw [rust_eq]; exact src

end
end MLKEM.Security.Libcrux
