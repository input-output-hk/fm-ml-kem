import Zswap.Security.Specification.FO_UU.Inversion.InversionGame
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext key K : Type}
  [DecidableEq plaintext] (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))


/-! FO_UU.ec 1090–1148. Describe the filtered set pointwise.
Until a correctness failure it is empty or the singleton target. -/

def seen (t : plaintext) (pk : pkey) (c : ciphertext) (f : plaintext → randomness)
    (ro : FMap plaintext key) (inv : Bool) : Prop :=
  ∀ m, m ∈ candidates pk c f ro ↔ m = t ∧ inv = true

variable {t : plaintext} {pk : pkey} {c : ciphertext} {f : plaintext → randomness}
    {ro : FMap plaintext key} {inv : Bool}

omit [DecidableEq plaintext] in
theorem seen_empty (t : plaintext) (pk : pkey) (c : ciphertext) (f : plaintext → randomness) :
    seen t pk c f FMap.empty false := by
  simp [seen, candidates]

theorem seen_update (h : seen t pk c f ro inv) (sk : skey)
    (hc : enc (f t) pk t = c) (hd : dec sk c = some t)
    (m : plaintext) (hm : dec sk (enc (f m) pk m) = some m) (k : key) :
    seen t pk c f (if ¬FMap.dom ro m then FMap.set ro m k else ro)
      (if m = t then true else inv) := by
  simp only [seen, candidates, Finset.mem_filter, FMap.mem_fdom] at h ⊢
  intro x
  have := h x
  split
  · simp only [FMap.mem_set]; grind
  · grind

omit [DecidableEq plaintext] in
theorem seen_unique [Inhabited plaintext] (h : seen t pk c f ro inv) :
    uniqueQuery pk c f ro = some t ↔ inv = true := by
  cases inv
  · have hs : candidates pk c f ro = ∅ := by ext m; simp [h m]
    simp [uniqueQuery, hs]
  · have hs : candidates pk c f ro = {t} := by ext m; simp [h m]
    simp [uniqueQuery, hs]

end Zswap.Security.Specification.FO_UU
