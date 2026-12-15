import Zswap.Security.Specification.FO_UU.Inversion.InversionGame
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext key K : Type}
  [DecidableEq plaintext] (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))



def countedMatches (pk : pkey) (c : ciphertext) (f : plaintext → randomness)
    (ro : FMap plaintext key) (n : ℤ) (mf : Option plaintext) : Prop :=
  n = ((candidates pk c f ro).card : ℤ) ∧ (n = 1 → ∃ m ∈ candidates pk c f ro, mf = some m)

variable {pk : pkey} {c : ciphertext} {f : plaintext → randomness}
    {ro : FMap plaintext key} {n : ℤ} {mf : Option plaintext}

omit [DecidableEq plaintext] in
theorem counted_empty (pk : pkey) (c : ciphertext) (f : plaintext → randomness) :
    countedMatches pk c f FMap.empty 0 none := by simp [countedMatches, candidates]

omit [DecidableEq plaintext] in
theorem counted_unique [Inhabited plaintext] (h : countedMatches pk c f ro n mf) :
    uniqueQuery pk c f ro = if n = 1 then mf else none := by
  obtain ⟨rfl,h⟩ := h
  by_cases hc : (candidates pk c f ro).card = 1
  · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc
    simp [hm] at h
    simp [uniqueQuery, hm, h]
  · simp [uniqueQuery,hc]

theorem counted_step (h : countedMatches pk c f ro n mf) (m : plaintext)
    (hm : ¬ FMap.dom ro m) (k : key) :
    countedMatches pk c f (FMap.set ro m k)
      (n + if enc (f m) pk m = c then 1 else 0)
      (if enc (f m) pk m = c then some m else mf) := by
  by_cases hc : enc (f m) pk m = c
  · have hs : candidates pk c f (FMap.set ro m k) = insert m (candidates pk c f ro) := by
      ext x
      simp only [candidates, Finset.mem_filter, FMap.mem_fdom, FMap.mem_set, Finset.mem_insert]
      grind
    have hn : m ∉ candidates pk c f ro := by simp only [candidates, Finset.mem_filter, FMap.mem_fdom]; grind
    simp [countedMatches, hs, hc, h.1, Finset.card_insert_of_notMem hn]
  · have hs : candidates pk c f (FMap.set ro m k) = candidates pk c f ro := by
      ext x
      simp only [candidates, Finset.mem_filter, FMap.mem_fdom, FMap.mem_set]
      grind
    simpa [countedMatches, hs, hc] using h

end Zswap.Security.Specification.FO_UU
