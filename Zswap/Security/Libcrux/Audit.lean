import Zswap.Security.Libcrux.RustSecurity
import Zswap.Security.Libcrux.Refinement.Replay
import Zswap.Security.Libcrux.Refinement.Bridges
import Zswap.Security.Libcrux.Correctness
import Lean.Util.CollectAxioms

/-! Check the deterministic bridges and the generic and FIPS 202
security transfer corollaries. -/

namespace Zswap.Security.Libcrux

run_cmd do
  let core := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``kg_bridge, ``enc_bridge, ``dec_bridge] do
    for ax in ← Lean.collectAxioms decl do
      unless core.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  let allowed := core ++ #[``Aeneas.Std.core.fmt.Formatter]
  for decl in #[``portable_encaps, ``portable_decaps, ``replay_encaps, ``replay_decaps,
      ``run_enc, ``run_dec, ``rust_eq, ``scheme_eq, ``cca_win_eq, ``transfer,
      ``transfer_secure, ``libcrux768_of_spec, ``libcrux1024_of_spec,
      ``libcrux768_secure, ``libcrux1024_secure,
      ``correctness_transfer, ``Concrete.libcrux768_correctness, ``Concrete.libcrux1024_correctness,
      ``Concrete.libcrux768_secure, ``Concrete.libcrux1024_secure,
      ``rust_cca_probability_eq,
      ``Concrete.libcrux768_secure_expanded, ``Concrete.libcrux768_compact,
      ``Concrete.libcrux1024_secure_expanded, ``Concrete.libcrux1024_compact] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end Zswap.Security.Libcrux
