import MLKEM.Equivalence.Concrete
import MLKEM.Equivalence.Checked
import MLKEM.Equivalence.Coverage
import Lean.Util.CollectAxioms

/-! Reject new axioms in the public equivalence proofs during a normal build.
Check the seven extracted SHA-3 entry points separately as well. -/

namespace MLKEM.Equivalence
open Models.Libcrux.libcrux_sha3.portable

run_cmd do
  let allowed := #[
    ``propext, ``Classical.choice, ``Quot.sound,
    ``Aeneas.Std.core.fmt.Formatter]
  for decl in #[``KeccakState, ``sha256, ``sha512, ``shake256,
    ``incremental.shake128_init, ``incremental.shake128_absorb_final,
    ``incremental.shake128_squeeze_first_three_blocks,
    ``incremental.shake128_squeeze_next_block] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  for proof in #[``Libcrux.SHA3.keccakF_eq, ``Libcrux.SHA3.shake128_agreement, ``Libcrux.SHA3.hashAgreement,
      ``rustFIPS203, ``concreteAgreement, ``allVariants, ``checkedEncapsulate, ``checkedDecapsulate, ``noFailure,
      ``Equivalence.Statements.pairBijective] do
    for ax in ← Lean.collectAxioms proof do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {proof}"

end MLKEM.Equivalence
