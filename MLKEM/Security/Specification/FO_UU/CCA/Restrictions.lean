import MLKEM.Security.Specification.FO_UU.Online.OnlineGame
import MLKEM.Security.Specification.FO_UU.Inversion.InversionAdversary

/-! FO_UU.ec 1445–1449. Both the adversary and the additional
oracle exclusions must avoid the UU games and the TT clone. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

noncomputable abbrev uuState : Finset VariableName := by
  ec_region inversionVars, H2BOWMod.crd, H2BOWMod.mf

noncomputable abbrev ttState : Finset VariableName := T.tightVars

noncomputable abbrev countState : Finset VariableName :=
  uuState ∪ (by
    ec_region T.CO1.pk, T.CO1.sk, T.CO1.i, T.CO1.bad, T.CO1.queried, T.CO1.counter,
      T.CountO.c_h, T.CountO.c_cvo, T.CountO.c_pco)

noncomputable abbrev corrState : Finset VariableName := by
  ec_region countState, T.RO.RO.m, T.RO.FRO.m

end MLKEM.Security.Specification.FO_UU
