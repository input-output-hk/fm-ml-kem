import MLKEM.Security.Specification.FO_UU.Online.OnlineGame

/-! FO_UU.ec 1445–1449 excludes the globals of the UU games and the TT
clone from the adversary's state. Keep the two sets separate so that
the single-oracle adapter can inherit each restriction independently.
The lists below use the same elaborator as Gaudi's `declare module`. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU

-- Reuse Gaudi's translation of a module exclusion list to global names.
scoped syntax "restrictions " "{" ("-" ident),* "}" : term

open Lean Elab Term in
elab_rules : term
  | `(restrictions { $[- $xs:ident],* }) => do
    elabTerm (← GaudisCrypt.DeclareModule.restrictionTerm xs) none

-- Globals of the two-oracle games.
scoped macro "uuState" : term =>
  `(restrictions {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m,
    -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD, -H1.bad, -H2.merr, -H2.invert, -H2.mtgt,
    -CountHx2.c_ht, -CountHx2.c_hu, -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd,
    -H2BOWMod.mf})

-- Globals of the TT clone.
scoped macro "ttState" : term =>
  `(restrictions {-T.RO.RO.m, -T.RO.FRO.m, -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc,
    -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco, -T.Gm.m, -T.Gm.r, -T.Gm.log,
    -T.Gm.bad_corr, -T.Hybrid0.Count.c, -T.Hybrid0.HybOrcl.l, -T.Hybrid0.HybOrcl.l0,
    -T.O_AdvOW.pk, -T.Base.OW_CPA.pk, -T.Base.OW_CPA.sk, -T.Base.OW_CPA.m, -T.Base.OW_CPA.m',
    -T.Base.OW_CPA.cc, -T.Orclb1.bad, -T.H_bad_.c, -T.Base.OWL_CPA.pk, -T.Base.OWL_CPA.sk,
    -T.Base.OWL_CPA.m, -T.Base.OWL_CPA.cc, -T.Base.OWL_CPA.l, -T.Base.OWvsIND.Bowl.m0,
    -T.Base.OWvsIND.Bowl.m1, -T.Base.OWvsIND.Bowl.pk, -T.Base.OWvsIND.Bowl.l,
    -T.Base.BOWp.m'', -T.CO1.pk, -T.CO1.sk, -T.CO1.counter, -T.CO1.i, -T.CO1.queried,
    -T.CO1.bad})

end MLKEM.Security.Specification.FO_UU
