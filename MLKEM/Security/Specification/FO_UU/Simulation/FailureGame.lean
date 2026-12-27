import MLKEM.Security.Specification.FO_UU.Simulation.SimulationGames
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationStart
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationHash
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationDecrypt
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

-- EC: include H2(H) [-get1]; proc get1 = H.get.
module H2B using (H : T.Hash) : KEMROMx2.Oracle_x2 {
  proc init () : Unit { return () };
  proc get1 = H.get;
  proc get2 = H2(H).get2;
}

module Counted using (H : KEMROMx2.Oracle_x2) : KEMROMx2.Oracle_x2 {
  proc init = CountInit.init;
  proc get1 = CountHx2(H).get1;
  proc get2 = CountHx2(H).get2;
}

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu}

/- FO_UU.ec 390–422. Expose the first incorrectly decrypted message
to the correctness game. -/
set_option maxHeartbeats 650000 in
module BUUC using (H : T.Hash) : (PKE.CORR_ADV (pkey := pkey)
    (skey := pkey × skey) (plaintext := plaintext)) {
  proc find (pk : pkey, sk : pkey × skey) : plaintext {
    var k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    H1.bad <- false;
    H2.merr <- none;
    H2.invert <- false;
    _ <- call J.RF.init ();
    _ <- call RO2.RO.init ();
    UU2.lD <- [];
    KEMROMx2.CCA.cstar <- none;
    KEMROMx2.CCA.sk <- ($sk, default);
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call UU2(H2B(H)).enc ($pk);
    KEMROMx2.CCA.cstar <- some ($ck0).1;
    _ <- call CountInit.init ();
    b' <- call A(Counted(H2B(H)), KEMROMx2.CCA.O(Counted(H2B(H)),UU2)).guess
      ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return oget $H2.merr
  };
}

end
end MLKEM.Security.Specification.FO_UU
