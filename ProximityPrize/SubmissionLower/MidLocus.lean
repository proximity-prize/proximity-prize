import ProximityPrize.SubmissionLower.TwinJetCase
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.JetDispatch
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
def RemainingJet(f:Family)(H:Form baseK):Prop:=
 H.totalDegree≤17∧Raw.index H≤7∧Clipped.endWeight H=2 ∧
 Widespread embedK f extK H

end Peak7114Low
end
