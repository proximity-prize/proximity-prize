import ProximityPrize.SubmissionLower.QuinticSpectrum
import ProximityPrize.SubmissionLower.QuinticPanel3N4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record3_12 : Docket :=
  ⟨parcel3_12, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned3_12 : record3_12.ok 3 12087628 b3_12 Interval.bill3 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction
