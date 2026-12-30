import ProximityPrize.SubmissionLower.QuinticSpectrum
import ProximityPrize.SubmissionLower.QuinticPanel4N0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record4_0 : Docket :=
  ⟨parcel4_0, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned4_0 : record4_0.ok 4 13706000 b4_0 Interval.bill4 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction
