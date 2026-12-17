import ProximityPrize.SubmissionLower.Low93Window
import ProximityPrize.SubmissionLower.FarWindow93
import ProximityPrize.SubmissionLower.Link08Window

set_option autoImplicit false

namespace Koala6993.Closing
open ProximityPrize.Benchmark

theorem joined93
    (middle : Window 2412 2669 (windowBudget Protocol.markCap 2412)) :
    ProtocolClaim 6993 151 479 := by
  refine assembled_of_front_and_windows front Koala6993.LowWindow.low middle ?_ far93
  intro u D M Γ F lo hi
  exact (Koala6980.Link08.continuation u D M Γ F lo hi).trans (by decide)

#print axioms joined93
end Koala6993.Closing
