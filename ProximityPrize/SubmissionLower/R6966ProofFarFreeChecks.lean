import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
import ProximityPrize.SubmissionLower.R6960RescueGeometryBills

set_option Elab.async false

-- merged module R6966ProofFarSourceData
section Merged_R6966ProofFarSourceData

namespace Research6966.FarSourceData
open FarSourceArithmetic (Request)
open Lower6960

def free (i : Fin 17) : Request :=
  ⟨FreeSource.bank i, FreeSource.reserve i, (FreeSource.bank i).shape.J+1, 0, 0⟩

def helper (test : HelperSource.HelperTest) : Request :=
  ⟨HelperSource.helperBank, 10, test.slope, test.excess, test.seed⟩

def rescue (rect : Fin 4) (i : Fin 17) : Request :=
  ⟨RescueSource.bank rect i, RescueSource.reserve i, 1, RescueSource.excess rect, RescueSource.seed rect⟩

end Research6966.FarSourceData

end Merged_R6966ProofFarSourceData

-- merged module R6966ProofFarFreeChecks
section Merged_R6966ProofFarFreeChecks

namespace Research6966.FarSourceData
open FarSourceArithmetic (Checked value)
set_option maxRecDepth 20000
set_option maxHeartbeats 0

end Research6966.FarSourceData

end Merged_R6966ProofFarFreeChecks
