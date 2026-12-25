-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart183
import ProximityPrize.SubmissionLower.LegacyPart220
import ProximityPrize.SubmissionLower.LegacyPart240

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6966ProofFarSourceData
namespace Research6966.FarSourceData
open FarSourceArithmetic (Request)
open Lower6960
def helper (test : HelperSource.HelperTest) : Request :=
  ⟨HelperSource.helperBank, 10, test.slope, test.excess, test.seed⟩
end Research6966.FarSourceData
end Merged_R6966ProofFarSourceData
end
