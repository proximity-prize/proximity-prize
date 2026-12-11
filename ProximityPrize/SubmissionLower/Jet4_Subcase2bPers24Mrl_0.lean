import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24Mrl_0

open Koala6978.Jet4.Subcase2bPers24Defs

theorem minRatioL_b0_0 : (List.range 8).all (fun i => checkMinRatioOne 0 (0 + i)) = true := by decide +kernel
theorem minRatioL_b0_8 : (List.range 8).all (fun i => checkMinRatioOne 0 (8 + i)) = true := by decide +kernel
theorem minRatioL_b0_16 : (List.range 8).all (fun i => checkMinRatioOne 0 (16 + i)) = true := by decide +kernel
theorem minRatioL_b0_24 : (List.range 8).all (fun i => checkMinRatioOne 0 (24 + i)) = true := by decide +kernel

end Koala6978.Jet4.Subcase2bPers24Mrl_0
