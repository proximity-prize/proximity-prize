import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Mrl_4
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Defs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24Mrl_6

open Koala6978.Jet4.Subcase2bPers24Defs

theorem minRatioL_b2_0 : (List.range 8).all (fun i => checkMinRatioOne 2 (0 + i)) = true := by decide +kernel
theorem minRatioL_b3_0 : (List.range 8).all (fun i => checkMinRatioOne 3 (0 + i)) = true := by decide +kernel
theorem minRatioL_b3_8 : (List.range 8).all (fun i => checkMinRatioOne 3 (8 + i)) = true := by decide +kernel

end Koala6978.Jet4.Subcase2bPers24Mrl_6
