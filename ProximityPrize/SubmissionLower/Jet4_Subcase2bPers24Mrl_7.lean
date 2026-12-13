import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Mrl_5
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Defs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24Mrl_7

open Koala6978.Jet4.Subcase2bPers24Defs

theorem minRatioL_b3_16 : (List.range 8).all (fun i => checkMinRatioOne 3 (16 + i)) = true := by decide +kernel
theorem minRatioL_b3_24 : (List.range 8).all (fun i => checkMinRatioOne 3 (24 + i)) = true := by decide +kernel

end Koala6978.Jet4.Subcase2bPers24Mrl_7
