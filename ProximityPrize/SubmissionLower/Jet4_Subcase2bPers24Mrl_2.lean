import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Mrl_0
import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Defs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24Mrl_2

open Koala6978.Jet4.Subcase2bPers24Defs

theorem minRatioL_b1_16 : (List.range 4).all (fun i => checkMinRatioOne 1 (16 + i)) = true := by decide +kernel

end Koala6978.Jet4.Subcase2bPers24Mrl_2
