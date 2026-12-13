import ProximityPrize.SubmissionLower.Rescue739Pure00
import ProximityPrize.SubmissionLower.Rescue739Pure02
import ProximityPrize.SubmissionLower.Rescue739Pure03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Subcase2bCore
open K1_13
open Low48BentSupport
open Low48Price

def bentGraph77 (g₀ : Shape) : Low48Price.BentCap := Low48BentSupport.graph g₀

def bentLift77 (k : ℕ) (g₀ : Shape) : Low48Price.BentCap := Low48BentSupport.lifted g₀ k

end Koala6978.Jet4.Subcase2bCore
