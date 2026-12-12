import ProximityPrize.SubmissionLower.MasterBridge6977
import ProximityPrize.SubmissionLower.Band2371_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option autoImplicit false
set_option Elab.async false

/-!
# 69.77 closing from a low window (`A = 179,662`)

`ProtocolClaim 6977 174 553` from any proof of `Koala6977.Closing.LowWindow2370`, using the
restored `Band2371_Count` window `[2371, 2428]` and the existing `Band2429` / `Band2581` windows,
all at `A = 179,662`.
-/

namespace Koala6977.Closing6977

open ProximityPrize.Benchmark

theorem claim_of_low (hLow : Koala6977.Closing.LowWindow2370) :
    ProtocolClaim 6977 174 553 :=
  Koala6977.Closing.protocol_of_four_windows hLow
    (fun _ _ M Γ F lo hi => Koala6977.Band2371.count_window M Γ F lo hi)
    (fun _ _ M Γ F lo hi => Koala6978.Band2429.count_window M Γ F lo hi)
    (fun _ _ M Γ F lo hi => Koala6978.Band2581.count_window M Γ F lo hi)

end Koala6977.Closing6977
