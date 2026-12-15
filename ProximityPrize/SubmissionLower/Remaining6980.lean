import ProximityPrize.SubmissionLower.Rise07
import ProximityPrize.SubmissionLower.ScalarList6980
import ProximityPrize.SubmissionLower.Port80_39

/-! Assemble the rank estimate and the scalar list with the two rectangles
for the terminal heights. The first three height counts are still premises. -/
set_option autoImplicit false
namespace Koala6980
open ProximityPrize.Benchmark Part03

theorem terminal_window:WindowBound 33600 33949 340913036209:=
  Part39.window

theorem claim_of_three_windows
    (low:WindowBound 1 2413 256030841261640056)
    (middle:WindowBound 2414 2733 263081042296594562)
    (upper:WindowBound 2734 33599 233309551063208219) :
    ProtocolClaim 6980 305 969:=
  Rise07.claim_of_paid Join01.scalar_list_bound (Rise07.four_fees low middle upper terminal_window) (by decide +kernel)

end Koala6980
