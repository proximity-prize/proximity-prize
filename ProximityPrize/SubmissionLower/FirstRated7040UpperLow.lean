import ProximityPrize.SubmissionLower.FirstRated7040UpperLowBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowBundle003

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

theorem rated_book {d r h : Nat} (hh : 1 ≤ h) (hh1 : h ≤ 4)
    (hr0 : 2 * h ≤ r) (hr1 : r ≤ 10) (hd0 : r - h ≤ d) (hd1 : d ≤ 33)
    (hLive : lamStartExact d r 1481 2030 ≤ 4434613) : HasBook d r h := by
  match h, r with
  | 0, _ | _ + 5, _ | _, _ + 11 => omega
  | 1, 0 | 1, 1 => omega
  | 1, 2 => exact R2H1.choose d hd0 hd1 hLive
  | 1, 3 => exact R3H1.choose d hd0 hd1 hLive
  | 1, 4 => exact R4H1.choose d hd0 hd1 hLive
  | 1, 5 => exact R5H1.choose d hd0 hd1 hLive
  | 1, 6 => exact R6H1.choose d hd0 hd1 hLive
  | 1, 7 => exact R7H1.choose d hd0 hd1 hLive
  | 1, 8 => exact R8H1.choose d hd0 hd1 hLive
  | 1, 9 => exact R9H1.choose d hd0 hd1 hLive
  | 1, 10 => exact R10H1.choose d hd0 hd1 hLive
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 => omega
  | 2, 4 => exact R4H2.choose d hd0 hd1 hLive
  | 2, 5 => exact R5H2.choose d hd0 hd1 hLive
  | 2, 6 => exact R6H2.choose d hd0 hd1 hLive
  | 2, 7 => exact R7H2.choose d hd0 hd1 hLive
  | 2, 8 => exact R8H2.choose d hd0 hd1 hLive
  | 2, 9 => exact R9H2.choose d hd0 hd1 hLive
  | 2, 10 => exact R10H2.choose d hd0 hd1 hLive
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 => omega
  | 3, 6 => exact R6H3.choose d hd0 hd1 hLive
  | 3, 7 => exact R7H3.choose d hd0 hd1 hLive
  | 3, 8 => exact R8H3.choose d hd0 hd1 hLive
  | 3, 9 => exact R9H3.choose d hd0 hd1 hLive
  | 3, 10 => exact R10H3.choose d hd0 hd1 hLive
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 => omega
  | 4, 8 => exact R8H4.choose d hd0 hd1 hLive
  | 4, 9 => exact R9H4.choose d hd0 hd1 hLive
  | 4, 10 => exact R10H4.choose d hd0 hd1 hLive

end Koala7000.Anchor25QCert.UpperLow7040
