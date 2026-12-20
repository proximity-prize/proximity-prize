import ProximityPrize.SubmissionLower.FirstRated7040MidLowBundle000
import ProximityPrize.SubmissionLower.FirstRated7040MidLowBundle001

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.MidLow7040

theorem rated_book {d r h : Nat} (hh : 1 ≤ h) (hh1 : h ≤ 3)
    (hr0 : 2 * h ≤ r) (hr1 : r ≤ 8) (hd0 : r - h ≤ d) (hd1 : d ≤ 25)
    (hLive : lamStartExact d r 876 1480 ≤ 3309790) : HasBook d r h := by
  match h, r with
  | 0, _ | _ + 4, _ | _, _ + 9 => omega
  | 1, 0 | 1, 1 => omega
  | 1, 2 => exact R2H1.choose d hd0 hd1 hLive
  | 1, 3 => exact R3H1.choose d hd0 hd1 hLive
  | 1, 4 => exact R4H1.choose d hd0 hd1 hLive
  | 1, 5 => exact R5H1.choose d hd0 hd1 hLive
  | 1, 6 => exact R6H1.choose d hd0 hd1 hLive
  | 1, 7 => exact R7H1.choose d hd0 hd1 hLive
  | 1, 8 => exact R8H1.choose d hd0 hd1 hLive
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 => omega
  | 2, 4 => exact R4H2.choose d hd0 hd1 hLive
  | 2, 5 => exact R5H2.choose d hd0 hd1 hLive
  | 2, 6 => exact R6H2.choose d hd0 hd1 hLive
  | 2, 7 => exact R7H2.choose d hd0 hd1 hLive
  | 2, 8 => exact R8H2.choose d hd0 hd1 hLive
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 => omega
  | 3, 6 => exact R6H3.choose d hd0 hd1 hLive
  | 3, 7 => exact R7H3.choose d hd0 hd1 hLive
  | 3, 8 => exact R8H3.choose d hd0 hd1 hLive

end Koala7000.Anchor25QCert.MidLow7040
