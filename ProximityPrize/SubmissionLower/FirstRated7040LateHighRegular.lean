import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle000
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle001
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle002
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle003
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle004
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle005
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle006
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle007
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle008
import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularBundle009

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

theorem rated_book {d r h : Nat} (hh : 1 ≤ h) (hh1 : h ≤ 6)
    (hr0 : 2 * h ≤ r) (hr1 : r ≤ 14) (hd0 : r - h ≤ d) (hd1 : d ≤ 44)
    (hLive : lamStartExact d r 3101 3349 ≤ 6084920) (hReg : Regular d r h) : HasBook d r h := by
  match h, r with
  | 0, _ | _ + 7, _ | _, _ + 15 => omega
  | 1, 0 | 1, 1 => omega
  | 1, 2 => exact R2H1.choose d hd0 hd1 hLive hReg
  | 1, 3 => exact R3H1.choose d hd0 hd1 hLive hReg
  | 1, 4 => exact R4H1.choose d hd0 hd1 hLive hReg
  | 1, 5 => exact R5H1.choose d hd0 hd1 hLive hReg
  | 1, 6 => exact R6H1.choose d hd0 hd1 hLive hReg
  | 1, 7 => exact R7H1.choose d hd0 hd1 hLive hReg
  | 1, 8 => exact R8H1.choose d hd0 hd1 hLive hReg
  | 1, 9 => exact R9H1.choose d hd0 hd1 hLive hReg
  | 1, 10 => exact R10H1.choose d hd0 hd1 hLive hReg
  | 1, 11 => exact R11H1.choose d hd0 hd1 hLive hReg
  | 1, 12 => exact R12H1.choose d hd0 hd1 hLive hReg
  | 1, 13 => exact R13H1.choose d hd0 hd1 hLive hReg
  | 1, 14 => exact R14H1.choose d hd0 hd1 hLive hReg
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 => omega
  | 2, 4 => exact R4H2.choose d hd0 hd1 hLive hReg
  | 2, 5 => exact R5H2.choose d hd0 hd1 hLive hReg
  | 2, 6 => exact R6H2.choose d hd0 hd1 hLive hReg
  | 2, 7 => exact R7H2.choose d hd0 hd1 hLive hReg
  | 2, 8 => exact R8H2.choose d hd0 hd1 hLive hReg
  | 2, 9 => exact R9H2.choose d hd0 hd1 hLive hReg
  | 2, 10 => exact R10H2.choose d hd0 hd1 hLive hReg
  | 2, 11 => exact R11H2.choose d hd0 hd1 hLive hReg
  | 2, 12 => exact R12H2.choose d hd0 hd1 hLive hReg
  | 2, 13 => exact R13H2.choose d hd0 hd1 hLive hReg
  | 2, 14 => exact R14H2.choose d hd0 hd1 hLive hReg
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 => omega
  | 3, 6 => exact R6H3.choose d hd0 hd1 hLive hReg
  | 3, 7 => exact R7H3.choose d hd0 hd1 hLive hReg
  | 3, 8 => exact R8H3.choose d hd0 hd1 hLive hReg
  | 3, 9 => exact R9H3.choose d hd0 hd1 hLive hReg
  | 3, 10 => exact R10H3.choose d hd0 hd1 hLive hReg
  | 3, 11 => exact R11H3.choose d hd0 hd1 hLive hReg
  | 3, 12 => exact R12H3.choose d hd0 hd1 hLive hReg
  | 3, 13 => exact R13H3.choose d hd0 hd1 hLive hReg
  | 3, 14 => exact R14H3.choose d hd0 hd1 hLive hReg
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 => omega
  | 4, 8 => exact R8H4.choose d hd0 hd1 hLive hReg
  | 4, 9 => exact R9H4.choose d hd0 hd1 hLive hReg
  | 4, 10 => exact R10H4.choose d hd0 hd1 hLive hReg
  | 4, 11 => exact R11H4.choose d hd0 hd1 hLive hReg
  | 4, 12 => exact R12H4.choose d hd0 hd1 hLive hReg
  | 4, 13 => exact R13H4.choose d hd0 hd1 hLive hReg
  | 4, 14 => exact R14H4.choose d hd0 hd1 hLive hReg
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7 | 5, 8 | 5, 9 => omega
  | 5, 10 => exact R10H5.choose d hd0 hd1 hLive hReg
  | 5, 11 => exact R11H5.choose d hd0 hd1 hLive hReg
  | 5, 12 => exact R12H5.choose d hd0 hd1 hLive hReg
  | 5, 13 => exact R13H5.choose d hd0 hd1 hLive hReg
  | 5, 14 => exact R14H5.choose d hd0 hd1 hLive hReg
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11 => omega
  | 6, 12 => exact R12H6.choose d hd0 hd1 hLive hReg
  | 6, 13 => exact R13H6.choose d hd0 hd1 hLive hReg
  | 6, 14 => exact R14H6.choose d hd0 hd1 hLive hReg

end Koala7000.Anchor25QCert.LateHighRegular7040
