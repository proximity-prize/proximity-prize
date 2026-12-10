import ProximityPrize.SubmissionLower.Closing6974Middle
import ProximityPrize.SubmissionLower.LeftBank_2256_2276
import ProximityPrize.SubmissionLower.Band74M_Unified

set_option autoImplicit false
set_option Elab.async false

/-!
# Complete `69.74`b Lower-Bound Solution (`ProtocolClaim 6974 251 798`)

Seals all `33,833 / 33,833` overhead heights (`A = 179,691`, `H = 33,833`) over `KoalaBear.Ext6`:
- Nonpositive overhead `<= 0`: `ScalarList6974` (`(74, 101, 30, 15)` zero-receipt) + `RankStep6974`,
- Low window `[1, 2255]`: `Low6974Below2255` (`low_window_2255`),
- Left-bank bridge `[2256, 2276]`: `LeftBank_2256_2276` (`leftBank_2256_2276_cover`, dual-bank
  `B = 4,024` + `B = 12,072`, `ExactPeelRankD3`),
- Middle bridge band `[2277, 2290]`: `Band74M_Unified` (`band74M_window`, dual Order2Small),
- Upper transition band `[2291, 2645]`: `Band74U_Unified` (`band74U_window`, `ExactPeelRankD2`),
- Far window `[2646, 33833]`: `Far6974Geometry` (`far_window_33833`).
-/

namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 6974 251 798 :=
  Koala6974.Closing.protocol_of_band74_covers
    (Koala6974.Closing.bandCover_split 2256 2277 2290
      Koala6974.Closing.leftBank_2256_2276_cover
      (Koala6974.Closing.bandCover_of_window 2277 2290 Koala6974.Closing.band74M_window))
    (Koala6974.Closing.bandCover_of_window 2291 2645 Koala6974.Closing.band74U_window)

end ProximityPrize.Benchmark
