import ProximityPrize.SubmissionLower.Left2276Table1
import ProximityPrize.SubmissionLower.Left2276Table2
import ProximityPrize.SubmissionLower.Left2276Table3
import ProximityPrize.SubmissionLower.Left2276Table4
import ProximityPrize.SubmissionLower.Left2276Table5
import ProximityPrize.SubmissionLower.Left2276Table6
import ProximityPrize.SubmissionLower.Left2276Table7
import ProximityPrize.SubmissionLower.Left2276Table8
import ProximityPrize.SubmissionLower.Left2276Table9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace Koala6974.Left2276Table

open Koala6974.Left2276Alloc (PointTable2276)

theorem pointTable_2276 : PointTable2276 := by
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact Koala6974.Left2276Table1.band_0_ok
  | 1, _ => exact Koala6974.Left2276Table3.band_1_ok
  | 2, _ => exact Koala6974.Left2276Table2.band_2_ok
  | 3, _ => exact Koala6974.Left2276Table4.band_3_ok
  | 4, _ => exact Koala6974.Left2276Table5.band_4_ok
  | 5, _ => exact Koala6974.Left2276Table6.band_5_ok
  | 6, _ => exact Koala6974.Left2276Table7.band_6_ok
  | 7, _ => exact Koala6974.Left2276Table8.band_7_ok
  | 8, _ => exact Koala6974.Left2276Table9.band_8_ok
  | 9, _ => exact Koala6974.Left2276Table7.band_9_ok
  | 10, _ => exact Koala6974.Left2276Table9.band_10_ok
  | 11, _ => exact Koala6974.Left2276Table8.band_11_ok
  | 12, _ => exact Koala6974.Left2276Table4.band_12_ok
  | 13, _ => exact Koala6974.Left2276Table5.band_13_ok
  | 14, _ => exact Koala6974.Left2276Table6.band_14_ok
  | 15, _ => exact Koala6974.Left2276Table9.band_15_ok
  | 16, _ => exact Koala6974.Left2276Table3.band_16_ok
  | 17, _ => exact Koala6974.Left2276Table8.band_17_ok
  | 18, _ => exact Koala6974.Left2276Table6.band_18_ok
  | 19, _ => exact Koala6974.Left2276Table9.band_19_ok
  | 20, _ => exact Koala6974.Left2276Table7.band_20_ok
  | 21, _ => exact Koala6974.Left2276Table8.band_21_ok
  | 22, _ => exact Koala6974.Left2276Table2.band_22_ok
  | 23, _ => exact Koala6974.Left2276Table4.band_23_ok
  | 24, _ => exact Koala6974.Left2276Table6.band_24_ok
  | 25, _ => exact Koala6974.Left2276Table9.band_25_ok
  | 26, _ => exact Koala6974.Left2276Table7.band_26_ok
  | 27, _ => exact Koala6974.Left2276Table5.band_27_ok
  | 28, _ => exact Koala6974.Left2276Table8.band_28_ok
  | 29, _ => exact Koala6974.Left2276Table3.band_29_ok
  | 30, _ => exact Koala6974.Left2276Table6.band_30_ok
  | 31, _ => exact Koala6974.Left2276Table4.band_31_ok
  | 32, _ => exact Koala6974.Left2276Table7.band_32_ok
  | 33, _ => exact Koala6974.Left2276Table5.band_33_ok
  | 34, _ => exact Koala6974.Left2276Table8.band_34_ok
  | 35, _ => exact Koala6974.Left2276Table3.band_35_ok
  | 36, _ => exact Koala6974.Left2276Table2.band_36_ok
  | 37, _ => exact Koala6974.Left2276Table6.band_37_ok
  | 38, _ => exact Koala6974.Left2276Table4.band_38_ok
  | 39, _ => exact Koala6974.Left2276Table7.band_39_ok
  | 40, _ => exact Koala6974.Left2276Table2.band_40_ok
  | 41, _ => exact Koala6974.Left2276Table6.band_41_ok
  | 42, _ => exact Koala6974.Left2276Table5.band_42_ok
  | 43, _ => exact Koala6974.Left2276Table4.band_43_ok
  | 44, _ => exact Koala6974.Left2276Table7.band_44_ok
  | 45, _ => exact Koala6974.Left2276Table2.band_45_ok
  | 46, _ => exact Koala6974.Left2276Table5.band_46_ok
  | 47, _ => exact Koala6974.Left2276Table3.band_47_ok
  | 48, _ => exact Koala6974.Left2276Table2.band_48_ok
  | 49, _ => exact Koala6974.Left2276Table9.band_49_ok
  | 50, _ => exact Koala6974.Left2276Table9.band_50_ok
  | 51, _ => exact Koala6974.Left2276Table8.band_51_ok
  | 52, _ => exact Koala6974.Left2276Table3.band_52_ok
  | 53, _ => exact Koala6974.Left2276Table9.band_53_ok
  | 54, _ => exact Koala6974.Left2276Table7.band_54_ok
  | n + 55, hk => exact absurd hk (by omega)

end Koala6974.Left2276Table
