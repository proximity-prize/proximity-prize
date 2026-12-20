import ProximityPrize.SubmissionLower.MiddleCachedShape1
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape30
import ProximityPrize.SubmissionLower.MiddleCachedShape31
import ProximityPrize.SubmissionLower.MiddleCachedShape45
import ProximityPrize.SubmissionLower.MiddleCachedShape55
import ProximityPrize.SubmissionLower.MiddleCachedShape61
import ProximityPrize.SubmissionLower.MiddleCachedShape72
import ProximityPrize.SubmissionLower.MiddleCachedShape75
import ProximityPrize.SubmissionLower.MiddleCachedShape8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 3023 3055 1 ⟨172,234,75,75,35,3,237460⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row1 : rowCheck 3023 3055 1 ⟨172,234,75,75,35,3,237460⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row2 : rowCheck 3023 3055 1 ⟨172,234,75,75,35,3,237460⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row3 : rowCheck 3023 3055 1 ⟨172,234,75,75,35,3,237460⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row4 : rowCheck 3023 3055 1 ⟨172,234,75,75,35,3,237460⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row5 : rowCheck 3023 3055 1 ⟨172,234,75,75,35,3,237460⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row6 : rowCheck 3023 3055 1 ⟨202,275,88,88,41,5,30388⟩ = true :=
  rowCheck_of_vals shapeStats275_88_88_41 shapeRank202_275_88_88_41 shapeUG275_88_88_41_5 (by decide +kernel)

private theorem row7 : rowCheck 3023 3055 1 ⟨229,310,102,99,48,7,1388390⟩ = true :=
  rowCheck_of_vals shapeStats310_102_99_48 shapeRank229_310_102_99_48 shapeUG310_102_99_48_7 (by decide +kernel)

private theorem row8 : rowCheck 3023 3055 1 ⟨266,362,117,117,54,10,540621⟩ = true :=
  rowCheck_of_vals shapeStats362_117_117_54 shapeRank266_362_117_117_54 shapeUG362_117_117_54_10 (by decide +kernel)

private theorem row9 : rowCheck 3023 3055 1 ⟨254,346,113,113,53,4,1270⟩ = true :=
  rowCheck_of_vals shapeStats346_113_113_53 shapeRank254_346_113_113_53 shapeUG346_113_113_53_4 (by decide +kernel)

private theorem row10 : rowCheck 3023 3055 2 ⟨43,58,18,18,8,1,67⟩ = true :=
  rowCheck_of_vals shapeStats58_18_18_8 shapeRank43_58_18_18_8 shapeUG58_18_18_8_1 (by decide +kernel)

private theorem row11 : rowCheck 3023 3055 2 ⟨56,76,24,24,11,1,59⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

theorem win14_skewI : skewCheck win14.lo win14.hi 25000 win14.mI win14.skI = true :=
  skewCheck_of_vals shapeStats203_64_64_27 shapeRank149_203_64_64_27 shapeUG203_64_64_27_13 shapeUG203_64_64_27_46 (by decide +kernel)

theorem win14_skewT : skewCheck win14.lo win14.hi 25000 win14.mT win14.skT = true :=
  skewCheck_of_vals shapeStats119_36_36_14 shapeRank87_119_36_36_14 shapeUG119_36_36_14_14 shapeUG119_36_36_14_13 (by decide +kernel)

theorem win14_skewU : skewCheck win14.lo win14.hi 25000 win14.mU win14.skU = true :=
  skewCheck_of_vals shapeStats204_62_62_23 shapeRank149_204_62_62_23 shapeUG204_62_62_23_23 shapeUG204_62_62_23_34 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (W := win14) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
