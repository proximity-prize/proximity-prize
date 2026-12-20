import ProximityPrize.SubmissionLower.MiddleCachedShape12
import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape28
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape31
import ProximityPrize.SubmissionLower.MiddleCachedShape44
import ProximityPrize.SubmissionLower.MiddleCachedShape53
import ProximityPrize.SubmissionLower.MiddleCachedShape60
import ProximityPrize.SubmissionLower.MiddleCachedShape71
import ProximityPrize.SubmissionLower.MiddleCachedShape73

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2801 2913 1 ⟨170,232,74,74,35,3,335237⟩ = true :=
  rowCheck_of_vals shapeStats232_74_74_35 shapeRank170_232_74_74_35 shapeUG232_74_74_35_3 (by decide +kernel)

private theorem row1 : rowCheck 2801 2913 1 ⟨170,232,74,74,35,3,335237⟩ = true :=
  rowCheck_of_vals shapeStats232_74_74_35 shapeRank170_232_74_74_35 shapeUG232_74_74_35_3 (by decide +kernel)

private theorem row2 : rowCheck 2801 2913 1 ⟨170,232,74,74,35,3,335237⟩ = true :=
  rowCheck_of_vals shapeStats232_74_74_35 shapeRank170_232_74_74_35 shapeUG232_74_74_35_3 (by decide +kernel)

private theorem row3 : rowCheck 2801 2913 1 ⟨170,232,74,74,35,3,335237⟩ = true :=
  rowCheck_of_vals shapeStats232_74_74_35 shapeRank170_232_74_74_35 shapeUG232_74_74_35_3 (by decide +kernel)

private theorem row4 : rowCheck 2801 2913 1 ⟨170,232,74,74,35,3,335237⟩ = true :=
  rowCheck_of_vals shapeStats232_74_74_35 shapeRank170_232_74_74_35 shapeUG232_74_74_35_3 (by decide +kernel)

private theorem row5 : rowCheck 2801 2913 1 ⟨170,232,74,74,35,3,335237⟩ = true :=
  rowCheck_of_vals shapeStats232_74_74_35 shapeRank170_232_74_74_35 shapeUG232_74_74_35_3 (by decide +kernel)

private theorem row6 : rowCheck 2801 2913 1 ⟨187,254,81,81,40,4,16308⟩ = true :=
  rowCheck_of_vals shapeStats254_81_81_40 shapeRank187_254_81_81_40 shapeUG254_81_81_40_4 (by decide +kernel)

private theorem row7 : rowCheck 2801 2913 1 ⟨228,310,101,98,47,7,13861⟩ = true :=
  rowCheck_of_vals shapeStats310_101_98_47 shapeRank228_310_101_98_47 shapeUG310_101_98_47_7 (by decide +kernel)

private theorem row8 : rowCheck 2801 2913 1 ⟨261,355,115,115,54,10,35134⟩ = true :=
  rowCheck_of_vals shapeStats355_115_115_54 shapeRank261_355_115_115_54 shapeUG355_115_115_54_10 (by decide +kernel)

private theorem row9 : rowCheck 2801 2913 1 ⟨253,344,112,112,53,4,1169⟩ = true :=
  rowCheck_of_vals shapeStats344_112_112_53 shapeRank253_344_112_112_53 shapeUG344_112_112_53_4 (by decide +kernel)

private theorem row10 : rowCheck 2801 2913 2 ⟨47,64,20,20,9,2,88⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_2 (by decide +kernel)

private theorem row11 : rowCheck 2801 2913 2 ⟨56,76,24,24,11,1,61⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

theorem win11_skewI : skewCheck win11.lo win11.hi 25000 win11.mI win11.skI = true :=
  skewCheck_of_vals shapeStats202_63_63_27 shapeRank148_202_63_63_27 shapeUG202_63_63_27_13 shapeUG202_63_63_27_48 (by decide +kernel)

theorem win11_skewT : skewCheck win11.lo win11.hi 25000 win11.mT win11.skT = true :=
  skewCheck_of_vals shapeStats135_41_41_17 shapeRank99_135_41_41_17 shapeUG135_41_41_17_17 shapeUG135_41_41_17_17 (by decide +kernel)

theorem win11_skewU : skewCheck win11.lo win11.hi 25000 win11.mU win11.skU = true :=
  skewCheck_of_vals shapeStats204_62_62_23 shapeRank149_204_62_62_23 shapeUG204_62_62_23_23 shapeUG204_62_62_23_36 (by decide +kernel)

theorem win11_ok : windowCheck win11 = true :=
  windowCheck_of_rows (W := win11) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
