import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape28
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape31
import ProximityPrize.SubmissionLower.MiddleCachedShape41
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape63
import ProximityPrize.SubmissionLower.MiddleCachedShape74
import ProximityPrize.SubmissionLower.MiddleCachedShape77
import ProximityPrize.SubmissionLower.MiddleCachedShape9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2699 2800 1 ⟨169,230,73,73,35,3,195264⟩ = true :=
  rowCheck_of_vals shapeStats230_73_73_35 shapeRank169_230_73_73_35 shapeUG230_73_73_35_3 (by decide +kernel)

private theorem row1 : rowCheck 2699 2800 1 ⟨169,230,73,73,35,3,195264⟩ = true :=
  rowCheck_of_vals shapeStats230_73_73_35 shapeRank169_230_73_73_35 shapeUG230_73_73_35_3 (by decide +kernel)

private theorem row2 : rowCheck 2699 2800 1 ⟨169,230,73,73,35,3,195264⟩ = true :=
  rowCheck_of_vals shapeStats230_73_73_35 shapeRank169_230_73_73_35 shapeUG230_73_73_35_3 (by decide +kernel)

private theorem row3 : rowCheck 2699 2800 1 ⟨169,230,73,73,35,3,195264⟩ = true :=
  rowCheck_of_vals shapeStats230_73_73_35 shapeRank169_230_73_73_35 shapeUG230_73_73_35_3 (by decide +kernel)

private theorem row4 : rowCheck 2699 2800 1 ⟨169,230,73,73,35,3,195264⟩ = true :=
  rowCheck_of_vals shapeStats230_73_73_35 shapeRank169_230_73_73_35 shapeUG230_73_73_35_3 (by decide +kernel)

private theorem row5 : rowCheck 2699 2800 1 ⟨169,230,73,73,35,3,195264⟩ = true :=
  rowCheck_of_vals shapeStats230_73_73_35 shapeRank169_230_73_73_35 shapeUG230_73_73_35_3 (by decide +kernel)

private theorem row6 : rowCheck 2699 2800 1 ⟨203,276,88,88,42,4,2452⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 2699 2800 1 ⟨229,311,102,102,49,8,2870076⟩ = true :=
  rowCheck_of_vals shapeStats311_102_102_49 shapeRank229_311_102_102_49 shapeUG311_102_102_49_8 (by decide +kernel)

private theorem row8 : rowCheck 2699 2800 1 ⟨270,368,118,118,59,11,21669⟩ = true :=
  rowCheck_of_vals shapeStats368_118_118_59 shapeRank270_368_118_118_59 shapeUG368_118_118_59_11 (by decide +kernel)

private theorem row9 : rowCheck 2699 2800 1 ⟨265,361,116,116,57,4,1045⟩ = true :=
  rowCheck_of_vals shapeStats361_116_116_57 shapeRank265_361_116_116_57 shapeUG361_116_116_57_4 (by decide +kernel)

private theorem row10 : rowCheck 2699 2800 2 ⟨47,64,20,20,9,1,68⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_1 (by decide +kernel)

private theorem row11 : rowCheck 2699 2800 2 ⟨56,76,24,24,11,1,62⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

theorem win10_skewI : skewCheck win10.lo win10.hi 25000 win10.mI win10.skI = true :=
  skewCheck_of_vals shapeStats202_63_63_27 shapeRank148_202_63_63_27 shapeUG202_63_63_27_13 shapeUG202_63_63_27_46 (by decide +kernel)

theorem win10_skewT : skewCheck win10.lo win10.hi 25000 win10.mT win10.skT = true :=
  skewCheck_of_vals shapeStats123_37_37_14 shapeRank90_123_37_37_14 shapeUG123_37_37_14_14 shapeUG123_37_37_14_13 (by decide +kernel)

theorem win10_skewU : skewCheck win10.lo win10.hi 25000 win10.mU win10.skU = true :=
  skewCheck_of_vals shapeStats204_62_62_23 shapeRank149_204_62_62_23 shapeUG204_62_62_23_23 shapeUG204_62_62_23_35 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (W := win10) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
