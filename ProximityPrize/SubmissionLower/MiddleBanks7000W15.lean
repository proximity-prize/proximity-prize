import ProximityPrize.SubmissionLower.MiddleCachedShape1
import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape30
import ProximityPrize.SubmissionLower.MiddleCachedShape32
import ProximityPrize.SubmissionLower.MiddleCachedShape46
import ProximityPrize.SubmissionLower.MiddleCachedShape54
import ProximityPrize.SubmissionLower.MiddleCachedShape6
import ProximityPrize.SubmissionLower.MiddleCachedShape68
import ProximityPrize.SubmissionLower.MiddleCachedShape72
import ProximityPrize.SubmissionLower.MiddleCachedShape80

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 3056 3146 1 ⟨173,235,76,76,36,3,179128⟩ = true :=
  rowCheck_of_vals shapeStats235_76_76_36 shapeRank173_235_76_76_36 shapeUG235_76_76_36_3 (by decide +kernel)

private theorem row1 : rowCheck 3056 3146 1 ⟨173,235,76,76,36,3,179128⟩ = true :=
  rowCheck_of_vals shapeStats235_76_76_36 shapeRank173_235_76_76_36 shapeUG235_76_76_36_3 (by decide +kernel)

private theorem row2 : rowCheck 3056 3146 1 ⟨173,235,76,76,36,3,179128⟩ = true :=
  rowCheck_of_vals shapeStats235_76_76_36 shapeRank173_235_76_76_36 shapeUG235_76_76_36_3 (by decide +kernel)

private theorem row3 : rowCheck 3056 3146 1 ⟨173,235,76,76,36,3,179128⟩ = true :=
  rowCheck_of_vals shapeStats235_76_76_36 shapeRank173_235_76_76_36 shapeUG235_76_76_36_3 (by decide +kernel)

private theorem row4 : rowCheck 3056 3146 1 ⟨173,235,76,76,36,3,179128⟩ = true :=
  rowCheck_of_vals shapeStats235_76_76_36 shapeRank173_235_76_76_36 shapeUG235_76_76_36_3 (by decide +kernel)

private theorem row5 : rowCheck 3056 3146 1 ⟨173,235,76,76,36,3,179128⟩ = true :=
  rowCheck_of_vals shapeStats235_76_76_36 shapeRank173_235_76_76_36 shapeUG235_76_76_36_3 (by decide +kernel)

private theorem row6 : rowCheck 3056 3146 1 ⟨187,255,83,83,40,4,1755237⟩ = true :=
  rowCheck_of_vals shapeStats255_83_83_40 shapeRank187_255_83_83_40 shapeUG255_83_83_40_4 (by decide +kernel)

private theorem row7 : rowCheck 3056 3146 1 ⟨236,321,103,102,49,7,14943⟩ = true :=
  rowCheck_of_vals shapeStats321_103_102_49 shapeRank236_321_103_102_49 shapeUG321_103_102_49_7 (by decide +kernel)

private theorem row8 : rowCheck 3056 3146 1 ⟨306,416,135,135,64,12,14627⟩ = true :=
  rowCheck_of_vals shapeStats416_135_135_64 shapeRank306_416_135_135_64 shapeUG416_135_135_64_12 (by decide +kernel)

private theorem row9 : rowCheck 3056 3146 1 ⟨254,346,113,113,53,4,1344⟩ = true :=
  rowCheck_of_vals shapeStats346_113_113_53 shapeRank254_346_113_113_53 shapeUG346_113_113_53_4 (by decide +kernel)

private theorem row10 : rowCheck 3056 3146 2 ⟨47,64,20,20,9,2,80⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_2 (by decide +kernel)

private theorem row11 : rowCheck 3056 3146 2 ⟨43,58,18,18,8,1,66⟩ = true :=
  rowCheck_of_vals shapeStats58_18_18_8 shapeRank43_58_18_18_8 shapeUG58_18_18_8_1 (by decide +kernel)

theorem win15_skewI : skewCheck win15.lo win15.hi 25000 win15.mI win15.skI = true :=
  skewCheck_of_vals shapeStats203_64_64_27 shapeRank149_203_64_64_27 shapeUG203_64_64_27_13 shapeUG203_64_64_27_48 (by decide +kernel)

theorem win15_skewT : skewCheck win15.lo win15.hi 25000 win15.mT win15.skT = true :=
  skewCheck_of_vals shapeStats116_35_35_13 shapeRank85_116_35_35_13 shapeUG116_35_35_13_13 shapeUG116_35_35_13_12 (by decide +kernel)

theorem win15_skewU : skewCheck win15.lo win15.hi 25000 win15.mU win15.skU = true :=
  skewCheck_of_vals shapeStats205_61_61_23 shapeRank150_205_61_61_23 shapeUG205_61_61_23_23 shapeUG205_61_61_23_35 (by decide +kernel)

theorem win15_ok : windowCheck win15 = true :=
  windowCheck_of_rows (W := win15) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
