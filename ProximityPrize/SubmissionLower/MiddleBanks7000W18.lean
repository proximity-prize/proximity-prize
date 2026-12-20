import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape29
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape32
import ProximityPrize.SubmissionLower.MiddleCachedShape52
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape64
import ProximityPrize.SubmissionLower.MiddleCachedShape72
import ProximityPrize.SubmissionLower.MiddleCachedShape81
import ProximityPrize.SubmissionLower.MiddleCachedShape9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 3301 3405 1 ⟨179,244,77,77,36,3,389050⟩ = true :=
  rowCheck_of_vals shapeStats244_77_77_36 shapeRank179_244_77_77_36 shapeUG244_77_77_36_3 (by decide +kernel)

private theorem row1 : rowCheck 3301 3405 1 ⟨179,244,77,77,36,3,389050⟩ = true :=
  rowCheck_of_vals shapeStats244_77_77_36 shapeRank179_244_77_77_36 shapeUG244_77_77_36_3 (by decide +kernel)

private theorem row2 : rowCheck 3301 3405 1 ⟨179,244,77,77,36,3,389050⟩ = true :=
  rowCheck_of_vals shapeStats244_77_77_36 shapeRank179_244_77_77_36 shapeUG244_77_77_36_3 (by decide +kernel)

private theorem row3 : rowCheck 3301 3405 1 ⟨179,244,77,77,36,3,389050⟩ = true :=
  rowCheck_of_vals shapeStats244_77_77_36 shapeRank179_244_77_77_36 shapeUG244_77_77_36_3 (by decide +kernel)

private theorem row4 : rowCheck 3301 3405 1 ⟨179,244,77,77,36,3,389050⟩ = true :=
  rowCheck_of_vals shapeStats244_77_77_36 shapeRank179_244_77_77_36 shapeUG244_77_77_36_3 (by decide +kernel)

private theorem row5 : rowCheck 3301 3405 1 ⟨179,244,77,77,36,3,389050⟩ = true :=
  rowCheck_of_vals shapeStats244_77_77_36 shapeRank179_244_77_77_36 shapeUG244_77_77_36_3 (by decide +kernel)

private theorem row6 : rowCheck 3301 3405 1 ⟨203,276,88,88,42,4,7038⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 3301 3405 1 ⟨230,312,101,101,47,6,14091⟩ = true :=
  rowCheck_of_vals shapeStats312_101_101_47 shapeRank230_312_101_101_47 shapeUG312_101_101_47_6 (by decide +kernel)

private theorem row8 : rowCheck 3301 3405 1 ⟨313,426,138,138,64,12,220127⟩ = true :=
  rowCheck_of_vals shapeStats426_138_138_64 shapeRank313_426_138_138_64 shapeUG426_138_138_64_12 (by decide +kernel)

private theorem row9 : rowCheck 3301 3405 1 ⟨254,346,113,113,53,4,1580⟩ = true :=
  rowCheck_of_vals shapeStats346_113_113_53 shapeRank254_346_113_113_53 shapeUG346_113_113_53_4 (by decide +kernel)

private theorem row10 : rowCheck 3301 3405 2 ⟨47,64,20,20,9,2,74⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_2 (by decide +kernel)

private theorem row11 : rowCheck 3301 3405 2 ⟨56,76,24,24,11,1,56⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

theorem win18_skewI : skewCheck win18.lo win18.hi 25000 win18.mI win18.skI = true :=
  skewCheck_of_vals shapeStats203_63_63_25 shapeRank149_203_63_63_25 shapeUG203_63_63_25_12 shapeUG203_63_63_25_48 (by decide +kernel)

theorem win18_skewT : skewCheck win18.lo win18.hi 25000 win18.mT win18.skT = true :=
  skewCheck_of_vals shapeStats123_37_37_14 shapeRank90_123_37_37_14 shapeUG123_37_37_14_14 shapeUG123_37_37_14_14 (by decide +kernel)

theorem win18_skewU : skewCheck win18.lo win18.hi 25000 win18.mU win18.skU = true :=
  skewCheck_of_vals shapeStats205_61_61_23 shapeRank150_205_61_61_23 shapeUG205_61_61_23_23 shapeUG205_61_61_23_37 (by decide +kernel)

theorem win18_ok : windowCheck win18 = true :=
  windowCheck_of_rows (W := win18) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
