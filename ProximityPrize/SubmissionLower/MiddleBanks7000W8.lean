import ProximityPrize.SubmissionLower.MiddleCachedShape11
import ProximityPrize.SubmissionLower.MiddleCachedShape13
import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape27
import ProximityPrize.SubmissionLower.MiddleCachedShape37
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape65
import ProximityPrize.SubmissionLower.MiddleCachedShape69
import ProximityPrize.SubmissionLower.MiddleCachedShape76

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2406 2600 1 ⟨165,225,72,72,34,3,180530⟩ = true :=
  rowCheck_of_vals shapeStats225_72_72_34 shapeRank165_225_72_72_34 shapeUG225_72_72_34_3 (by decide +kernel)

private theorem row1 : rowCheck 2406 2600 1 ⟨165,225,72,72,34,3,180530⟩ = true :=
  rowCheck_of_vals shapeStats225_72_72_34 shapeRank165_225_72_72_34 shapeUG225_72_72_34_3 (by decide +kernel)

private theorem row2 : rowCheck 2406 2600 1 ⟨165,225,72,72,34,3,180530⟩ = true :=
  rowCheck_of_vals shapeStats225_72_72_34 shapeRank165_225_72_72_34 shapeUG225_72_72_34_3 (by decide +kernel)

private theorem row3 : rowCheck 2406 2600 1 ⟨165,225,72,72,34,3,180530⟩ = true :=
  rowCheck_of_vals shapeStats225_72_72_34 shapeRank165_225_72_72_34 shapeUG225_72_72_34_3 (by decide +kernel)

private theorem row4 : rowCheck 2406 2600 1 ⟨165,225,72,72,34,3,180530⟩ = true :=
  rowCheck_of_vals shapeStats225_72_72_34 shapeRank165_225_72_72_34 shapeUG225_72_72_34_3 (by decide +kernel)

private theorem row5 : rowCheck 2406 2600 1 ⟨165,225,72,72,34,3,180530⟩ = true :=
  rowCheck_of_vals shapeStats225_72_72_34 shapeRank165_225_72_72_34 shapeUG225_72_72_34_3 (by decide +kernel)

private theorem row6 : rowCheck 2406 2600 1 ⟨203,276,88,88,42,4,1912⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 2406 2600 1 ⟨230,312,103,103,49,8,7376⟩ = true :=
  rowCheck_of_vals shapeStats312_103_103_49 shapeRank230_312_103_103_49 shapeUG312_103_103_49_8 (by decide +kernel)

private theorem row8 : rowCheck 2406 2600 1 ⟨269,366,118,117,51,12,3147037⟩ = true :=
  rowCheck_of_vals shapeStats366_118_117_51 shapeRank269_366_118_117_51 shapeUG366_118_117_51_12 (by decide +kernel)

private theorem row9 : rowCheck 2406 2600 1 ⟨246,334,109,108,51,4,1001⟩ = true :=
  rowCheck_of_vals shapeStats334_109_108_51 shapeRank246_334_109_108_51 shapeUG334_109_108_51_4 (by decide +kernel)

private theorem row10 : rowCheck 2406 2600 2 ⟨47,64,20,20,9,1,77⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_1 (by decide +kernel)

private theorem row11 : rowCheck 2406 2600 2 ⟨67,91,29,29,13,1,65⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

theorem win8_skewI : skewCheck win8.lo win8.hi 25000 win8.mI win8.skI = true :=
  skewCheck_of_vals shapeStats198_61_61_25 shapeRank145_198_61_61_25 shapeUG198_61_61_25_12 shapeUG198_61_61_25_47 (by decide +kernel)

theorem win8_skewT : skewCheck win8.lo win8.hi 25000 win8.mT win8.skT = true :=
  skewCheck_of_vals shapeStats138_42_42_19 shapeRank101_138_42_42_19 shapeUG138_42_42_19_20 shapeUG138_42_42_19_15 (by decide +kernel)

theorem win8_skewU : skewCheck win8.lo win8.hi 25000 win8.mU win8.skU = true :=
  skewCheck_of_vals shapeStats130_39_39_14 shapeRank95_130_39_39_14 shapeUG130_39_39_14_14 shapeUG130_39_39_14_13 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (W := win8) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
