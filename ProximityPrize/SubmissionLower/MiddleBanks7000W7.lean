import ProximityPrize.SubmissionLower.MiddleCachedShape10
import ProximityPrize.SubmissionLower.MiddleCachedShape14
import ProximityPrize.SubmissionLower.MiddleCachedShape23
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape51
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape67
import ProximityPrize.SubmissionLower.MiddleCachedShape69
import ProximityPrize.SubmissionLower.MiddleCachedShape76

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2185 2405 1 ⟨177,240,76,76,34,4,53531⟩ = true :=
  rowCheck_of_vals shapeStats240_76_76_34 shapeRank177_240_76_76_34 shapeUG240_76_76_34_4 (by decide +kernel)

private theorem row1 : rowCheck 2185 2405 1 ⟨177,240,76,76,34,4,53531⟩ = true :=
  rowCheck_of_vals shapeStats240_76_76_34 shapeRank177_240_76_76_34 shapeUG240_76_76_34_4 (by decide +kernel)

private theorem row2 : rowCheck 2185 2405 1 ⟨177,240,76,76,34,4,53531⟩ = true :=
  rowCheck_of_vals shapeStats240_76_76_34 shapeRank177_240_76_76_34 shapeUG240_76_76_34_4 (by decide +kernel)

private theorem row3 : rowCheck 2185 2405 1 ⟨177,240,76,76,34,4,53531⟩ = true :=
  rowCheck_of_vals shapeStats240_76_76_34 shapeRank177_240_76_76_34 shapeUG240_76_76_34_4 (by decide +kernel)

private theorem row4 : rowCheck 2185 2405 1 ⟨177,240,76,76,34,4,53531⟩ = true :=
  rowCheck_of_vals shapeStats240_76_76_34 shapeRank177_240_76_76_34 shapeUG240_76_76_34_4 (by decide +kernel)

private theorem row5 : rowCheck 2185 2405 1 ⟨177,240,76,76,34,4,53531⟩ = true :=
  rowCheck_of_vals shapeStats240_76_76_34 shapeRank177_240_76_76_34 shapeUG240_76_76_34_4 (by decide +kernel)

private theorem row6 : rowCheck 2185 2405 1 ⟨203,276,88,88,42,4,1530⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 2185 2405 1 ⟨231,314,103,103,49,8,3331⟩ = true :=
  rowCheck_of_vals shapeStats314_103_103_49 shapeRank231_314_103_103_49 shapeUG314_103_103_49_8 (by decide +kernel)

private theorem row8 : rowCheck 2185 2405 1 ⟨269,366,118,117,51,12,7227⟩ = true :=
  rowCheck_of_vals shapeStats366_118_117_51 shapeRank269_366_118_117_51 shapeUG366_118_117_51_12 (by decide +kernel)

private theorem row9 : rowCheck 2185 2405 1 ⟨246,334,109,108,51,4,875⟩ = true :=
  rowCheck_of_vals shapeStats334_109_108_51 shapeRank246_334_109_108_51 shapeUG334_109_108_51_4 (by decide +kernel)

private theorem row10 : rowCheck 2185 2405 2 ⟨56,76,24,24,11,1,72⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

private theorem row11 : rowCheck 2185 2405 2 ⟨67,91,29,29,13,1,67⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

theorem win7_skewI : skewCheck win7.lo win7.hi 25000 win7.mI win7.skI = true :=
  skewCheck_of_vals shapeStats190_59_59_23 shapeRank140_190_59_59_23 shapeUG190_59_59_23_15 shapeUG190_59_59_23_38 (by decide +kernel)

theorem win7_skewT : skewCheck win7.lo win7.hi 25000 win7.mT win7.skT = true :=
  skewCheck_of_vals shapeStats139_43_43_20 shapeRank102_139_43_43_20 shapeUG139_43_43_20_22 shapeUG139_43_43_20_14 (by decide +kernel)

theorem win7_skewU : skewCheck win7.lo win7.hi 25000 win7.mU win7.skU = true :=
  skewCheck_of_vals shapeStats127_38_38_12 shapeRank93_127_38_38_12 shapeUG127_38_38_12_12 shapeUG127_38_38_12_12 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (W := win7) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
