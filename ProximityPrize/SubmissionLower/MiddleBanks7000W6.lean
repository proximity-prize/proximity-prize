import ProximityPrize.SubmissionLower.MiddleCachedShape11
import ProximityPrize.SubmissionLower.MiddleCachedShape14
import ProximityPrize.SubmissionLower.MiddleCachedShape22
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape50
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape67
import ProximityPrize.SubmissionLower.MiddleCachedShape69
import ProximityPrize.SubmissionLower.MiddleCachedShape76

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 1964 2184 1 ⟨177,240,75,75,34,4,10767⟩ = true :=
  rowCheck_of_vals shapeStats240_75_75_34 shapeRank177_240_75_75_34 shapeUG240_75_75_34_4 (by decide +kernel)

private theorem row1 : rowCheck 1964 2184 1 ⟨177,240,75,75,34,4,10767⟩ = true :=
  rowCheck_of_vals shapeStats240_75_75_34 shapeRank177_240_75_75_34 shapeUG240_75_75_34_4 (by decide +kernel)

private theorem row2 : rowCheck 1964 2184 1 ⟨177,240,75,75,34,4,10767⟩ = true :=
  rowCheck_of_vals shapeStats240_75_75_34 shapeRank177_240_75_75_34 shapeUG240_75_75_34_4 (by decide +kernel)

private theorem row3 : rowCheck 1964 2184 1 ⟨177,240,75,75,34,4,10767⟩ = true :=
  rowCheck_of_vals shapeStats240_75_75_34 shapeRank177_240_75_75_34 shapeUG240_75_75_34_4 (by decide +kernel)

private theorem row4 : rowCheck 1964 2184 1 ⟨177,240,75,75,34,4,10767⟩ = true :=
  rowCheck_of_vals shapeStats240_75_75_34 shapeRank177_240_75_75_34 shapeUG240_75_75_34_4 (by decide +kernel)

private theorem row5 : rowCheck 1964 2184 1 ⟨177,240,75,75,34,4,10767⟩ = true :=
  rowCheck_of_vals shapeStats240_75_75_34 shapeRank177_240_75_75_34 shapeUG240_75_75_34_4 (by decide +kernel)

private theorem row6 : rowCheck 1964 2184 1 ⟨203,276,88,88,42,4,1205⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 1964 2184 1 ⟨231,314,103,103,49,8,2029⟩ = true :=
  rowCheck_of_vals shapeStats314_103_103_49 shapeRank231_314_103_103_49 shapeUG314_103_103_49_8 (by decide +kernel)

private theorem row8 : rowCheck 1964 2184 1 ⟨269,366,118,117,51,12,3080⟩ = true :=
  rowCheck_of_vals shapeStats366_118_117_51 shapeRank269_366_118_117_51 shapeUG366_118_117_51_12 (by decide +kernel)

private theorem row9 : rowCheck 1964 2184 1 ⟨246,334,109,108,51,4,749⟩ = true :=
  rowCheck_of_vals shapeStats334_109_108_51 shapeRank246_334_109_108_51 shapeUG334_109_108_51_4 (by decide +kernel)

private theorem row10 : rowCheck 1964 2184 2 ⟨56,76,24,24,11,1,79⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

private theorem row11 : rowCheck 1964 2184 2 ⟨67,91,29,29,13,1,71⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

theorem win6_skewI : skewCheck win6.lo win6.hi 25000 win6.mI win6.skI = true :=
  skewCheck_of_vals shapeStats189_59_59_25 shapeRank139_189_59_59_25 shapeUG189_59_59_25_16 shapeUG189_59_59_25_39 (by decide +kernel)

theorem win6_skewT : skewCheck win6.lo win6.hi 25000 win6.mT win6.skT = true :=
  skewCheck_of_vals shapeStats139_43_43_20 shapeRank102_139_43_43_20 shapeUG139_43_43_20_23 shapeUG139_43_43_20_12 (by decide +kernel)

theorem win6_skewU : skewCheck win6.lo win6.hi 25000 win6.mU win6.skU = true :=
  skewCheck_of_vals shapeStats130_39_39_14 shapeRank95_130_39_39_14 shapeUG130_39_39_14_14 shapeUG130_39_39_14_13 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (W := win6) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
