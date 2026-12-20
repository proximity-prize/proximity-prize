import ProximityPrize.SubmissionLower.MiddleCachedShape14
import ProximityPrize.SubmissionLower.MiddleCachedShape21
import ProximityPrize.SubmissionLower.MiddleCachedShape23
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape43
import ProximityPrize.SubmissionLower.MiddleCachedShape48
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape57
import ProximityPrize.SubmissionLower.MiddleCachedShape67
import ProximityPrize.SubmissionLower.MiddleCachedShape7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 1743 1963 1 ⟨177,239,74,74,34,4,12339⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row1 : rowCheck 1743 1963 1 ⟨177,239,74,74,34,4,12339⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row2 : rowCheck 1743 1963 1 ⟨177,239,74,74,34,4,12339⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row3 : rowCheck 1743 1963 1 ⟨177,239,74,74,34,4,12339⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row4 : rowCheck 1743 1963 1 ⟨177,239,74,74,34,4,12339⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row5 : rowCheck 1743 1963 1 ⟨177,239,74,74,34,4,12339⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row6 : rowCheck 1743 1963 1 ⟨203,276,88,88,42,4,956⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 1743 1963 1 ⟨231,314,103,103,49,8,1371⟩ = true :=
  rowCheck_of_vals shapeStats314_103_103_49 shapeRank231_314_103_103_49 shapeUG314_103_103_49_8 (by decide +kernel)

private theorem row8 : rowCheck 1743 1963 1 ⟨216,294,94,94,43,10,17997⟩ = true :=
  rowCheck_of_vals shapeStats294_94_94_43 shapeRank216_294_94_94_43 shapeUG294_94_94_43_10 (by decide +kernel)

private theorem row9 : rowCheck 1743 1963 1 ⟨170,231,74,74,35,2,1063⟩ = true :=
  rowCheck_of_vals shapeStats231_74_74_35 shapeRank170_231_74_74_35 shapeUG231_74_74_35_2 (by decide +kernel)

private theorem row10 : rowCheck 1743 1963 2 ⟨67,91,29,29,13,1,76⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

private theorem row11 : rowCheck 1743 1963 2 ⟨86,117,37,37,17,1,73⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

theorem win5_skewI : skewCheck win5.lo win5.hi 25000 win5.mI win5.skI = true :=
  skewCheck_of_vals shapeStats190_59_59_23 shapeRank140_190_59_59_23 shapeUG190_59_59_23_15 shapeUG190_59_59_23_38 (by decide +kernel)

theorem win5_skewT : skewCheck win5.lo win5.hi 25000 win5.mT win5.skT = true :=
  skewCheck_of_vals shapeStats139_43_43_20 shapeRank102_139_43_43_20 shapeUG139_43_43_20_22 shapeUG139_43_43_20_13 (by decide +kernel)

theorem win5_skewU : skewCheck win5.lo win5.hi 25000 win5.mU win5.skU = true :=
  skewCheck_of_vals shapeStats169_53_53_22 shapeRank124_169_53_53_22 shapeUG169_53_53_22_22 shapeUG169_53_53_22_14 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (W := win5) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
