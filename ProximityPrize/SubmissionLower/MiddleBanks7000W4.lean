import ProximityPrize.SubmissionLower.MiddleCachedShape15
import ProximityPrize.SubmissionLower.MiddleCachedShape19
import ProximityPrize.SubmissionLower.MiddleCachedShape23
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape42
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

private theorem row0 : rowCheck 1522 1742 1 ⟨177,239,74,74,34,4,3694⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row1 : rowCheck 1522 1742 1 ⟨177,239,74,74,34,4,3694⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row2 : rowCheck 1522 1742 1 ⟨177,239,74,74,34,4,3694⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row3 : rowCheck 1522 1742 1 ⟨177,239,74,74,34,4,3694⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row4 : rowCheck 1522 1742 1 ⟨177,239,74,74,34,4,3694⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row5 : rowCheck 1522 1742 1 ⟨177,239,74,74,34,4,3694⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row6 : rowCheck 1522 1742 1 ⟨203,276,88,88,42,4,759⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 1522 1742 1 ⟨231,314,103,103,49,8,975⟩ = true :=
  rowCheck_of_vals shapeStats314_103_103_49 shapeRank231_314_103_103_49 shapeUG314_103_103_49_8 (by decide +kernel)

private theorem row8 : rowCheck 1522 1742 1 ⟨216,294,94,94,43,10,2963⟩ = true :=
  rowCheck_of_vals shapeStats294_94_94_43 shapeRank216_294_94_94_43 shapeUG294_94_94_43_10 (by decide +kernel)

private theorem row9 : rowCheck 1522 1742 1 ⟨170,231,74,74,34,2,869⟩ = true :=
  rowCheck_of_vals shapeStats231_74_74_34 shapeRank170_231_74_74_34 shapeUG231_74_74_34_2 (by decide +kernel)

private theorem row10 : rowCheck 1522 1742 2 ⟨67,91,29,29,13,1,84⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

private theorem row11 : rowCheck 1522 1742 2 ⟨86,117,37,37,17,1,76⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

theorem win4_skewI : skewCheck win4.lo win4.hi 25000 win4.mI win4.skI = true :=
  skewCheck_of_vals shapeStats190_59_59_23 shapeRank140_190_59_59_23 shapeUG190_59_59_23_15 shapeUG190_59_59_23_38 (by decide +kernel)

theorem win4_skewT : skewCheck win4.lo win4.hi 25000 win4.mT win4.skT = true :=
  skewCheck_of_vals shapeStats142_44_44_22 shapeRank104_142_44_44_22 shapeUG142_44_44_22_22 shapeUG142_44_44_22_13 (by decide +kernel)

theorem win4_skewU : skewCheck win4.lo win4.hi 25000 win4.mU win4.skU = true :=
  skewCheck_of_vals shapeStats167_53_53_23 shapeRank123_167_53_53_23 shapeUG167_53_53_23_23 shapeUG167_53_53_23_15 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (W := win4) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
