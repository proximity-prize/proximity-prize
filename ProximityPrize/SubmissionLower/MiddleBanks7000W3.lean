import ProximityPrize.SubmissionLower.MiddleCachedShape15
import ProximityPrize.SubmissionLower.MiddleCachedShape21
import ProximityPrize.SubmissionLower.MiddleCachedShape24
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape43
import ProximityPrize.SubmissionLower.MiddleCachedShape48
import ProximityPrize.SubmissionLower.MiddleCachedShape55
import ProximityPrize.SubmissionLower.MiddleCachedShape58
import ProximityPrize.SubmissionLower.MiddleCachedShape66
import ProximityPrize.SubmissionLower.MiddleCachedShape7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 1301 1521 1 ⟨177,239,74,74,34,4,1940⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row1 : rowCheck 1301 1521 1 ⟨177,239,74,74,34,4,1940⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row2 : rowCheck 1301 1521 1 ⟨177,239,74,74,34,4,1940⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row3 : rowCheck 1301 1521 1 ⟨177,239,74,74,34,4,1940⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row4 : rowCheck 1301 1521 1 ⟨177,239,74,74,34,4,1940⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row5 : rowCheck 1301 1521 1 ⟨177,239,74,74,34,4,1940⟩ = true :=
  rowCheck_of_vals shapeStats239_74_74_34 shapeRank177_239_74_74_34 shapeUG239_74_74_34_4 (by decide +kernel)

private theorem row6 : rowCheck 1301 1521 1 ⟨202,275,88,88,41,5,703⟩ = true :=
  rowCheck_of_vals shapeStats275_88_88_41 shapeRank202_275_88_88_41 shapeUG275_88_88_41_5 (by decide +kernel)

private theorem row7 : rowCheck 1301 1521 1 ⟨231,313,103,103,48,8,719⟩ = true :=
  rowCheck_of_vals shapeStats313_103_103_48 shapeRank231_313_103_103_48 shapeUG313_103_103_48_8 (by decide +kernel)

private theorem row8 : rowCheck 1301 1521 1 ⟨218,296,95,95,43,10,1354⟩ = true :=
  rowCheck_of_vals shapeStats296_95_95_43 shapeRank218_296_95_95_43 shapeUG296_95_95_43_10 (by decide +kernel)

private theorem row9 : rowCheck 1301 1521 1 ⟨170,231,74,74,35,2,691⟩ = true :=
  rowCheck_of_vals shapeStats231_74_74_35 shapeRank170_231_74_74_35 shapeUG231_74_74_35_2 (by decide +kernel)

private theorem row10 : rowCheck 1301 1521 2 ⟨67,91,29,29,13,1,97⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

private theorem row11 : rowCheck 1301 1521 2 ⟨86,117,37,37,17,1,80⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

theorem win3_skewI : skewCheck win3.lo win3.hi 25000 win3.mI win3.skI = true :=
  skewCheck_of_vals shapeStats192_60_60_27 shapeRank141_192_60_60_27 shapeUG192_60_60_27_17 shapeUG192_60_60_27_47 (by decide +kernel)

theorem win3_skewT : skewCheck win3.lo win3.hi 25000 win3.mT win3.skT = true :=
  skewCheck_of_vals shapeStats142_44_44_22 shapeRank104_142_44_44_22 shapeUG142_44_44_22_25 shapeUG142_44_44_22_13 (by decide +kernel)

theorem win3_skewU : skewCheck win3.lo win3.hi 25000 win3.mU win3.skU = true :=
  skewCheck_of_vals shapeStats169_53_53_22 shapeRank124_169_53_53_22 shapeUG169_53_53_22_22 shapeUG169_53_53_22_14 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (W := win3) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
