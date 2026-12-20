import ProximityPrize.SubmissionLower.MiddleCachedShape16
import ProximityPrize.SubmissionLower.MiddleCachedShape20
import ProximityPrize.SubmissionLower.MiddleCachedShape26
import ProximityPrize.SubmissionLower.MiddleCachedShape34
import ProximityPrize.SubmissionLower.MiddleCachedShape35
import ProximityPrize.SubmissionLower.MiddleCachedShape39
import ProximityPrize.SubmissionLower.MiddleCachedShape57
import ProximityPrize.SubmissionLower.MiddleCachedShape7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 1080 1300 1 ⟨155,211,67,67,32,4,4364⟩ = true :=
  rowCheck_of_vals shapeStats211_67_67_32 shapeRank155_211_67_67_32 shapeUG211_67_67_32_4 (by decide +kernel)

private theorem row1 : rowCheck 1080 1300 1 ⟨155,211,67,67,32,4,4364⟩ = true :=
  rowCheck_of_vals shapeStats211_67_67_32 shapeRank155_211_67_67_32 shapeUG211_67_67_32_4 (by decide +kernel)

private theorem row2 : rowCheck 1080 1300 1 ⟨155,211,67,67,32,4,4364⟩ = true :=
  rowCheck_of_vals shapeStats211_67_67_32 shapeRank155_211_67_67_32 shapeUG211_67_67_32_4 (by decide +kernel)

private theorem row3 : rowCheck 1080 1300 1 ⟨155,211,67,67,32,4,4364⟩ = true :=
  rowCheck_of_vals shapeStats211_67_67_32 shapeRank155_211_67_67_32 shapeUG211_67_67_32_4 (by decide +kernel)

private theorem row4 : rowCheck 1080 1300 1 ⟨155,211,67,67,32,4,4364⟩ = true :=
  rowCheck_of_vals shapeStats211_67_67_32 shapeRank155_211_67_67_32 shapeUG211_67_67_32_4 (by decide +kernel)

private theorem row5 : rowCheck 1080 1300 1 ⟨155,211,67,67,32,4,4364⟩ = true :=
  rowCheck_of_vals shapeStats211_67_67_32 shapeRank155_211_67_67_32 shapeUG211_67_67_32_4 (by decide +kernel)

private theorem row6 : rowCheck 1080 1300 1 ⟨154,209,68,68,32,4,4255⟩ = true :=
  rowCheck_of_vals shapeStats209_68_68_32 shapeRank154_209_68_68_32 shapeUG209_68_68_32_4 (by decide +kernel)

private theorem row7 : rowCheck 1080 1300 1 ⟨167,227,73,73,34,6,3214⟩ = true :=
  rowCheck_of_vals shapeStats227_73_73_34 shapeRank167_227_73_73_34 shapeUG227_73_73_34_6 (by decide +kernel)

private theorem row8 : rowCheck 1080 1300 1 ⟨216,294,94,94,43,10,841⟩ = true :=
  rowCheck_of_vals shapeStats294_94_94_43 shapeRank216_294_94_94_43 shapeUG294_94_94_43_10 (by decide +kernel)

private theorem row9 : rowCheck 1080 1300 1 ⟨154,209,68,68,32,1,635⟩ = true :=
  rowCheck_of_vals shapeStats209_68_68_32 shapeRank154_209_68_68_32 shapeUG209_68_68_32_1 (by decide +kernel)

private theorem row10 : rowCheck 1080 1300 2 ⟨86,117,37,37,17,1,86⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

private theorem row11 : rowCheck 1080 1300 2 ⟨86,117,37,37,17,1,86⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

theorem win2_skewI : skewCheck win2.lo win2.hi 25000 win2.mI win2.skI = true :=
  skewCheck_of_vals shapeStats197_63_63_29 shapeRank145_197_63_63_29 shapeUG197_63_63_29_15 shapeUG197_63_63_29_44 (by decide +kernel)

theorem win2_skewT : skewCheck win2.lo win2.hi 25000 win2.mT win2.skT = true :=
  skewCheck_of_vals shapeStats149_47_47_22 shapeRank110_149_47_47_22 shapeUG149_47_47_22_25 shapeUG149_47_47_22_13 (by decide +kernel)

theorem win2_skewU : skewCheck win2.lo win2.hi 25000 win2.mU win2.skU = true :=
  skewCheck_of_vals shapeStats168_52_52_20 shapeRank123_168_52_52_20 shapeUG168_52_52_20_20 shapeUG168_52_52_20_14 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (W := win2) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
