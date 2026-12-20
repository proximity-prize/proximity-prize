import ProximityPrize.SubmissionLower.MiddleCachedShape1
import ProximityPrize.SubmissionLower.MiddleCachedShape3
import ProximityPrize.SubmissionLower.MiddleCachedShape32
import ProximityPrize.SubmissionLower.MiddleCachedShape33
import ProximityPrize.SubmissionLower.MiddleCachedShape49
import ProximityPrize.SubmissionLower.MiddleCachedShape5
import ProximityPrize.SubmissionLower.MiddleCachedShape56
import ProximityPrize.SubmissionLower.MiddleCachedShape68
import ProximityPrize.SubmissionLower.MiddleCachedShape72
import ProximityPrize.SubmissionLower.MiddleCachedShape79

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 3254 3300 1 ⟨176,239,77,77,36,3,91784⟩ = true :=
  rowCheck_of_vals shapeStats239_77_77_36 shapeRank176_239_77_77_36 shapeUG239_77_77_36_3 (by decide +kernel)

private theorem row1 : rowCheck 3254 3300 1 ⟨176,239,77,77,36,3,91784⟩ = true :=
  rowCheck_of_vals shapeStats239_77_77_36 shapeRank176_239_77_77_36 shapeUG239_77_77_36_3 (by decide +kernel)

private theorem row2 : rowCheck 3254 3300 1 ⟨176,239,77,77,36,3,91784⟩ = true :=
  rowCheck_of_vals shapeStats239_77_77_36 shapeRank176_239_77_77_36 shapeUG239_77_77_36_3 (by decide +kernel)

private theorem row3 : rowCheck 3254 3300 1 ⟨176,239,77,77,36,3,91784⟩ = true :=
  rowCheck_of_vals shapeStats239_77_77_36 shapeRank176_239_77_77_36 shapeUG239_77_77_36_3 (by decide +kernel)

private theorem row4 : rowCheck 3254 3300 1 ⟨176,239,77,77,36,3,91784⟩ = true :=
  rowCheck_of_vals shapeStats239_77_77_36 shapeRank176_239_77_77_36 shapeUG239_77_77_36_3 (by decide +kernel)

private theorem row5 : rowCheck 3254 3300 1 ⟨176,239,77,77,36,3,91784⟩ = true :=
  rowCheck_of_vals shapeStats239_77_77_36 shapeRank176_239_77_77_36 shapeUG239_77_77_36_3 (by decide +kernel)

private theorem row6 : rowCheck 3254 3300 1 ⟨203,276,88,88,42,4,5518⟩ = true :=
  rowCheck_of_vals shapeStats276_88_88_42 shapeRank203_276_88_88_42 shapeUG276_88_88_42_4 (by decide +kernel)

private theorem row7 : rowCheck 3254 3300 1 ⟨236,321,103,102,49,7,2984431⟩ = true :=
  rowCheck_of_vals shapeStats321_103_102_49 shapeRank236_321_103_102_49 shapeUG321_103_102_49_7 (by decide +kernel)

private theorem row8 : rowCheck 3254 3300 1 ⟨306,415,136,136,64,12,1937267⟩ = true :=
  rowCheck_of_vals shapeStats415_136_136_64 shapeRank306_415_136_136_64 shapeUG415_136_136_64_12 (by decide +kernel)

private theorem row9 : rowCheck 3254 3300 1 ⟨254,346,113,113,53,4,1479⟩ = true :=
  rowCheck_of_vals shapeStats346_113_113_53 shapeRank254_346_113_113_53 shapeUG346_113_113_53_4 (by decide +kernel)

private theorem row10 : rowCheck 3254 3300 2 ⟨43,58,18,18,8,1,62⟩ = true :=
  rowCheck_of_vals shapeStats58_18_18_8 shapeRank43_58_18_18_8 shapeUG58_18_18_8_1 (by decide +kernel)

private theorem row11 : rowCheck 3254 3300 2 ⟨56,76,24,24,11,1,57⟩ = true :=
  rowCheck_of_vals shapeStats76_24_24_11 shapeRank56_76_24_24_11 shapeUG76_24_24_11_1 (by decide +kernel)

theorem win17_skewI : skewCheck win17.lo win17.hi 25000 win17.mI win17.skI = true :=
  skewCheck_of_vals shapeStats206_64_64_27 shapeRank151_206_64_64_27 shapeUG206_64_64_27_13 shapeUG206_64_64_27_47 (by decide +kernel)

theorem win17_skewT : skewCheck win17.lo win17.hi 25000 win17.mT win17.skT = true :=
  skewCheck_of_vals shapeStats115_34_34_13 shapeRank84_115_34_34_13 shapeUG115_34_34_13_13 shapeUG115_34_34_13_12 (by decide +kernel)

theorem win17_skewU : skewCheck win17.lo win17.hi 25000 win17.mU win17.skU = true :=
  skewCheck_of_vals shapeStats205_61_61_23 shapeRank150_205_61_61_23 shapeUG205_61_61_23_23 shapeUG205_61_61_23_35 (by decide +kernel)

theorem win17_ok : windowCheck win17 = true :=
  windowCheck_of_rows (W := win17) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
