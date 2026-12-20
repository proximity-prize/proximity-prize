import ProximityPrize.SubmissionLower.MiddleCachedShape17
import ProximityPrize.SubmissionLower.MiddleCachedShape18
import ProximityPrize.SubmissionLower.MiddleCachedShape25
import ProximityPrize.SubmissionLower.MiddleCachedShape34
import ProximityPrize.SubmissionLower.MiddleCachedShape36
import ProximityPrize.SubmissionLower.MiddleCachedShape40
import ProximityPrize.SubmissionLower.MiddleCachedShape54
import ProximityPrize.SubmissionLower.MiddleCachedShape57
import ProximityPrize.SubmissionLower.MiddleCachedShape7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 859 1079 1 ⟨156,213,67,67,31,4,1608⟩ = true :=
  rowCheck_of_vals shapeStats213_67_67_31 shapeRank156_213_67_67_31 shapeUG213_67_67_31_4 (by decide +kernel)

private theorem row1 : rowCheck 859 1079 1 ⟨156,213,67,67,31,4,1608⟩ = true :=
  rowCheck_of_vals shapeStats213_67_67_31 shapeRank156_213_67_67_31 shapeUG213_67_67_31_4 (by decide +kernel)

private theorem row2 : rowCheck 859 1079 1 ⟨156,213,67,67,31,4,1608⟩ = true :=
  rowCheck_of_vals shapeStats213_67_67_31 shapeRank156_213_67_67_31 shapeUG213_67_67_31_4 (by decide +kernel)

private theorem row3 : rowCheck 859 1079 1 ⟨156,213,67,67,31,4,1608⟩ = true :=
  rowCheck_of_vals shapeStats213_67_67_31 shapeRank156_213_67_67_31 shapeUG213_67_67_31_4 (by decide +kernel)

private theorem row4 : rowCheck 859 1079 1 ⟨156,213,67,67,31,4,1608⟩ = true :=
  rowCheck_of_vals shapeStats213_67_67_31 shapeRank156_213_67_67_31 shapeUG213_67_67_31_4 (by decide +kernel)

private theorem row5 : rowCheck 859 1079 1 ⟨156,213,67,67,31,4,1608⟩ = true :=
  rowCheck_of_vals shapeStats213_67_67_31 shapeRank156_213_67_67_31 shapeUG213_67_67_31_4 (by decide +kernel)

private theorem row6 : rowCheck 859 1079 1 ⟨187,255,83,83,40,4,410⟩ = true :=
  rowCheck_of_vals shapeStats255_83_83_40 shapeRank187_255_83_83_40 shapeUG255_83_83_40_4 (by decide +kernel)

private theorem row7 : rowCheck 859 1079 1 ⟨168,228,74,74,34,6,1105⟩ = true :=
  rowCheck_of_vals shapeStats228_74_74_34 shapeRank168_228_74_74_34 shapeUG228_74_74_34_6 (by decide +kernel)

private theorem row8 : rowCheck 859 1079 1 ⟨216,294,94,94,43,10,533⟩ = true :=
  rowCheck_of_vals shapeStats294_94_94_43 shapeRank216_294_94_94_43 shapeUG294_94_94_43_10 (by decide +kernel)

private theorem row9 : rowCheck 859 1079 1 ⟨154,209,68,68,32,1,500⟩ = true :=
  rowCheck_of_vals shapeStats209_68_68_32 shapeRank154_209_68_68_32 shapeUG209_68_68_32_1 (by decide +kernel)

private theorem row10 : rowCheck 859 1079 2 ⟨86,117,37,37,17,1,99⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

private theorem row11 : rowCheck 859 1079 2 ⟨86,117,37,37,17,1,99⟩ = true :=
  rowCheck_of_vals shapeStats117_37_37_17 shapeRank86_117_37_37_17 shapeUG117_37_37_17_1 (by decide +kernel)

theorem win1_skewI : skewCheck win1.lo win1.hi 25000 win1.mI win1.skI = true :=
  skewCheck_of_vals shapeStats195_61_61_28 shapeRank143_195_61_61_28 shapeUG195_61_61_28_15 shapeUG195_61_61_28_45 (by decide +kernel)

theorem win1_skewT : skewCheck win1.lo win1.hi 25000 win1.mT win1.skT = true :=
  skewCheck_of_vals shapeStats152_48_48_24 shapeRank112_152_48_48_24 shapeUG152_48_48_24_26 shapeUG152_48_48_24_13 (by decide +kernel)

theorem win1_skewU : skewCheck win1.lo win1.hi 25000 win1.mU win1.skU = true :=
  skewCheck_of_vals shapeStats166_52_52_22 shapeRank122_166_52_52_22 shapeUG166_52_52_22_22 shapeUG166_52_52_22_15 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (W := win1) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
