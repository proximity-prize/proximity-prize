import ProximityPrize.SubmissionLower.MiddleCachedShape13
import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape28
import ProximityPrize.SubmissionLower.MiddleCachedShape31
import ProximityPrize.SubmissionLower.MiddleCachedShape38
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape55
import ProximityPrize.SubmissionLower.MiddleCachedShape59
import ProximityPrize.SubmissionLower.MiddleCachedShape70
import ProximityPrize.SubmissionLower.MiddleCachedShape71

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2601 2698 1 ⟨166,226,73,73,34,3,244852⟩ = true :=
  rowCheck_of_vals shapeStats226_73_73_34 shapeRank166_226_73_73_34 shapeUG226_73_73_34_3 (by decide +kernel)

private theorem row1 : rowCheck 2601 2698 1 ⟨166,226,73,73,34,3,244852⟩ = true :=
  rowCheck_of_vals shapeStats226_73_73_34 shapeRank166_226_73_73_34 shapeUG226_73_73_34_3 (by decide +kernel)

private theorem row2 : rowCheck 2601 2698 1 ⟨166,226,73,73,34,3,244852⟩ = true :=
  rowCheck_of_vals shapeStats226_73_73_34 shapeRank166_226_73_73_34 shapeUG226_73_73_34_3 (by decide +kernel)

private theorem row3 : rowCheck 2601 2698 1 ⟨166,226,73,73,34,3,244852⟩ = true :=
  rowCheck_of_vals shapeStats226_73_73_34 shapeRank166_226_73_73_34 shapeUG226_73_73_34_3 (by decide +kernel)

private theorem row4 : rowCheck 2601 2698 1 ⟨166,226,73,73,34,3,244852⟩ = true :=
  rowCheck_of_vals shapeStats226_73_73_34 shapeRank166_226_73_73_34 shapeUG226_73_73_34_3 (by decide +kernel)

private theorem row5 : rowCheck 2601 2698 1 ⟨166,226,73,73,34,3,244852⟩ = true :=
  rowCheck_of_vals shapeStats226_73_73_34 shapeRank166_226_73_73_34 shapeUG226_73_73_34_3 (by decide +kernel)

private theorem row6 : rowCheck 2601 2698 1 ⟨202,275,88,88,41,5,4651⟩ = true :=
  rowCheck_of_vals shapeStats275_88_88_41 shapeRank202_275_88_88_41 shapeUG275_88_88_41_5 (by decide +kernel)

private theorem row7 : rowCheck 2601 2698 1 ⟨226,306,101,101,48,8,2116895⟩ = true :=
  rowCheck_of_vals shapeStats306_101_101_48 shapeRank226_306_101_101_48 shapeUG306_101_101_48_8 (by decide +kernel)

private theorem row8 : rowCheck 2601 2698 1 ⟨249,339,109,109,52,10,108673⟩ = true :=
  rowCheck_of_vals shapeStats339_109_109_52 shapeRank249_339_109_109_52 shapeUG339_109_109_52_10 (by decide +kernel)

private theorem row9 : rowCheck 2601 2698 1 ⟨253,344,112,112,53,4,1019⟩ = true :=
  rowCheck_of_vals shapeStats344_112_112_53 shapeRank253_344_112_112_53 shapeUG344_112_112_53_4 (by decide +kernel)

private theorem row10 : rowCheck 2601 2698 2 ⟨47,64,20,20,9,1,71⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_1 (by decide +kernel)

private theorem row11 : rowCheck 2601 2698 2 ⟨67,91,29,29,13,1,63⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

theorem win9_skewI : skewCheck win9.lo win9.hi 25000 win9.mI win9.skI = true :=
  skewCheck_of_vals shapeStats202_63_63_27 shapeRank148_202_63_63_27 shapeUG202_63_63_27_13 shapeUG202_63_63_27_46 (by decide +kernel)

theorem win9_skewT : skewCheck win9.lo win9.hi 25000 win9.mT win9.skT = true :=
  skewCheck_of_vals shapeStats138_42_42_19 shapeRank101_138_42_42_19 shapeUG138_42_42_19_20 shapeUG138_42_42_19_15 (by decide +kernel)

theorem win9_skewU : skewCheck win9.lo win9.hi 25000 win9.mU win9.skU = true :=
  skewCheck_of_vals shapeStats204_62_62_23 shapeRank149_204_62_62_23 shapeUG204_62_62_23_23 shapeUG204_62_62_23_35 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (W := win9) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
