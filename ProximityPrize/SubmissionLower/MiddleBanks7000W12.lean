import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape28
import ProximityPrize.SubmissionLower.MiddleCachedShape31
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape45
import ProximityPrize.SubmissionLower.MiddleCachedShape55
import ProximityPrize.SubmissionLower.MiddleCachedShape64
import ProximityPrize.SubmissionLower.MiddleCachedShape71
import ProximityPrize.SubmissionLower.MiddleCachedShape73
import ProximityPrize.SubmissionLower.MiddleCachedShape8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2914 2925 1 ⟨172,234,75,75,35,3,18144⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row1 : rowCheck 2914 2925 1 ⟨172,234,75,75,35,3,18144⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row2 : rowCheck 2914 2925 1 ⟨172,234,75,75,35,3,18144⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row3 : rowCheck 2914 2925 1 ⟨172,234,75,75,35,3,18144⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row4 : rowCheck 2914 2925 1 ⟨172,234,75,75,35,3,18144⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row5 : rowCheck 2914 2925 1 ⟨172,234,75,75,35,3,18144⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row6 : rowCheck 2914 2925 1 ⟨202,275,88,88,41,5,10630⟩ = true :=
  rowCheck_of_vals shapeStats275_88_88_41 shapeRank202_275_88_88_41 shapeUG275_88_88_41_5 (by decide +kernel)

private theorem row7 : rowCheck 2914 2925 1 ⟨230,312,101,101,47,6,3467⟩ = true :=
  rowCheck_of_vals shapeStats312_101_101_47 shapeRank230_312_101_101_47 shapeUG312_101_101_47_6 (by decide +kernel)

private theorem row8 : rowCheck 2914 2925 1 ⟨261,355,115,115,54,10,45437⟩ = true :=
  rowCheck_of_vals shapeStats355_115_115_54 shapeRank261_355_115_115_54 shapeUG355_115_115_54_10 (by decide +kernel)

private theorem row9 : rowCheck 2914 2925 1 ⟨253,344,112,112,53,4,1178⟩ = true :=
  rowCheck_of_vals shapeStats344_112_112_53 shapeRank253_344_112_112_53 shapeUG344_112_112_53_4 (by decide +kernel)

private theorem row10 : rowCheck 2914 2925 2 ⟨47,64,20,20,9,2,84⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_2 (by decide +kernel)

private theorem row11 : rowCheck 2914 2925 2 ⟨67,91,29,29,13,1,60⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

theorem win12_skewI : skewCheck win12.lo win12.hi 25000 win12.mI win12.skI = true :=
  skewCheck_of_vals shapeStats202_63_63_27 shapeRank148_202_63_63_27 shapeUG202_63_63_27_13 shapeUG202_63_63_27_48 (by decide +kernel)

theorem win12_skewT : skewCheck win12.lo win12.hi 25000 win12.mT win12.skT = true :=
  skewCheck_of_vals shapeStats119_36_36_14 shapeRank87_119_36_36_14 shapeUG119_36_36_14_14 shapeUG119_36_36_14_14 (by decide +kernel)

theorem win12_skewU : skewCheck win12.lo win12.hi 25000 win12.mU win12.skU = true :=
  skewCheck_of_vals shapeStats204_62_62_23 shapeRank149_204_62_62_23 shapeUG204_62_62_23_23 shapeUG204_62_62_23_36 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (W := win12) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
