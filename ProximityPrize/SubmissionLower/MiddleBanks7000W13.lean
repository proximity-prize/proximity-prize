import ProximityPrize.SubmissionLower.MiddleCachedShape2
import ProximityPrize.SubmissionLower.MiddleCachedShape30
import ProximityPrize.SubmissionLower.MiddleCachedShape31
import ProximityPrize.SubmissionLower.MiddleCachedShape4
import ProximityPrize.SubmissionLower.MiddleCachedShape45
import ProximityPrize.SubmissionLower.MiddleCachedShape55
import ProximityPrize.SubmissionLower.MiddleCachedShape62
import ProximityPrize.SubmissionLower.MiddleCachedShape72
import ProximityPrize.SubmissionLower.MiddleCachedShape78
import ProximityPrize.SubmissionLower.MiddleCachedShape8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem row0 : rowCheck 2926 3022 1 ⟨172,234,75,75,35,3,59815⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row1 : rowCheck 2926 3022 1 ⟨172,234,75,75,35,3,59815⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row2 : rowCheck 2926 3022 1 ⟨172,234,75,75,35,3,59815⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row3 : rowCheck 2926 3022 1 ⟨172,234,75,75,35,3,59815⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row4 : rowCheck 2926 3022 1 ⟨172,234,75,75,35,3,59815⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row5 : rowCheck 2926 3022 1 ⟨172,234,75,75,35,3,59815⟩ = true :=
  rowCheck_of_vals shapeStats234_75_75_35 shapeRank172_234_75_75_35 shapeUG234_75_75_35_3 (by decide +kernel)

private theorem row6 : rowCheck 2926 3022 1 ⟨202,275,88,88,41,5,20862⟩ = true :=
  rowCheck_of_vals shapeStats275_88_88_41 shapeRank202_275_88_88_41 shapeUG275_88_88_41_5 (by decide +kernel)

private theorem row7 : rowCheck 2926 3022 1 ⟨229,310,103,100,48,7,72525⟩ = true :=
  rowCheck_of_vals shapeStats310_103_100_48 shapeRank229_310_103_100_48 shapeUG310_103_100_48_7 (by decide +kernel)

private theorem row8 : rowCheck 2926 3022 1 ⟨287,390,126,126,59,11,11908⟩ = true :=
  rowCheck_of_vals shapeStats390_126_126_59 shapeRank287_390_126_126_59 shapeUG390_126_126_59_11 (by decide +kernel)

private theorem row9 : rowCheck 2926 3022 1 ⟨254,346,113,113,53,4,1244⟩ = true :=
  rowCheck_of_vals shapeStats346_113_113_53 shapeRank254_346_113_113_53 shapeUG346_113_113_53_4 (by decide +kernel)

private theorem row10 : rowCheck 2926 3022 2 ⟨47,64,20,20,9,2,83⟩ = true :=
  rowCheck_of_vals shapeStats64_20_20_9 shapeRank47_64_20_20_9 shapeUG64_20_20_9_2 (by decide +kernel)

private theorem row11 : rowCheck 2926 3022 2 ⟨67,91,29,29,13,1,60⟩ = true :=
  rowCheck_of_vals shapeStats91_29_29_13 shapeRank67_91_29_29_13 shapeUG91_29_29_13_1 (by decide +kernel)

theorem win13_skewI : skewCheck win13.lo win13.hi 25000 win13.mI win13.skI = true :=
  skewCheck_of_vals shapeStats203_64_64_27 shapeRank149_203_64_64_27 shapeUG203_64_64_27_13 shapeUG203_64_64_27_51 (by decide +kernel)

theorem win13_skewT : skewCheck win13.lo win13.hi 25000 win13.mT win13.skT = true :=
  skewCheck_of_vals shapeStats119_36_36_14 shapeRank87_119_36_36_14 shapeUG119_36_36_14_14 shapeUG119_36_36_14_14 (by decide +kernel)

theorem win13_skewU : skewCheck win13.lo win13.hi 25000 win13.mU win13.skU = true :=
  skewCheck_of_vals shapeStats204_62_62_23 shapeRank149_204_62_62_23 shapeUG204_62_62_23_23 shapeUG204_62_62_23_36 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (W := win13) (by decide) (by decide) (by decide) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11

end Koala7000.MiddleBanks
