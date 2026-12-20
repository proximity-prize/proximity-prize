import ProximityPrize.SubmissionLower.Device7039
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part15
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part17
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part19
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part21
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part25
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part28
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part29
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part11
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part12
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part14
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part5
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part6
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part9
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part16
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part4
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part10
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part24
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part27
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part3
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part13
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part2

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_1 : Device := ⟨⟨87,119,32,32,11,21,352⟩, 25000, 10⟩
theorem refitP3_1_checked3201_3349 : proved 3201 3349 refitP3_1 := by
  change skewCheck 3201 3349 25000 10 ⟨87,119,32,32,11,21,352⟩ = true
  exact skewCheck_of_vals projectionStats119_32_32_11 projectionRank87_119_32_32_11 projectionUG119_32_32_11_10 projectionUG119_32_32_11_21 (by decide +kernel)

def refitP3_2 : Device := ⟨⟨151,208,57,53,20,53,714⟩, 20000000, 20⟩
theorem refitP3_2_checked3201_3349 : proved 3201 3349 refitP3_2 := by
  change skewCheck 3201 3349 20000000 20 ⟨151,208,57,53,20,53,714⟩ = true
  exact skewCheck_of_vals projectionStats208_57_53_20 projectionRank151_208_57_53_20 projectionUG208_57_53_20_20 projectionUG208_57_53_20_53 (by decide +kernel)

def refitP3_3 : Device := ⟨⟨150,205,61,61,26,37,185⟩, 8500000, 20⟩
theorem refitP3_3_checked3201_3349 : proved 3201 3349 refitP3_3 := by
  change skewCheck 3201 3349 8500000 20 ⟨150,205,61,61,26,37,185⟩ = true
  exact skewCheck_of_vals projectionStats205_61_61_26 projectionRank150_205_61_61_26 projectionUG205_61_61_26_20 projectionUG205_61_61_26_37 (by decide +kernel)

def refitP3_4 : Device := ⟨⟨115,157,47,47,21,21,131⟩, 25000, 15⟩
theorem refitP3_4_checked3201_3349 : proved 3201 3349 refitP3_4 := by
  change skewCheck 3201 3349 25000 15 ⟨115,157,47,47,21,21,131⟩ = true
  exact skewCheck_of_vals projectionStats157_47_47_21 projectionRank115_157_47_47_21 projectionUG157_47_47_21_15 projectionUG157_47_47_21_21 (by decide +kernel)

def refitP3_5 : Device := ⟨⟨89,122,35,35,13,11,107⟩, 8500000, 11⟩
theorem refitP3_5_checked3201_3349 : proved 3201 3349 refitP3_5 := by
  change skewCheck 3201 3349 8500000 11 ⟨89,122,35,35,13,11,107⟩ = true
  exact skewCheck_of_vals projectionStats122_35_35_13 projectionRank89_122_35_35_13 projectionUG122_35_35_13_11 projectionUG122_35_35_13_11 (by decide +kernel)

def refitP3_6 : Device := ⟨⟨79,108,32,32,12,10,108⟩, 8500000, 10⟩
theorem refitP3_6_checked3201_3349 : proved 3201 3349 refitP3_6 := by
  change skewCheck 3201 3349 8500000 10 ⟨79,108,32,32,12,10,108⟩ = true
  exact skewCheck_of_vals projectionStats108_32_32_12 projectionRank79_108_32_32_12 projectionUG108_32_32_12_10 projectionUG108_32_32_12_10 (by decide +kernel)

def refitP3_7 : Device := ⟨⟨70,95,29,29,12,6,82⟩, 25000, 9⟩
theorem refitP3_7_checked3201_3349 : proved 3201 3349 refitP3_7 := by
  change skewCheck 3201 3349 25000 9 ⟨70,95,29,29,12,6,82⟩ = true
  exact skewCheck_of_vals projectionStats95_29_29_12 projectionRank70_95_29_29_12 projectionUG95_29_29_12_9 projectionUG95_29_29_12_6 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_8 : Device := ⟨⟨65,89,26,26,10,6,93⟩, 8500000, 8⟩
theorem refitP3_8_checked3201_3349 : proved 3201 3349 refitP3_8 := by
  change skewCheck 3201 3349 8500000 8 ⟨65,89,26,26,10,6,93⟩ = true
  exact skewCheck_of_vals projectionStats89_26_26_10 projectionRank65_89_26_26_10 projectionUG89_26_26_10_8 projectionUG89_26_26_10_6 (by decide +kernel)

def refitP3_9 : Device := ⟨⟨57,78,22,22,9,5,106⟩, 25000, 7⟩
theorem refitP3_9_checked3201_3349 : proved 3201 3349 refitP3_9 := by
  change skewCheck 3201 3349 25000 7 ⟨57,78,22,22,9,5,106⟩ = true
  exact skewCheck_of_vals projectionStats78_22_22_9 projectionRank57_78_22_22_9 projectionUG78_22_22_9_7 projectionUG78_22_22_9_5 (by decide +kernel)

def refitP3_10 : Device := ⟨⟨55,75,22,22,8,2,70⟩, 8500000, 7⟩
theorem refitP3_10_checked3201_3349 : proved 3201 3349 refitP3_10 := by
  change skewCheck 3201 3349 8500000 7 ⟨55,75,22,22,8,2,70⟩ = true
  exact skewCheck_of_vals projectionStats75_22_22_8 projectionRank55_75_22_22_8 projectionUG75_22_22_8_7 projectionUG75_22_22_8_2 (by decide +kernel)

def refitP3_11 : Device := ⟨⟨51,70,20,20,7,2,78⟩, 25000, 6⟩
theorem refitP3_11_checked3201_3349 : proved 3201 3349 refitP3_11 := by
  change skewCheck 3201 3349 25000 6 ⟨51,70,20,20,7,2,78⟩ = true
  exact skewCheck_of_vals projectionStats70_20_20_7 projectionRank51_70_20_20_7 projectionUG70_20_20_7_6 projectionUG70_20_20_7_2 (by decide +kernel)

def refitP3_12 : Device := ⟨⟨44,60,17,17,7,2,98⟩, 25000, 5⟩
theorem refitP3_12_checked3201_3349 : proved 3201 3349 refitP3_12 := by
  change skewCheck 3201 3349 25000 5 ⟨44,60,17,17,7,2,98⟩ = true
  exact skewCheck_of_vals projectionStats60_17_17_7 projectionRank44_60_17_17_7 projectionUG60_17_17_7_5 projectionUG60_17_17_7_2 (by decide +kernel)

def refitP3_13 : Device := ⟨⟨43,59,17,17,6,1,82⟩, 25000, 5⟩
theorem refitP3_13_checked3201_3349 : proved 3201 3349 refitP3_13 := by
  change skewCheck 3201 3349 25000 5 ⟨43,59,17,17,6,1,82⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_5 projectionUG59_17_17_6_1 (by decide +kernel)

def refitP3_14 : Device := ⟨⟨43,59,16,16,6,1,88⟩, 8500000, 5⟩
theorem refitP3_14_checked3201_3349 : proved 3201 3349 refitP3_14 := by
  change skewCheck 3201 3349 8500000 5 ⟨43,59,16,16,6,1,88⟩ = true
  exact skewCheck_of_vals projectionStats59_16_16_6 projectionRank43_59_16_16_6 projectionUG59_16_16_6_5 projectionUG59_16_16_6_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_15 : Device := ⟨⟨45,62,17,17,5,1,105⟩, 25000, 5⟩
theorem refitP3_15_checked3201_3349 : proved 3201 3349 refitP3_15 := by
  change skewCheck 3201 3349 25000 5 ⟨45,62,17,17,5,1,105⟩ = true
  exact skewCheck_of_vals projectionStats62_17_17_5 projectionRank45_62_17_17_5 projectionUG62_17_17_5_5 projectionUG62_17_17_5_1 (by decide +kernel)

def refitP3_16 : Device := ⟨⟨63,86,25,25,9,6,109⟩, 25000, 8⟩
theorem refitP3_16_checked3201_3349 : proved 3201 3349 refitP3_16 := by
  change skewCheck 3201 3349 25000 8 ⟨63,86,25,25,9,6,109⟩ = true
  exact skewCheck_of_vals projectionStats86_25_25_9 projectionRank63_86_25_25_9 projectionUG86_25_25_9_8 projectionUG86_25_25_9_6 (by decide +kernel)

def refitP3_17 : Device := ⟨⟨57,78,22,22,9,10,391⟩, 25000, 7⟩
theorem refitP3_17_checked3201_3349 : proved 3201 3349 refitP3_17 := by
  change skewCheck 3201 3349 25000 7 ⟨57,78,22,22,9,10,391⟩ = true
  exact skewCheck_of_vals projectionStats78_22_22_9 projectionRank57_78_22_22_9 projectionUG78_22_22_9_7 projectionUG78_22_22_9_10 (by decide +kernel)

def refitP3_18 : Device := ⟨⟨67,92,26,26,9,8,129⟩, 25000, 8⟩
theorem refitP3_18_checked3201_3349 : proved 3201 3349 refitP3_18 := by
  change skewCheck 3201 3349 25000 8 ⟨67,92,26,26,9,8,129⟩ = true
  exact skewCheck_of_vals projectionStats92_26_26_9 projectionRank67_92_26_26_9 projectionUG92_26_26_9_8 projectionUG92_26_26_9_8 (by decide +kernel)

def refitP3_19 : Device := ⟨⟨70,96,28,28,11,19,264⟩, 170, 2⟩
theorem refitP3_19_checked3201_3349 : proved 3201 3349 refitP3_19 := by
  change skewCheck 3201 3349 170 2 ⟨70,96,28,28,11,19,264⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP3_20 : Device := ⟨⟨146,199,62,62,27,30,123⟩, 455, 7⟩
theorem refitP3_20_checked3201_3349 : proved 3201 3349 refitP3_20 := by
  change skewCheck 3201 3349 455 7 ⟨146,199,62,62,27,30,123⟩ = true
  exact skewCheck_of_vals projectionStats199_62_62_27 projectionRank146_199_62_62_27 projectionUG199_62_62_27_7 projectionUG199_62_62_27_30 (by decide +kernel)

def refitP3_21 : Device := ⟨⟨115,157,47,47,21,23,119⟩, 455, 7⟩
theorem refitP3_21_checked3201_3349 : proved 3201 3349 refitP3_21 := by
  change skewCheck 3201 3349 455 7 ⟨115,157,47,47,21,23,119⟩ = true
  exact skewCheck_of_vals projectionStats157_47_47_21 projectionRank115_157_47_47_21 projectionUG157_47_47_21_7 projectionUG157_47_47_21_23 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_22 : Device := ⟨⟨64,88,26,26,10,8,89⟩, 170, 2⟩
theorem refitP3_22_checked3201_3349 : proved 3201 3349 refitP3_22 := by
  change skewCheck 3201 3349 170 2 ⟨64,88,26,26,10,8,89⟩ = true
  exact skewCheck_of_vals projectionStats88_26_26_10 projectionRank64_88_26_26_10 projectionUG88_26_26_10_2 projectionUG88_26_26_10_8 (by decide +kernel)

def refitP3_23 : Device := ⟨⟨55,75,22,22,8,4,73⟩, 170, 2⟩
theorem refitP3_23_checked3201_3349 : proved 3201 3349 refitP3_23 := by
  change skewCheck 3201 3349 170 2 ⟨55,75,22,22,8,4,73⟩ = true
  exact skewCheck_of_vals projectionStats75_22_22_8 projectionRank55_75_22_22_8 projectionUG75_22_22_8_2 projectionUG75_22_22_8_4 (by decide +kernel)

def refitP3_24 : Device := ⟨⟨50,68,20,20,7,2,63⟩, 170, 2⟩
theorem refitP3_24_checked3201_3349 : proved 3201 3349 refitP3_24 := by
  change skewCheck 3201 3349 170 2 ⟨50,68,20,20,7,2,63⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP3_25 : Device := ⟨⟨43,59,17,17,6,2,88⟩, 170, 2⟩
theorem refitP3_25_checked3201_3349 : proved 3201 3349 refitP3_25 := by
  change skewCheck 3201 3349 170 2 ⟨43,59,17,17,6,2,88⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_2 (by decide +kernel)

def refitP3_26 : Device := ⟨⟨45,62,17,17,5,2,124⟩, 170, 2⟩
theorem refitP3_26_checked3201_3349 : proved 3201 3349 refitP3_26 := by
  change skewCheck 3201 3349 170 2 ⟨45,62,17,17,5,2,124⟩ = true
  exact skewCheck_of_vals projectionStats62_17_17_5 projectionRank45_62_17_17_5 projectionUG62_17_17_5_2 projectionUG62_17_17_5_2 (by decide +kernel)

def refitP3_27 : Device := ⟨⟨41,56,16,16,5,1,92⟩, 170, 2⟩
theorem refitP3_27_checked3201_3349 : proved 3201 3349 refitP3_27 := by
  change skewCheck 3201 3349 170 2 ⟨41,56,16,16,5,1,92⟩ = true
  exact skewCheck_of_vals projectionStats56_16_16_5 projectionRank41_56_16_16_5 projectionUG56_16_16_5_2 projectionUG56_16_16_5_1 (by decide +kernel)

def refitP3_28 : Device := ⟨⟨40,55,15,15,5,1,98⟩, 170, 2⟩
theorem refitP3_28_checked3201_3349 : proved 3201 3349 refitP3_28 := by
  change skewCheck 3201 3349 170 2 ⟨40,55,15,15,5,1,98⟩ = true
  exact skewCheck_of_vals projectionStats55_15_15_5 projectionRank40_55_15_15_5 projectionUG55_15_15_5_2 projectionUG55_15_15_5_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_29 : Device := ⟨⟨38,52,15,15,5,1,114⟩, 56, 0⟩
theorem refitP3_29_checked3201_3349 : proved 3201 3349 refitP3_29 := by
  change skewCheck 3201 3349 56 0 ⟨38,52,15,15,5,1,114⟩ = true
  exact skewCheck_of_vals projectionStats52_15_15_5 projectionRank38_52_15_15_5 projectionUG52_15_15_5_0 projectionUG52_15_15_5_1 (by decide +kernel)

def refitP3_30 : Device := ⟨⟨53,73,21,21,7,4,89⟩, 170, 2⟩
theorem refitP3_30_checked3201_3349 : proved 3201 3349 refitP3_30 := by
  change skewCheck 3201 3349 170 2 ⟨53,73,21,21,7,4,89⟩ = true
  exact skewCheck_of_vals projectionStats73_21_21_7 projectionRank53_73_21_21_7 projectionUG73_21_21_7_2 projectionUG73_21_21_7_4 (by decide +kernel)

def refitP3_31 : Device := ⟨⟨52,71,21,21,8,9,220⟩, 170, 2⟩
theorem refitP3_31_checked3201_3349 : proved 3201 3349 refitP3_31 := by
  change skewCheck 3201 3349 170 2 ⟨52,71,21,21,8,9,220⟩ = true
  exact skewCheck_of_vals projectionStats71_21_21_8 projectionRank52_71_21_21_8 projectionUG71_21_21_8_2 projectionUG71_21_21_8_9 (by decide +kernel)

def refitP3_32 : Device := ⟨⟨63,86,25,25,9,8,100⟩, 170, 2⟩
theorem refitP3_32_checked3201_3349 : proved 3201 3349 refitP3_32 := by
  change skewCheck 3201 3349 170 2 ⟨63,86,25,25,9,8,100⟩ = true
  exact skewCheck_of_vals projectionStats86_25_25_9 projectionRank63_86_25_25_9 projectionUG86_25_25_9_2 projectionUG86_25_25_9_8 (by decide +kernel)

def refitP3_33 : Device := ⟨⟨70,96,28,28,11,19,237⟩, 182, 2⟩
theorem refitP3_33_checked3201_3349 : proved 3201 3349 refitP3_33 := by
  change skewCheck 3201 3349 182 2 ⟨70,96,28,28,11,19,237⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP3_34 : Device := ⟨⟨140,191,59,59,26,30,123⟩, 487, 7⟩
theorem refitP3_34_checked3201_3349 : proved 3201 3349 refitP3_34 := by
  change skewCheck 3201 3349 487 7 ⟨140,191,59,59,26,30,123⟩ = true
  exact skewCheck_of_vals projectionStats191_59_59_26 projectionRank140_191_59_59_26 projectionUG191_59_59_26_7 projectionUG191_59_59_26_30 (by decide +kernel)

def refitP3_35 : Device := ⟨⟨114,156,47,47,20,22,114⟩, 487, 7⟩
theorem refitP3_35_checked3201_3349 : proved 3201 3349 refitP3_35 := by
  change skewCheck 3201 3349 487 7 ⟨114,156,47,47,20,22,114⟩ = true
  exact skewCheck_of_vals projectionStats156_47_47_20 projectionRank114_156_47_47_20 projectionUG156_47_47_20_7 projectionUG156_47_47_20_22 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_36 : Device := ⟨⟨62,85,25,25,10,8,88⟩, 182, 2⟩
theorem refitP3_36_checked3201_3349 : proved 3201 3349 refitP3_36 := by
  change skewCheck 3201 3349 182 2 ⟨62,85,25,25,10,8,88⟩ = true
  exact skewCheck_of_vals projectionStats85_25_25_10 projectionRank62_85_25_25_10 projectionUG85_25_25_10_2 projectionUG85_25_25_10_8 (by decide +kernel)

def refitP3_37 : Device := ⟨⟨55,75,22,22,8,6,95⟩, 182, 2⟩
theorem refitP3_37_checked3201_3349 : proved 3201 3349 refitP3_37 := by
  change skewCheck 3201 3349 182 2 ⟨55,75,22,22,8,6,95⟩ = true
  exact skewCheck_of_vals projectionStats75_22_22_8 projectionRank55_75_22_22_8 projectionUG75_22_22_8_2 projectionUG75_22_22_8_6 (by decide +kernel)

def refitP3_38 : Device := ⟨⟨50,68,20,20,7,2,61⟩, 182, 2⟩
theorem refitP3_38_checked3201_3349 : proved 3201 3349 refitP3_38 := by
  change skewCheck 3201 3349 182 2 ⟨50,68,20,20,7,2,61⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP3_39 : Device := ⟨⟨43,59,17,17,6,2,85⟩, 182, 2⟩
theorem refitP3_39_checked3201_3349 : proved 3201 3349 refitP3_39 := by
  change skewCheck 3201 3349 182 2 ⟨43,59,17,17,6,2,85⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_2 (by decide +kernel)

def refitP3_40 : Device := ⟨⟨36,49,15,15,6,1,81⟩, 60, 0⟩
theorem refitP3_40_checked3201_3349 : proved 3201 3349 refitP3_40 := by
  change skewCheck 3201 3349 60 0 ⟨36,49,15,15,6,1,81⟩ = true
  exact skewCheck_of_vals projectionStats49_15_15_6 projectionRank36_49_15_15_6 projectionUG49_15_15_6_0 projectionUG49_15_15_6_1 (by decide +kernel)

def refitP3_41 : Device := ⟨⟨38,52,15,15,5,1,100⟩, 60, 0⟩
theorem refitP3_41_checked3201_3349 : proved 3201 3349 refitP3_41 := by
  change skewCheck 3201 3349 60 0 ⟨38,52,15,15,5,1,100⟩ = true
  exact skewCheck_of_vals projectionStats52_15_15_5 projectionRank38_52_15_15_5 projectionUG52_15_15_5_0 projectionUG52_15_15_5_1 (by decide +kernel)

def refitP3_42 : Device := ⟨⟨36,49,14,14,5,1,110⟩, 60, 0⟩
theorem refitP3_42_checked3201_3349 : proved 3201 3349 refitP3_42 := by
  change skewCheck 3201 3349 60 0 ⟨36,49,14,14,5,1,110⟩ = true
  exact skewCheck_of_vals projectionStats49_14_14_5 projectionRank36_49_14_14_5 projectionUG49_14_14_5_0 projectionUG49_14_14_5_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_43 : Device := ⟨⟨36,49,14,14,5,0,62⟩, 60, 0⟩
theorem refitP3_43_checked3201_3349 : proved 3201 3349 refitP3_43 := by
  change skewCheck 3201 3349 60 0 ⟨36,49,14,14,5,0,62⟩ = true
  exact skewCheck_of_vals projectionStats49_14_14_5 projectionRank36_49_14_14_5 projectionUG49_14_14_5_0 projectionUG49_14_14_5_0 (by decide +kernel)

def refitP3_44 : Device := ⟨⟨33,45,13,13,5,0,67⟩, 60, 0⟩
theorem refitP3_44_checked3201_3349 : proved 3201 3349 refitP3_44 := by
  change skewCheck 3201 3349 60 0 ⟨33,45,13,13,5,0,67⟩ = true
  exact skewCheck_of_vals projectionStats45_13_13_5 projectionRank33_45_13_13_5 projectionUG45_13_13_5_0 projectionUG45_13_13_5_0 (by decide +kernel)

def refitP3_45 : Device := ⟨⟨51,70,20,20,7,4,89⟩, 182, 2⟩
theorem refitP3_45_checked3201_3349 : proved 3201 3349 refitP3_45 := by
  change skewCheck 3201 3349 182 2 ⟨51,70,20,20,7,4,89⟩ = true
  exact skewCheck_of_vals projectionStats70_20_20_7 projectionRank51_70_20_20_7 projectionUG70_20_20_7_2 projectionUG70_20_20_7_4 (by decide +kernel)

def refitP3_46 : Device := ⟨⟨52,71,21,21,8,9,202⟩, 182, 2⟩
theorem refitP3_46_checked3201_3349 : proved 3201 3349 refitP3_46 := by
  change skewCheck 3201 3349 182 2 ⟨52,71,21,21,8,9,202⟩ = true
  exact skewCheck_of_vals projectionStats71_21_21_8 projectionRank52_71_21_21_8 projectionUG71_21_21_8_2 projectionUG71_21_21_8_9 (by decide +kernel)

def refitP3_47 : Device := ⟨⟨51,70,20,20,7,6,134⟩, 182, 2⟩
theorem refitP3_47_checked3201_3349 : proved 3201 3349 refitP3_47 := by
  change skewCheck 3201 3349 182 2 ⟨51,70,20,20,7,6,134⟩ = true
  exact skewCheck_of_vals projectionStats70_20_20_7 projectionRank51_70_20_20_7 projectionUG70_20_20_7_2 projectionUG70_20_20_7_6 (by decide +kernel)

def refitP3_48 : Device := ⟨⟨70,96,28,28,11,19,197⟩, 212, 2⟩
theorem refitP3_48_checked3201_3349 : proved 3201 3349 refitP3_48 := by
  change skewCheck 3201 3349 212 2 ⟨70,96,28,28,11,19,197⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP3_49 : Device := ⟨⟨140,191,59,59,26,27,111⟩, 567, 7⟩
theorem refitP3_49_checked3201_3349 : proved 3201 3349 refitP3_49 := by
  change skewCheck 3201 3349 567 7 ⟨140,191,59,59,26,27,111⟩ = true
  exact skewCheck_of_vals projectionStats191_59_59_26 projectionRank140_191_59_59_26 projectionUG191_59_59_26_7 projectionUG191_59_59_26_27 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP3_50 : Device := ⟨⟨115,157,48,48,19,19,99⟩, 212, 2⟩
theorem refitP3_50_checked3201_3349 : proved 3201 3349 refitP3_50 := by
  change skewCheck 3201 3349 212 2 ⟨115,157,48,48,19,19,99⟩ = true
  exact skewCheck_of_vals projectionStats157_48_48_19 projectionRank115_157_48_48_19 projectionUG157_48_48_19_2 projectionUG157_48_48_19_19 (by decide +kernel)

def refitP3_51 : Device := ⟨⟨63,86,25,25,9,8,89⟩, 212, 2⟩
theorem refitP3_51_checked3201_3349 : proved 3201 3349 refitP3_51 := by
  change skewCheck 3201 3349 212 2 ⟨63,86,25,25,9,8,89⟩ = true
  exact skewCheck_of_vals projectionStats86_25_25_9 projectionRank63_86_25_25_9 projectionUG86_25_25_9_2 projectionUG86_25_25_9_8 (by decide +kernel)

def refitP3_52 : Device := ⟨⟨55,75,21,21,7,6,111⟩, 212, 2⟩
theorem refitP3_52_checked3201_3349 : proved 3201 3349 refitP3_52 := by
  change skewCheck 3201 3349 212 2 ⟨55,75,21,21,7,6,111⟩ = true
  exact skewCheck_of_vals projectionStats75_21_21_7 projectionRank55_75_21_21_7 projectionUG75_21_21_7_2 projectionUG75_21_21_7_6 (by decide +kernel)

def refitP3_53 : Device := ⟨⟨44,60,17,17,7,2,69⟩, 212, 2⟩
theorem refitP3_53_checked3201_3349 : proved 3201 3349 refitP3_53 := by
  change skewCheck 3201 3349 212 2 ⟨44,60,17,17,7,2,69⟩ = true
  exact skewCheck_of_vals projectionStats60_17_17_7 projectionRank44_60_17_17_7 projectionUG60_17_17_7_2 projectionUG60_17_17_7_2 (by decide +kernel)

def refitP3_54 : Device := ⟨⟨38,52,15,15,6,1,65⟩, 70, 0⟩
theorem refitP3_54_checked3201_3349 : proved 3201 3349 refitP3_54 := by
  change skewCheck 3201 3349 70 0 ⟨38,52,15,15,6,1,65⟩ = true
  exact skewCheck_of_vals projectionStats52_15_15_6 projectionRank38_52_15_15_6 projectionUG52_15_15_6_0 projectionUG52_15_15_6_1 (by decide +kernel)

def refitP3_55 : Device := ⟨⟨36,49,14,14,5,1,88⟩, 70, 0⟩
theorem refitP3_55_checked3201_3349 : proved 3201 3349 refitP3_55 := by
  change skewCheck 3201 3349 70 0 ⟨36,49,14,14,5,1,88⟩ = true
  exact skewCheck_of_vals projectionStats49_14_14_5 projectionRank36_49_14_14_5 projectionUG49_14_14_5_0 projectionUG49_14_14_5_1 (by decide +kernel)

def refitP3_56 : Device := ⟨⟨33,45,13,13,5,0,58⟩, 70, 0⟩
theorem refitP3_56_checked3201_3349 : proved 3201 3349 refitP3_56 := by
  change skewCheck 3201 3349 70 0 ⟨33,45,13,13,5,0,58⟩ = true
  exact skewCheck_of_vals projectionStats45_13_13_5 projectionRank33_45_13_13_5 projectionUG45_13_13_5_0 projectionUG45_13_13_5_0 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece7
