import ProximityPrize.SubmissionLower.Device7039
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part16
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part18
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part20
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part27
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part28
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part29
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part11
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part13
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part14
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part15
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part17
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part9
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part19
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part21
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part23
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part10
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part5
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part6
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part7
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part25
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part30
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part3
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part8
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part12

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_1 : Device := ⟨⟨89,122,34,34,13,23,376⟩, 8500000, 11⟩
theorem refitP1_1_checked2901_3349 : proved 2901 3349 refitP1_1 := by
  change skewCheck 2901 3349 8500000 11 ⟨89,122,34,34,13,23,376⟩ = true
  exact skewCheck_of_vals projectionStats122_34_34_13 projectionRank89_122_34_34_13 projectionUG122_34_34_13_11 projectionUG122_34_34_13_23 (by decide +kernel)

def refitP1_2 : Device := ⟨⟨161,221,62,58,22,58,739⟩, 20000000, 22⟩
theorem refitP1_2_checked2901_3349 : proved 2901 3349 refitP1_2 := by
  change skewCheck 2901 3349 20000000 22 ⟨161,221,62,58,22,58,739⟩ = true
  exact skewCheck_of_vals projectionStats221_62_58_22 projectionRank161_221_62_58_22 projectionUG221_62_58_22_22 projectionUG221_62_58_22_58 (by decide +kernel)

def refitP1_3 : Device := ⟨⟨150,205,61,61,26,37,188⟩, 8500000, 20⟩
theorem refitP1_3_checked2901_3349 : proved 2901 3349 refitP1_3 := by
  change skewCheck 2901 3349 8500000 20 ⟨150,205,61,61,26,37,188⟩ = true
  exact skewCheck_of_vals projectionStats205_61_61_26 projectionRank150_205_61_61_26 projectionUG205_61_61_26_20 projectionUG205_61_61_26_37 (by decide +kernel)

def refitP1_4 : Device := ⟨⟨135,185,55,55,22,32,182⟩, 8500000, 18⟩
theorem refitP1_4_checked2901_3349 : proved 2901 3349 refitP1_4 := by
  change skewCheck 2901 3349 8500000 18 ⟨135,185,55,55,22,32,182⟩ = true
  exact skewCheck_of_vals projectionStats185_55_55_22 projectionRank135_185_55_55_22 projectionUG185_55_55_22_18 projectionUG185_55_55_22_32 (by decide +kernel)

def refitP1_5 : Device := ⟨⟨87,119,35,35,14,13,125⟩, 25000, 11⟩
theorem refitP1_5_checked2901_3349 : proved 2901 3349 refitP1_5 := by
  change skewCheck 2901 3349 25000 11 ⟨87,119,35,35,14,13,125⟩ = true
  exact skewCheck_of_vals projectionStats119_35_35_14 projectionRank87_119_35_35_14 projectionUG119_35_35_14_11 projectionUG119_35_35_14_13 (by decide +kernel)

def refitP1_6 : Device := ⟨⟨79,108,32,32,13,8,96⟩, 25000, 10⟩
theorem refitP1_6_checked2901_3349 : proved 2901 3349 refitP1_6 := by
  change skewCheck 2901 3349 25000 10 ⟨79,108,32,32,13,8,96⟩ = true
  exact skewCheck_of_vals projectionStats108_32_32_13 projectionRank79_108_32_32_13 projectionUG108_32_32_13_10 projectionUG108_32_32_13_8 (by decide +kernel)

def refitP1_7 : Device := ⟨⟨73,100,29,29,10,8,125⟩, 8500000, 9⟩
theorem refitP1_7_checked2901_3349 : proved 2901 3349 refitP1_7 := by
  change skewCheck 2901 3349 8500000 9 ⟨73,100,29,29,10,8,125⟩ = true
  exact skewCheck_of_vals projectionStats100_29_29_10 projectionRank73_100_29_29_10 projectionUG100_29_29_10_9 projectionUG100_29_29_10_8 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_8 : Device := ⟨⟨67,92,26,26,9,6,118⟩, 25000, 8⟩
theorem refitP1_8_checked2901_3349 : proved 2901 3349 refitP1_8 := by
  change skewCheck 2901 3349 25000 8 ⟨67,92,26,26,9,6,118⟩ = true
  exact skewCheck_of_vals projectionStats92_26_26_9 projectionRank67_92_26_26_9 projectionUG92_26_26_9_8 projectionUG92_26_26_9_6 (by decide +kernel)

def refitP1_9 : Device := ⟨⟨59,81,23,23,8,4,110⟩, 25000, 7⟩
theorem refitP1_9_checked2901_3349 : proved 2901 3349 refitP1_9 := by
  change skewCheck 2901 3349 25000 7 ⟨59,81,23,23,8,4,110⟩ = true
  exact skewCheck_of_vals projectionStats81_23_23_8 projectionRank59_81_23_23_8 projectionUG81_23_23_8_7 projectionUG81_23_23_8_4 (by decide +kernel)

def refitP1_10 : Device := ⟨⟨55,75,22,22,8,2,82⟩, 8500000, 7⟩
theorem refitP1_10_checked2901_3349 : proved 2901 3349 refitP1_10 := by
  change skewCheck 2901 3349 8500000 7 ⟨55,75,22,22,8,2,82⟩ = true
  exact skewCheck_of_vals projectionStats75_22_22_8 projectionRank55_75_22_22_8 projectionUG75_22_22_8_7 projectionUG75_22_22_8_2 (by decide +kernel)

def refitP1_11 : Device := ⟨⟨51,70,20,20,7,2,98⟩, 25000, 6⟩
theorem refitP1_11_checked2901_3349 : proved 2901 3349 refitP1_11 := by
  change skewCheck 2901 3349 25000 6 ⟨51,70,20,20,7,2,98⟩ = true
  exact skewCheck_of_vals projectionStats70_20_20_7 projectionRank51_70_20_20_7 projectionUG70_20_20_7_6 projectionUG70_20_20_7_2 (by decide +kernel)

def refitP1_12 : Device := ⟨⟨50,68,20,20,7,2,103⟩, 8500000, 6⟩
theorem refitP1_12_checked2901_3349 : proved 2901 3349 refitP1_12 := by
  change skewCheck 2901 3349 8500000 6 ⟨50,68,20,20,7,2,103⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_6 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP1_13 : Device := ⟨⟨64,88,26,26,10,5,95⟩, 25000, 8⟩
theorem refitP1_13_checked2901_3349 : proved 2901 3349 refitP1_13 := by
  change skewCheck 2901 3349 25000 8 ⟨64,88,26,26,10,5,95⟩ = true
  exact skewCheck_of_vals projectionStats88_26_26_10 projectionRank64_88_26_26_10 projectionUG88_26_26_10_8 projectionUG88_26_26_10_5 (by decide +kernel)

def refitP1_14 : Device := ⟨⟨77,106,28,28,11,13,220⟩, 8500000, 9⟩
theorem refitP1_14_checked2901_3349 : proved 2901 3349 refitP1_14 := by
  change skewCheck 2901 3349 8500000 9 ⟨77,106,28,28,11,13,220⟩ = true
  exact skewCheck_of_vals projectionStats106_28_28_11 projectionRank77_106_28_28_11 projectionUG106_28_28_11_9 projectionUG106_28_28_11_13 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_15 : Device := ⟨⟨74,101,29,29,12,10,129⟩, 25000, 9⟩
theorem refitP1_15_checked2901_3349 : proved 2901 3349 refitP1_15 := by
  change skewCheck 2901 3349 25000 9 ⟨74,101,29,29,12,10,129⟩ = true
  exact skewCheck_of_vals projectionStats101_29_29_12 projectionRank74_101_29_29_12 projectionUG101_29_29_12_9 projectionUG101_29_29_12_10 (by decide +kernel)

def refitP1_16 : Device := ⟨⟨140,191,59,59,26,25,124⟩, 343, 7⟩
theorem refitP1_16_checked2901_3349 : proved 2901 3349 refitP1_16 := by
  change skewCheck 2901 3349 343 7 ⟨140,191,59,59,26,25,124⟩ = true
  exact skewCheck_of_vals projectionStats191_59_59_26 projectionRank140_191_59_59_26 projectionUG191_59_59_26_7 projectionUG191_59_59_26_25 (by decide +kernel)

def refitP1_17 : Device := ⟨⟨101,138,41,41,17,16,118⟩, 343, 7⟩
theorem refitP1_17_checked2901_3349 : proved 2901 3349 refitP1_17 := by
  change skewCheck 2901 3349 343 7 ⟨101,138,41,41,17,16,118⟩ = true
  exact skewCheck_of_vals projectionStats138_41_41_17 projectionRank101_138_41_41_17 projectionUG138_41_41_17_7 projectionUG138_41_41_17_16 (by decide +kernel)

def refitP1_18 : Device := ⟨⟨90,123,38,38,16,13,109⟩, 343, 7⟩
theorem refitP1_18_checked2901_3349 : proved 2901 3349 refitP1_18 := by
  change skewCheck 2901 3349 343 7 ⟨90,123,38,38,16,13,109⟩ = true
  exact skewCheck_of_vals projectionStats123_38_38_16 projectionRank90_123_38_38_16 projectionUG123_38_38_16_7 projectionUG123_38_38_16_13 (by decide +kernel)

def refitP1_19 : Device := ⟨⟨84,115,35,35,14,11,107⟩, 128, 2⟩
theorem refitP1_19_checked2901_3349 : proved 2901 3349 refitP1_19 := by
  change skewCheck 2901 3349 128 2 ⟨84,115,35,35,14,11,107⟩ = true
  exact skewCheck_of_vals projectionStats115_35_35_14 projectionRank84_115_35_35_14 projectionUG115_35_35_14_2 projectionUG115_35_35_14_11 (by decide +kernel)

def refitP1_20 : Device := ⟨⟨70,95,29,29,12,8,98⟩, 128, 2⟩
theorem refitP1_20_checked2901_3349 : proved 2901 3349 refitP1_20 := by
  change skewCheck 2901 3349 128 2 ⟨70,95,29,29,12,8,98⟩ = true
  exact skewCheck_of_vals projectionStats95_29_29_12 projectionRank70_95_29_29_12 projectionUG95_29_29_12_2 projectionUG95_29_29_12_8 (by decide +kernel)

def refitP1_21 : Device := ⟨⟨62,85,25,25,10,5,88⟩, 128, 2⟩
theorem refitP1_21_checked2901_3349 : proved 2901 3349 refitP1_21 := by
  change skewCheck 2901 3349 128 2 ⟨62,85,25,25,10,5,88⟩ = true
  exact skewCheck_of_vals projectionStats85_25_25_10 projectionRank62_85_25_25_10 projectionUG85_25_25_10_2 projectionUG85_25_25_10_5 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_22 : Device := ⟨⟨54,74,22,22,8,4,105⟩, 128, 2⟩
theorem refitP1_22_checked2901_3349 : proved 2901 3349 refitP1_22 := by
  change skewCheck 2901 3349 128 2 ⟨54,74,22,22,8,4,105⟩ = true
  exact skewCheck_of_vals projectionStats74_22_22_8 projectionRank54_74_22_22_8 projectionUG74_22_22_8_2 projectionUG74_22_22_8_4 (by decide +kernel)

def refitP1_23 : Device := ⟨⟨50,68,20,20,7,2,88⟩, 128, 2⟩
theorem refitP1_23_checked2901_3349 : proved 2901 3349 refitP1_23 := by
  change skewCheck 2901 3349 128 2 ⟨50,68,20,20,7,2,88⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP1_24 : Device := ⟨⟨44,60,18,18,7,1,76⟩, 128, 2⟩
theorem refitP1_24_checked2901_3349 : proved 2901 3349 refitP1_24 := by
  change skewCheck 2901 3349 128 2 ⟨44,60,18,18,7,1,76⟩ = true
  exact skewCheck_of_vals projectionStats60_18_18_7 projectionRank44_60_18_18_7 projectionUG60_18_18_7_2 projectionUG60_18_18_7_1 (by decide +kernel)

def refitP1_25 : Device := ⟨⟨46,63,18,18,6,1,92⟩, 128, 2⟩
theorem refitP1_25_checked2901_3349 : proved 2901 3349 refitP1_25 := by
  change skewCheck 2901 3349 128 2 ⟨46,63,18,18,6,1,92⟩ = true
  exact skewCheck_of_vals projectionStats63_18_18_6 projectionRank46_63_18_18_6 projectionUG63_18_18_6_2 projectionUG63_18_18_6_1 (by decide +kernel)

def refitP1_26 : Device := ⟨⟨43,59,17,17,6,1,100⟩, 128, 2⟩
theorem refitP1_26_checked2901_3349 : proved 2901 3349 refitP1_26 := by
  change skewCheck 2901 3349 128 2 ⟨43,59,17,17,6,1,100⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_1 (by decide +kernel)

def refitP1_27 : Device := ⟨⟨43,59,16,16,6,1,115⟩, 128, 2⟩
theorem refitP1_27_checked2901_3349 : proved 2901 3349 refitP1_27 := by
  change skewCheck 2901 3349 128 2 ⟨43,59,16,16,6,1,115⟩ = true
  exact skewCheck_of_vals projectionStats59_16_16_6 projectionRank43_59_16_16_6 projectionUG59_16_16_6_2 projectionUG59_16_16_6_1 (by decide +kernel)

def refitP1_28 : Device := ⟨⟨42,58,16,16,6,1,116⟩, 128, 2⟩
theorem refitP1_28_checked2901_3349 : proved 2901 3349 refitP1_28 := by
  change skewCheck 2901 3349 128 2 ⟨42,58,16,16,6,1,116⟩ = true
  exact skewCheck_of_vals projectionStats58_16_16_6 projectionRank42_58_16_16_6 projectionUG58_16_16_6_2 projectionUG58_16_16_6_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_29 : Device := ⟨⟨60,82,24,24,9,11,386⟩, 128, 2⟩
theorem refitP1_29_checked2901_3349 : proved 2901 3349 refitP1_29 := by
  change skewCheck 2901 3349 128 2 ⟨60,82,24,24,9,11,386⟩ = true
  exact skewCheck_of_vals projectionStats82_24_24_9 projectionRank60_82_24_24_9 projectionUG82_24_24_9_2 projectionUG82_24_24_9_11 (by decide +kernel)

def refitP1_30 : Device := ⟨⟨63,86,25,25,9,8,154⟩, 128, 2⟩
theorem refitP1_30_checked2901_3349 : proved 2901 3349 refitP1_30 := by
  change skewCheck 2901 3349 128 2 ⟨63,86,25,25,9,8,154⟩ = true
  exact skewCheck_of_vals projectionStats86_25_25_9 projectionRank63_86_25_25_9 projectionUG86_25_25_9_2 projectionUG86_25_25_9_8 (by decide +kernel)

def refitP1_31 : Device := ⟨⟨70,96,28,28,11,19,334⟩, 182, 2⟩
theorem refitP1_31_checked2901_3349 : proved 2901 3349 refitP1_31 := by
  change skewCheck 2901 3349 182 2 ⟨70,96,28,28,11,19,334⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP1_32 : Device := ⟨⟨166,228,64,60,23,60,696⟩, 20000000, 23⟩
theorem refitP1_32_checked2901_3349 : proved 2901 3349 refitP1_32 := by
  change skewCheck 2901 3349 20000000 23 ⟨166,228,64,60,23,60,696⟩ = true
  exact skewCheck_of_vals projectionStats228_64_60_23 projectionRank166_228_64_60_23 projectionUG228_64_60_23_23 projectionUG228_64_60_23_60 (by decide +kernel)

def refitP1_33 : Device := ⟨⟨140,191,59,59,26,31,127⟩, 487, 7⟩
theorem refitP1_33_checked2901_3349 : proved 2901 3349 refitP1_33 := by
  change skewCheck 2901 3349 487 7 ⟨140,191,59,59,26,31,127⟩ = true
  exact skewCheck_of_vals projectionStats191_59_59_26 projectionRank140_191_59_59_26 projectionUG191_59_59_26_7 projectionUG191_59_59_26_31 (by decide +kernel)

def refitP1_34 : Device := ⟨⟨115,157,48,48,19,15,94⟩, 487, 7⟩
theorem refitP1_34_checked2901_3349 : proved 2901 3349 refitP1_34 := by
  change skewCheck 2901 3349 487 7 ⟨115,157,48,48,19,15,94⟩ = true
  exact skewCheck_of_vals projectionStats157_48_48_19 projectionRank115_157_48_48_19 projectionUG157_48_48_19_7 projectionUG157_48_48_19_15 (by decide +kernel)

def refitP1_35 : Device := ⟨⟨70,95,29,29,12,8,79⟩, 182, 2⟩
theorem refitP1_35_checked2901_3349 : proved 2901 3349 refitP1_35 := by
  change skewCheck 2901 3349 182 2 ⟨70,95,29,29,12,8,79⟩ = true
  exact skewCheck_of_vals projectionStats95_29_29_12 projectionRank70_95_29_29_12 projectionUG95_29_29_12_2 projectionUG95_29_29_12_8 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_36 : Device := ⟨⟨63,86,25,25,9,6,89⟩, 182, 2⟩
theorem refitP1_36_checked2901_3349 : proved 2901 3349 refitP1_36 := by
  change skewCheck 2901 3349 182 2 ⟨63,86,25,25,9,6,89⟩ = true
  exact skewCheck_of_vals projectionStats86_25_25_9 projectionRank63_86_25_25_9 projectionUG86_25_25_9_2 projectionUG86_25_25_9_6 (by decide +kernel)

def refitP1_37 : Device := ⟨⟨54,74,22,22,8,4,84⟩, 182, 2⟩
theorem refitP1_37_checked2901_3349 : proved 2901 3349 refitP1_37 := by
  change skewCheck 2901 3349 182 2 ⟨54,74,22,22,8,4,84⟩ = true
  exact skewCheck_of_vals projectionStats74_22_22_8 projectionRank54_74_22_22_8 projectionUG74_22_22_8_2 projectionUG74_22_22_8_4 (by decide +kernel)

def refitP1_38 : Device := ⟨⟨50,68,20,20,7,2,73⟩, 182, 2⟩
theorem refitP1_38_checked2901_3349 : proved 2901 3349 refitP1_38 := by
  change skewCheck 2901 3349 182 2 ⟨50,68,20,20,7,2,73⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP1_39 : Device := ⟨⟨48,66,18,18,6,2,104⟩, 182, 2⟩
theorem refitP1_39_checked2901_3349 : proved 2901 3349 refitP1_39 := by
  change skewCheck 2901 3349 182 2 ⟨48,66,18,18,6,2,104⟩ = true
  exact skewCheck_of_vals projectionStats66_18_18_6 projectionRank48_66_18_18_6 projectionUG66_18_18_6_2 projectionUG66_18_18_6_2 (by decide +kernel)

def refitP1_40 : Device := ⟨⟨43,59,17,17,6,1,81⟩, 182, 2⟩
theorem refitP1_40_checked2901_3349 : proved 2901 3349 refitP1_40 := by
  change skewCheck 2901 3349 182 2 ⟨43,59,17,17,6,1,81⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_1 (by decide +kernel)

def refitP1_41 : Device := ⟨⟨40,54,16,16,6,1,103⟩, 182, 2⟩
theorem refitP1_41_checked2901_3349 : proved 2901 3349 refitP1_41 := by
  change skewCheck 2901 3349 182 2 ⟨40,54,16,16,6,1,103⟩ = true
  exact skewCheck_of_vals projectionStats54_16_16_6 projectionRank40_54_16_16_6 projectionUG54_16_16_6_2 projectionUG54_16_16_6_1 (by decide +kernel)

def refitP1_42 : Device := ⟨⟨38,52,15,15,6,1,117⟩, 60, 0⟩
theorem refitP1_42_checked2901_3349 : proved 2901 3349 refitP1_42 := by
  change skewCheck 2901 3349 60 0 ⟨38,52,15,15,6,1,117⟩ = true
  exact skewCheck_of_vals projectionStats52_15_15_6 projectionRank38_52_15_15_6 projectionUG52_15_15_6_0 projectionUG52_15_15_6_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_43 : Device := ⟨⟨43,59,16,16,5,1,129⟩, 182, 2⟩
theorem refitP1_43_checked2901_3349 : proved 2901 3349 refitP1_43 := by
  change skewCheck 2901 3349 182 2 ⟨43,59,16,16,5,1,129⟩ = true
  exact skewCheck_of_vals projectionStats59_16_16_5 projectionRank43_59_16_16_5 projectionUG59_16_16_5_2 projectionUG59_16_16_5_1 (by decide +kernel)

def refitP1_44 : Device := ⟨⟨38,52,15,15,6,0,67⟩, 60, 0⟩
theorem refitP1_44_checked2901_3349 : proved 2901 3349 refitP1_44 := by
  change skewCheck 2901 3349 60 0 ⟨38,52,15,15,6,0,67⟩ = true
  exact skewCheck_of_vals projectionStats52_15_15_6 projectionRank38_52_15_15_6 projectionUG52_15_15_6_0 projectionUG52_15_15_6_0 (by decide +kernel)

def refitP1_45 : Device := ⟨⟨37,50,15,15,6,0,68⟩, 60, 0⟩
theorem refitP1_45_checked2901_3349 : proved 2901 3349 refitP1_45 := by
  change skewCheck 2901 3349 60 0 ⟨37,50,15,15,6,0,68⟩ = true
  exact skewCheck_of_vals projectionStats50_15_15_6 projectionRank37_50_15_15_6 projectionUG50_15_15_6_0 projectionUG50_15_15_6_0 (by decide +kernel)

def refitP1_46 : Device := ⟨⟨52,71,21,21,8,9,389⟩, 182, 2⟩
theorem refitP1_46_checked2901_3349 : proved 2901 3349 refitP1_46 := by
  change skewCheck 2901 3349 182 2 ⟨52,71,21,21,8,9,389⟩ = true
  exact skewCheck_of_vals projectionStats71_21_21_8 projectionRank52_71_21_21_8 projectionUG71_21_21_8_2 projectionUG71_21_21_8_9 (by decide +kernel)

def refitP1_47 : Device := ⟨⟨59,81,23,23,8,8,156⟩, 182, 2⟩
theorem refitP1_47_checked2901_3349 : proved 2901 3349 refitP1_47 := by
  change skewCheck 2901 3349 182 2 ⟨59,81,23,23,8,8,156⟩ = true
  exact skewCheck_of_vals projectionStats81_23_23_8 projectionRank59_81_23_23_8 projectionUG81_23_23_8_2 projectionUG81_23_23_8_8 (by decide +kernel)

def refitP1_48 : Device := ⟨⟨70,96,28,28,11,19,260⟩, 212, 2⟩
theorem refitP1_48_checked2901_3349 : proved 2901 3349 refitP1_48 := by
  change skewCheck 2901 3349 212 2 ⟨70,96,28,28,11,19,260⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP1_49 : Device := ⟨⟨140,191,59,59,26,29,117⟩, 567, 7⟩
theorem refitP1_49_checked2901_3349 : proved 2901 3349 refitP1_49 := by
  change skewCheck 2901 3349 567 7 ⟨140,191,59,59,26,29,117⟩ = true
  exact skewCheck_of_vals projectionStats191_59_59_26 projectionRank140_191_59_59_26 projectionUG191_59_59_26_7 projectionUG191_59_59_26_29 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP1_50 : Device := ⟨⟨115,157,48,48,19,21,108⟩, 212, 2⟩
theorem refitP1_50_checked2901_3349 : proved 2901 3349 refitP1_50 := by
  change skewCheck 2901 3349 212 2 ⟨115,157,48,48,19,21,108⟩ = true
  exact skewCheck_of_vals projectionStats157_48_48_19 projectionRank115_157_48_48_19 projectionUG157_48_48_19_2 projectionUG157_48_48_19_21 (by decide +kernel)

def refitP1_51 : Device := ⟨⟨65,89,26,26,11,8,85⟩, 212, 2⟩
theorem refitP1_51_checked2901_3349 : proved 2901 3349 refitP1_51 := by
  change skewCheck 2901 3349 212 2 ⟨65,89,26,26,11,8,85⟩ = true
  exact skewCheck_of_vals projectionStats89_26_26_11 projectionRank65_89_26_26_11 projectionUG89_26_26_11_2 projectionUG89_26_26_11_8 (by decide +kernel)

def refitP1_52 : Device := ⟨⟨56,76,23,23,9,4,69⟩, 212, 2⟩
theorem refitP1_52_checked2901_3349 : proved 2901 3349 refitP1_52 := by
  change skewCheck 2901 3349 212 2 ⟨56,76,23,23,9,4,69⟩ = true
  exact skewCheck_of_vals projectionStats76_23_23_9 projectionRank56_76_23_23_9 projectionUG76_23_23_9_2 projectionUG76_23_23_9_4 (by decide +kernel)

def refitP1_53 : Device := ⟨⟨55,75,21,21,7,3,82⟩, 212, 2⟩
theorem refitP1_53_checked2901_3349 : proved 2901 3349 refitP1_53 := by
  change skewCheck 2901 3349 212 2 ⟨55,75,21,21,7,3,82⟩ = true
  exact skewCheck_of_vals projectionStats75_21_21_7 projectionRank55_75_21_21_7 projectionUG75_21_21_7_2 projectionUG75_21_21_7_3 (by decide +kernel)

def refitP1_54 : Device := ⟨⟨50,68,20,20,7,2,69⟩, 212, 2⟩
theorem refitP1_54_checked2901_3349 : proved 2901 3349 refitP1_54 := by
  change skewCheck 2901 3349 212 2 ⟨50,68,20,20,7,2,69⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP1_55 : Device := ⟨⟨44,60,17,17,7,2,90⟩, 212, 2⟩
theorem refitP1_55_checked2901_3349 : proved 2901 3349 refitP1_55 := by
  change skewCheck 2901 3349 212 2 ⟨44,60,17,17,7,2,90⟩ = true
  exact skewCheck_of_vals projectionStats60_17_17_7 projectionRank44_60_17_17_7 projectionUG60_17_17_7_2 projectionUG60_17_17_7_2 (by decide +kernel)

def refitP1_56 : Device := ⟨⟨43,59,17,17,6,1,77⟩, 212, 2⟩
theorem refitP1_56_checked2901_3349 : proved 2901 3349 refitP1_56 := by
  change skewCheck 2901 3349 212 2 ⟨43,59,17,17,6,1,77⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece7
