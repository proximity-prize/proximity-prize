import ProximityPrize.SubmissionLower.Device7039
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part17
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part18
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part19
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part20
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part27
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part28
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part29
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part10
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part13
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part14
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part15
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part5
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part6
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part9
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part16
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part25
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part12
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part3
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part2
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part4
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part11
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part24
import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part30

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_1 : Device := ⟨⟨87,119,32,32,11,21,448⟩, 25000, 10⟩
theorem refitP4_1_checked3001_3349 : proved 3001 3349 refitP4_1 := by
  change skewCheck 3001 3349 25000 10 ⟨87,119,32,32,11,21,448⟩ = true
  exact skewCheck_of_vals projectionStats119_32_32_11 projectionRank87_119_32_32_11 projectionUG119_32_32_11_10 projectionUG119_32_32_11_21 (by decide +kernel)

def refitP4_2 : Device := ⟨⟨161,221,62,58,22,58,702⟩, 20000000, 22⟩
theorem refitP4_2_checked3001_3349 : proved 3001 3349 refitP4_2 := by
  change skewCheck 3001 3349 20000000 22 ⟨161,221,62,58,22,58,702⟩ = true
  exact skewCheck_of_vals projectionStats221_62_58_22 projectionRank161_221_62_58_22 projectionUG221_62_58_22_22 projectionUG221_62_58_22_58 (by decide +kernel)

def refitP4_3 : Device := ⟨⟨150,205,61,61,26,37,187⟩, 8500000, 20⟩
theorem refitP4_3_checked3001_3349 : proved 3001 3349 refitP4_3 := by
  change skewCheck 3001 3349 8500000 20 ⟨150,205,61,61,26,37,187⟩ = true
  exact skewCheck_of_vals projectionStats205_61_61_26 projectionRank150_205_61_61_26 projectionUG205_61_61_26_20 projectionUG205_61_61_26_37 (by decide +kernel)

def refitP4_4 : Device := ⟨⟨135,185,55,55,22,32,181⟩, 8500000, 18⟩
theorem refitP4_4_checked3001_3349 : proved 3001 3349 refitP4_4 := by
  change skewCheck 3001 3349 8500000 18 ⟨135,185,55,55,22,32,181⟩ = true
  exact skewCheck_of_vals projectionStats185_55_55_22 projectionRank135_185_55_55_22 projectionUG185_55_55_22_18 projectionUG185_55_55_22_32 (by decide +kernel)

def refitP4_5 : Device := ⟨⟨87,119,35,35,14,11,107⟩, 25000, 11⟩
theorem refitP4_5_checked3001_3349 : proved 3001 3349 refitP4_5 := by
  change skewCheck 3001 3349 25000 11 ⟨87,119,35,35,14,11,107⟩ = true
  exact skewCheck_of_vals projectionStats119_35_35_14 projectionRank87_119_35_35_14 projectionUG119_35_35_14_11 projectionUG119_35_35_14_11 (by decide +kernel)

def refitP4_6 : Device := ⟨⟨79,108,32,32,13,10,109⟩, 25000, 10⟩
theorem refitP4_6_checked3001_3349 : proved 3001 3349 refitP4_6 := by
  change skewCheck 3001 3349 25000 10 ⟨79,108,32,32,13,10,109⟩ = true
  exact skewCheck_of_vals projectionStats108_32_32_13 projectionRank79_108_32_32_13 projectionUG108_32_32_13_10 projectionUG108_32_32_13_10 (by decide +kernel)

def refitP4_7 : Device := ⟨⟨74,101,29,29,12,7,93⟩, 25000, 9⟩
theorem refitP4_7_checked3001_3349 : proved 3001 3349 refitP4_7 := by
  change skewCheck 3001 3349 25000 9 ⟨74,101,29,29,12,7,93⟩ = true
  exact skewCheck_of_vals projectionStats101_29_29_12 projectionRank74_101_29_29_12 projectionUG101_29_29_12_9 projectionUG101_29_29_12_7 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_8 : Device := ⟨⟨65,89,26,26,10,6,101⟩, 8500000, 8⟩
theorem refitP4_8_checked3001_3349 : proved 3001 3349 refitP4_8 := by
  change skewCheck 3001 3349 8500000 8 ⟨65,89,26,26,10,6,101⟩ = true
  exact skewCheck_of_vals projectionStats89_26_26_10 projectionRank65_89_26_26_10 projectionUG89_26_26_10_8 projectionUG89_26_26_10_6 (by decide +kernel)

def refitP4_9 : Device := ⟨⟨59,81,23,23,8,4,103⟩, 25000, 7⟩
theorem refitP4_9_checked3001_3349 : proved 3001 3349 refitP4_9 := by
  change skewCheck 3001 3349 25000 7 ⟨59,81,23,23,8,4,103⟩ = true
  exact skewCheck_of_vals projectionStats81_23_23_8 projectionRank59_81_23_23_8 projectionUG81_23_23_8_7 projectionUG81_23_23_8_4 (by decide +kernel)

def refitP4_10 : Device := ⟨⟨54,74,22,22,8,2,79⟩, 8500000, 7⟩
theorem refitP4_10_checked3001_3349 : proved 3001 3349 refitP4_10 := by
  change skewCheck 3001 3349 8500000 7 ⟨54,74,22,22,8,2,79⟩ = true
  exact skewCheck_of_vals projectionStats74_22_22_8 projectionRank54_74_22_22_8 projectionUG74_22_22_8_7 projectionUG74_22_22_8_2 (by decide +kernel)

def refitP4_11 : Device := ⟨⟨50,68,20,20,7,2,94⟩, 8500000, 6⟩
theorem refitP4_11_checked3001_3349 : proved 3001 3349 refitP4_11 := by
  change skewCheck 3001 3349 8500000 6 ⟨50,68,20,20,7,2,94⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_6 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP4_12 : Device := ⟨⟨44,60,17,17,7,1,83⟩, 25000, 5⟩
theorem refitP4_12_checked3001_3349 : proved 3001 3349 refitP4_12 := by
  change skewCheck 3001 3349 25000 5 ⟨44,60,17,17,7,1,83⟩ = true
  exact skewCheck_of_vals projectionStats60_17_17_7 projectionRank44_60_17_17_7 projectionUG60_17_17_7_5 projectionUG60_17_17_7_1 (by decide +kernel)

def refitP4_13 : Device := ⟨⟨43,59,17,17,6,1,101⟩, 25000, 5⟩
theorem refitP4_13_checked3001_3349 : proved 3001 3349 refitP4_13 := by
  change skewCheck 3001 3349 25000 5 ⟨43,59,17,17,6,1,101⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_5 projectionUG59_17_17_6_1 (by decide +kernel)

def refitP4_14 : Device := ⟨⟨67,92,26,26,9,6,111⟩, 25000, 8⟩
theorem refitP4_14_checked3001_3349 : proved 3001 3349 refitP4_14 := by
  change skewCheck 3001 3349 25000 8 ⟨67,92,26,26,9,6,111⟩ = true
  exact skewCheck_of_vals projectionStats92_26_26_9 projectionRank67_92_26_26_9 projectionUG92_26_26_9_8 projectionUG92_26_26_9_6 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_15 : Device := ⟨⟨67,92,26,26,9,11,328⟩, 25000, 9⟩
theorem refitP4_15_checked3001_3349 : proved 3001 3349 refitP4_15 := by
  change skewCheck 3001 3349 25000 9 ⟨67,92,26,26,9,11,328⟩ = true
  exact skewCheck_of_vals projectionStats92_26_26_9 projectionRank67_92_26_26_9 projectionUG92_26_26_9_9 projectionUG92_26_26_9_11 (by decide +kernel)

def refitP4_16 : Device := ⟨⟨73,100,29,29,10,9,133⟩, 8500000, 9⟩
theorem refitP4_16_checked3001_3349 : proved 3001 3349 refitP4_16 := by
  change skewCheck 3001 3349 8500000 9 ⟨73,100,29,29,10,9,133⟩ = true
  exact skewCheck_of_vals projectionStats100_29_29_10 projectionRank73_100_29_29_10 projectionUG100_29_29_10_9 projectionUG100_29_29_10_9 (by decide +kernel)

def refitP4_17 : Device := ⟨⟨70,96,28,28,11,19,292⟩, 182, 2⟩
theorem refitP4_17_checked3001_3349 : proved 3001 3349 refitP4_17 := by
  change skewCheck 3001 3349 182 2 ⟨70,96,28,28,11,19,292⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP4_18 : Device := ⟨⟨146,199,62,62,27,30,121⟩, 487, 7⟩
theorem refitP4_18_checked3001_3349 : proved 3001 3349 refitP4_18 := by
  change skewCheck 3001 3349 487 7 ⟨146,199,62,62,27,30,121⟩ = true
  exact skewCheck_of_vals projectionStats199_62_62_27 projectionRank146_199_62_62_27 projectionUG199_62_62_27_7 projectionUG199_62_62_27_30 (by decide +kernel)

def refitP4_19 : Device := ⟨⟨115,157,47,47,21,23,119⟩, 487, 7⟩
theorem refitP4_19_checked3001_3349 : proved 3001 3349 refitP4_19 := by
  change skewCheck 3001 3349 487 7 ⟨115,157,47,47,21,23,119⟩ = true
  exact skewCheck_of_vals projectionStats157_47_47_21 projectionRank115_157_47_47_21 projectionUG157_47_47_21_7 projectionUG157_47_47_21_23 (by decide +kernel)

def refitP4_20 : Device := ⟨⟨70,95,29,29,12,7,71⟩, 182, 2⟩
theorem refitP4_20_checked3001_3349 : proved 3001 3349 refitP4_20 := by
  change skewCheck 3001 3349 182 2 ⟨70,95,29,29,12,7,71⟩ = true
  exact skewCheck_of_vals projectionStats95_29_29_12 projectionRank70_95_29_29_12 projectionUG95_29_29_12_2 projectionUG95_29_29_12_7 (by decide +kernel)

def refitP4_21 : Device := ⟨⟨64,88,26,26,10,6,76⟩, 182, 2⟩
theorem refitP4_21_checked3001_3349 : proved 3001 3349 refitP4_21 := by
  change skewCheck 3001 3349 182 2 ⟨64,88,26,26,10,6,76⟩ = true
  exact skewCheck_of_vals projectionStats88_26_26_10 projectionRank64_88_26_26_10 projectionUG88_26_26_10_2 projectionUG88_26_26_10_6 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_22 : Device := ⟨⟨57,78,23,23,8,6,104⟩, 182, 2⟩
theorem refitP4_22_checked3001_3349 : proved 3001 3349 refitP4_22 := by
  change skewCheck 3001 3349 182 2 ⟨57,78,23,23,8,6,104⟩ = true
  exact skewCheck_of_vals projectionStats78_23_23_8 projectionRank57_78_23_23_8 projectionUG78_23_23_8_2 projectionUG78_23_23_8_6 (by decide +kernel)

def refitP4_23 : Device := ⟨⟨51,70,20,20,7,4,104⟩, 182, 2⟩
theorem refitP4_23_checked3001_3349 : proved 3001 3349 refitP4_23 := by
  change skewCheck 3001 3349 182 2 ⟨51,70,20,20,7,4,104⟩ = true
  exact skewCheck_of_vals projectionStats70_20_20_7 projectionRank51_70_20_20_7 projectionUG70_20_20_7_2 projectionUG70_20_20_7_4 (by decide +kernel)

def refitP4_24 : Device := ⟨⟨50,68,20,20,7,2,69⟩, 182, 2⟩
theorem refitP4_24_checked3001_3349 : proved 3001 3349 refitP4_24 := by
  change skewCheck 3001 3349 182 2 ⟨50,68,20,20,7,2,69⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_2 (by decide +kernel)

def refitP4_25 : Device := ⟨⟨44,60,17,17,7,2,87⟩, 182, 2⟩
theorem refitP4_25_checked3001_3349 : proved 3001 3349 refitP4_25 := by
  change skewCheck 3001 3349 182 2 ⟨44,60,17,17,7,2,87⟩ = true
  exact skewCheck_of_vals projectionStats60_17_17_7 projectionRank44_60_17_17_7 projectionUG60_17_17_7_2 projectionUG60_17_17_7_2 (by decide +kernel)

def refitP4_26 : Device := ⟨⟨43,59,17,17,6,1,74⟩, 182, 2⟩
theorem refitP4_26_checked3001_3349 : proved 3001 3349 refitP4_26 := by
  change skewCheck 3001 3349 182 2 ⟨43,59,17,17,6,1,74⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_1 (by decide +kernel)

def refitP4_27 : Device := ⟨⟨40,54,16,16,6,1,89⟩, 182, 2⟩
theorem refitP4_27_checked3001_3349 : proved 3001 3349 refitP4_27 := by
  change skewCheck 3001 3349 182 2 ⟨40,54,16,16,6,1,89⟩ = true
  exact skewCheck_of_vals projectionStats54_16_16_6 projectionRank40_54_16_16_6 projectionUG54_16_16_6_2 projectionUG54_16_16_6_1 (by decide +kernel)

def refitP4_28 : Device := ⟨⟨43,59,16,16,5,1,109⟩, 182, 2⟩
theorem refitP4_28_checked3001_3349 : proved 3001 3349 refitP4_28 := by
  change skewCheck 3001 3349 182 2 ⟨43,59,16,16,5,1,109⟩ = true
  exact skewCheck_of_vals projectionStats59_16_16_5 projectionRank43_59_16_16_5 projectionUG59_16_16_5_2 projectionUG59_16_16_5_1 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_29 : Device := ⟨⟨41,56,16,16,5,1,117⟩, 182, 2⟩
theorem refitP4_29_checked3001_3349 : proved 3001 3349 refitP4_29 := by
  change skewCheck 3001 3349 182 2 ⟨41,56,16,16,5,1,117⟩ = true
  exact skewCheck_of_vals projectionStats56_16_16_5 projectionRank41_56_16_16_5 projectionUG56_16_16_5_2 projectionUG56_16_16_5_1 (by decide +kernel)

def refitP4_30 : Device := ⟨⟨36,49,15,15,6,0,61⟩, 60, 0⟩
theorem refitP4_30_checked3001_3349 : proved 3001 3349 refitP4_30 := by
  change skewCheck 3001 3349 60 0 ⟨36,49,15,15,6,0,61⟩ = true
  exact skewCheck_of_vals projectionStats49_15_15_6 projectionRank36_49_15_15_6 projectionUG49_15_15_6_0 projectionUG49_15_15_6_0 (by decide +kernel)

def refitP4_31 : Device := ⟨⟨40,55,15,15,5,1,128⟩, 182, 2⟩
theorem refitP4_31_checked3001_3349 : proved 3001 3349 refitP4_31 := by
  change skewCheck 3001 3349 182 2 ⟨40,55,15,15,5,1,128⟩ = true
  exact skewCheck_of_vals projectionStats55_15_15_5 projectionRank40_55_15_15_5 projectionUG55_15_15_5_2 projectionUG55_15_15_5_1 (by decide +kernel)

def refitP4_32 : Device := ⟨⟨54,74,22,22,8,4,79⟩, 182, 2⟩
theorem refitP4_32_checked3001_3349 : proved 3001 3349 refitP4_32 := by
  change skewCheck 3001 3349 182 2 ⟨54,74,22,22,8,4,79⟩ = true
  exact skewCheck_of_vals projectionStats74_22_22_8 projectionRank54_74_22_22_8 projectionUG74_22_22_8_2 projectionUG74_22_22_8_4 (by decide +kernel)

def refitP4_33 : Device := ⟨⟨52,71,21,21,8,9,293⟩, 182, 2⟩
theorem refitP4_33_checked3001_3349 : proved 3001 3349 refitP4_33 := by
  change skewCheck 3001 3349 182 2 ⟨52,71,21,21,8,9,293⟩ = true
  exact skewCheck_of_vals projectionStats71_21_21_8 projectionRank52_71_21_21_8 projectionUG71_21_21_8_2 projectionUG71_21_21_8_9 (by decide +kernel)

def refitP4_34 : Device := ⟨⟨59,81,23,23,8,8,141⟩, 182, 2⟩
theorem refitP4_34_checked3001_3349 : proved 3001 3349 refitP4_34 := by
  change skewCheck 3001 3349 182 2 ⟨59,81,23,23,8,8,141⟩ = true
  exact skewCheck_of_vals projectionStats81_23_23_8 projectionRank59_81_23_23_8 projectionUG81_23_23_8_2 projectionUG81_23_23_8_8 (by decide +kernel)

def refitP4_35 : Device := ⟨⟨140,191,59,59,26,29,117⟩, 567, 7⟩
theorem refitP4_35_checked3001_3349 : proved 3001 3349 refitP4_35 := by
  change skewCheck 3001 3349 567 7 ⟨140,191,59,59,26,29,117⟩ = true
  exact skewCheck_of_vals projectionStats191_59_59_26 projectionRank140_191_59_59_26 projectionUG191_59_59_26_7 projectionUG191_59_59_26_29 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_36 : Device := ⟨⟨115,157,48,48,19,21,107⟩, 212, 2⟩
theorem refitP4_36_checked3001_3349 : proved 3001 3349 refitP4_36 := by
  change skewCheck 3001 3349 212 2 ⟨115,157,48,48,19,21,107⟩ = true
  exact skewCheck_of_vals projectionStats157_48_48_19 projectionRank115_157_48_48_19 projectionUG157_48_48_19_2 projectionUG157_48_48_19_21 (by decide +kernel)

def refitP4_37 : Device := ⟨⟨73,100,29,29,10,12,116⟩, 212, 2⟩
theorem refitP4_37_checked3001_3349 : proved 3001 3349 refitP4_37 := by
  change skewCheck 3001 3349 212 2 ⟨73,100,29,29,10,12,116⟩ = true
  exact skewCheck_of_vals projectionStats100_29_29_10 projectionRank73_100_29_29_10 projectionUG100_29_29_10_2 projectionUG100_29_29_10_12 (by decide +kernel)

def refitP4_38 : Device := ⟨⟨55,75,22,22,8,4,74⟩, 212, 2⟩
theorem refitP4_38_checked3001_3349 : proved 3001 3349 refitP4_38 := by
  change skewCheck 3001 3349 212 2 ⟨55,75,22,22,8,4,74⟩ = true
  exact skewCheck_of_vals projectionStats75_22_22_8 projectionRank55_75_22_22_8 projectionUG75_22_22_8_2 projectionUG75_22_22_8_4 (by decide +kernel)

def refitP4_39 : Device := ⟨⟨43,59,17,17,6,2,98⟩, 212, 2⟩
theorem refitP4_39_checked3001_3349 : proved 3001 3349 refitP4_39 := by
  change skewCheck 3001 3349 212 2 ⟨43,59,17,17,6,2,98⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_2 projectionUG59_17_17_6_2 (by decide +kernel)

def refitP4_40 : Device := ⟨⟨41,56,16,16,5,1,103⟩, 70, 0⟩
theorem refitP4_40_checked3001_3349 : proved 3001 3349 refitP4_40 := by
  change skewCheck 3001 3349 70 0 ⟨41,56,16,16,5,1,103⟩ = true
  exact skewCheck_of_vals projectionStats56_16_16_5 projectionRank41_56_16_16_5 projectionUG56_16_16_5_0 projectionUG56_16_16_5_1 (by decide +kernel)

def refitP4_41 : Device := ⟨⟨70,96,28,28,11,19,234⟩, 212, 2⟩
theorem refitP4_41_checked3001_3349 : proved 3001 3349 refitP4_41 := by
  change skewCheck 3001 3349 212 2 ⟨70,96,28,28,11,19,234⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP4_42 : Device := ⟨⟨51,70,20,20,7,3,79⟩, 212, 2⟩
theorem refitP4_42_checked3001_3349 : proved 3001 3349 refitP4_42 := by
  change skewCheck 3001 3349 212 2 ⟨51,70,20,20,7,3,79⟩ = true
  exact skewCheck_of_vals projectionStats70_20_20_7 projectionRank51_70_20_20_7 projectionUG70_20_20_7_2 projectionUG70_20_20_7_3 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_43 : Device := ⟨⟨52,71,21,21,8,9,276⟩, 189, 2⟩
theorem refitP4_43_checked3001_3349 : proved 3001 3349 refitP4_43 := by
  change skewCheck 3001 3349 189 2 ⟨52,71,21,21,8,9,276⟩ = true
  exact skewCheck_of_vals projectionStats71_21_21_8 projectionRank52_71_21_21_8 projectionUG71_21_21_8_2 projectionUG71_21_21_8_9 (by decide +kernel)

def refitP4_44 : Device := ⟨⟨63,86,25,25,9,8,98⟩, 212, 2⟩
theorem refitP4_44_checked3001_3349 : proved 3001 3349 refitP4_44 := by
  change skewCheck 3001 3349 212 2 ⟨63,86,25,25,9,8,98⟩ = true
  exact skewCheck_of_vals projectionStats86_25_25_9 projectionRank63_86_25_25_9 projectionUG86_25_25_9_2 projectionUG86_25_25_9_8 (by decide +kernel)

def refitP4_45 : Device := ⟨⟨135,185,55,55,22,33,134⟩, 687, 7⟩
theorem refitP4_45_checked3001_3349 : proved 3001 3349 refitP4_45 := by
  change skewCheck 3001 3349 687 7 ⟨135,185,55,55,22,33,134⟩ = true
  exact skewCheck_of_vals projectionStats185_55_55_22 projectionRank135_185_55_55_22 projectionUG185_55_55_22_7 projectionUG185_55_55_22_33 (by decide +kernel)

def refitP4_46 : Device := ⟨⟨64,88,26,26,10,10,96⟩, 257, 2⟩
theorem refitP4_46_checked3001_3349 : proved 3001 3349 refitP4_46 := by
  change skewCheck 3001 3349 257 2 ⟨64,88,26,26,10,10,96⟩ = true
  exact skewCheck_of_vals projectionStats88_26_26_10 projectionRank64_88_26_26_10 projectionUG88_26_26_10_2 projectionUG88_26_26_10_10 (by decide +kernel)

def refitP4_47 : Device := ⟨⟨50,68,20,20,7,4,91⟩, 257, 2⟩
theorem refitP4_47_checked3001_3349 : proved 3001 3349 refitP4_47 := by
  change skewCheck 3001 3349 257 2 ⟨50,68,20,20,7,4,91⟩ = true
  exact skewCheck_of_vals projectionStats68_20_20_7 projectionRank50_68_20_20_7 projectionUG68_20_20_7_2 projectionUG68_20_20_7_4 (by decide +kernel)

def refitP4_48 : Device := ⟨⟨36,49,15,15,6,1,73⟩, 83, 0⟩
theorem refitP4_48_checked3001_3349 : proved 3001 3349 refitP4_48 := by
  change skewCheck 3001 3349 83 0 ⟨36,49,15,15,6,1,73⟩ = true
  exact skewCheck_of_vals projectionStats49_15_15_6 projectionRank36_49_15_15_6 projectionUG49_15_15_6_0 projectionUG49_15_15_6_1 (by decide +kernel)

def refitP4_49 : Device := ⟨⟨33,45,13,13,5,0,63⟩, 85, 0⟩
theorem refitP4_49_checked3001_3349 : proved 3001 3349 refitP4_49 := by
  change skewCheck 3001 3349 85 0 ⟨33,45,13,13,5,0,63⟩ = true
  exact skewCheck_of_vals projectionStats45_13_13_5 projectionRank33_45_13_13_5 projectionUG45_13_13_5_0 projectionUG45_13_13_5_0 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP4_50 : Device := ⟨⟨70,96,28,28,11,19,193⟩, 257, 2⟩
theorem refitP4_50_checked3001_3349 : proved 3001 3349 refitP4_50 := by
  change skewCheck 3001 3349 257 2 ⟨70,96,28,28,11,19,193⟩ = true
  exact skewCheck_of_vals projectionStats96_28_28_11 projectionRank70_96_28_28_11 projectionUG96_28_28_11_2 projectionUG96_28_28_11_19 (by decide +kernel)

def refitP4_51 : Device := ⟨⟨43,59,17,17,6,2,80⟩, 85, 0⟩
theorem refitP4_51_checked3001_3349 : proved 3001 3349 refitP4_51 := by
  change skewCheck 3001 3349 85 0 ⟨43,59,17,17,6,2,80⟩ = true
  exact skewCheck_of_vals projectionStats59_17_17_6 projectionRank43_59_17_17_6 projectionUG59_17_17_6_0 projectionUG59_17_17_6_2 (by decide +kernel)

def refitP4_52 : Device := ⟨⟨52,71,21,21,8,9,250⟩, 85, 0⟩
theorem refitP4_52_checked3001_3349 : proved 3001 3349 refitP4_52 := by
  change skewCheck 3001 3349 85 0 ⟨52,71,21,21,8,9,250⟩ = true
  exact skewCheck_of_vals projectionStats71_21_21_8 projectionRank52_71_21_21_8 projectionUG71_21_21_8_0 projectionUG71_21_21_8_9 (by decide +kernel)

def refitP4_53 : Device := ⟨⟨59,81,23,23,8,8,114⟩, 257, 2⟩
theorem refitP4_53_checked3001_3349 : proved 3001 3349 refitP4_53 := by
  change skewCheck 3001 3349 257 2 ⟨59,81,23,23,8,8,114⟩ = true
  exact skewCheck_of_vals projectionStats81_23_23_8 projectionRank59_81_23_23_8 projectionUG81_23_23_8_2 projectionUG81_23_23_8_8 (by decide +kernel)

def refitP4_54 : Device := ⟨⟨169,231,70,70,29,99,526⟩, 599, 5⟩
theorem refitP4_54_checked3001_3349 : proved 3001 3349 refitP4_54 := by
  change skewCheck 3001 3349 599 5 ⟨169,231,70,70,29,99,526⟩ = true
  exact skewCheck_of_vals projectionStats231_70_70_29 projectionRank169_231_70_70_29 projectionUG231_70_70_29_5 projectionUG231_70_70_29_99 (by decide +kernel)

def refitP4_55 : Device := ⟨⟨169,231,70,70,29,70,205⟩, 599, 5⟩
theorem refitP4_55_checked3001_3349 : proved 3001 3349 refitP4_55 := by
  change skewCheck 3001 3349 599 5 ⟨169,231,70,70,29,70,205⟩ = true
  exact skewCheck_of_vals projectionStats231_70_70_29 projectionRank169_231_70_70_29 projectionUG231_70_70_29_5 projectionUG231_70_70_29_70 (by decide +kernel)

def refitP4_56 : Device := ⟨⟨114,156,47,47,20,24,99⟩, 302, 2⟩
theorem refitP4_56_checked3001_3349 : proved 3001 3349 refitP4_56 := by
  change skewCheck 3001 3349 302 2 ⟨114,156,47,47,20,24,99⟩ = true
  exact skewCheck_of_vals projectionStats156_47_47_20 projectionRank114_156_47_47_20 projectionUG156_47_47_20_2 projectionUG156_47_47_20_24 (by decide +kernel)


end Koala7039.Projection.Cases

end BundlePiece7
