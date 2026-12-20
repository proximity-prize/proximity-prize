import ProximityPrize.SubmissionLower.Slab7049
import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G7
import ProximityPrize.SubmissionLower.Main7049G9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049.Lift
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7039.Projection (Device proved)
open Koala7049.Facts
private def e3281x0 : Device := ⟨⟨88,121,33,33,14,19,466⟩,250000,14⟩
private theorem he3281x0 : proved 3281 3509 e3281x0 := paired (lo:=3281) (hi:=3509) dat88_121_33_14 sav121_33_14_14_250000 sav121_33_14_19_466 (by decide +kernel)
private def e3281x1 : Device := ⟨⟨39,53,16,16,8,1,103⟩,69,1⟩
private theorem he3281x1 : proved 3281 3509 e3281x1 := paired (lo:=3281) (hi:=3509) dat39_53_16_8 sav53_16_8_1_69 sav53_16_8_1_103 (by decide +kernel)
private def e3281x2 : Device := ⟨⟨42,57,17,17,8,1,82⟩,104,2⟩
private theorem he3281x2 : proved 3281 3509 e3281x2 := paired (lo:=3281) (hi:=3509) dat42_57_17_8 sav57_17_8_2_104 sav57_17_8_1_82 (by decide +kernel)
private def e3281x3 : Device := ⟨⟨46,63,19,19,9,2,87⟩,104,2⟩
private theorem he3281x3 : proved 3281 3509 e3281x3 := paired (lo:=3281) (hi:=3509) dat46_63_19_9 sav63_19_9_2_104 sav63_19_9_2_87 (by decide +kernel)
private def e3281x4 : Device := ⟨⟨50,68,21,21,10,3,91⟩,104,2⟩
private theorem he3281x4 : proved 3281 3509 e3281x4 := paired (lo:=3281) (hi:=3509) dat50_68_21_10 sav68_21_10_2_104 sav68_21_10_3_91 (by decide +kernel)
private def e3281x5 : Device := ⟨⟨58,79,24,24,11,5,103⟩,104,2⟩
private theorem he3281x5 : proved 3281 3509 e3281x5 := paired (lo:=3281) (hi:=3509) dat58_79_24_11 sav79_24_11_2_104 sav79_24_11_5_103 (by decide +kernel)
private def e3281x6 : Device := ⟨⟨66,90,28,28,13,7,109⟩,104,2⟩
private theorem he3281x6 : proved 3281 3509 e3281x6 := paired (lo:=3281) (hi:=3509) dat66_90_28_13 sav90_28_13_2_104 sav90_28_13_7_109 (by decide +kernel)
private def e3281x7 : Device := ⟨⟨76,103,33,33,15,9,115⟩,104,2⟩
private theorem he3281x7 : proved 3281 3509 e3281x7 := paired (lo:=3281) (hi:=3509) dat76_103_33_15 sav103_33_15_2_104 sav103_33_15_9_115 (by decide +kernel)
private def e3281x8 : Device := ⟨⟨96,132,36,36,16,20,368⟩,250000,16⟩
private theorem he3281x8 : proved 3281 3509 e3281x8 := paired (lo:=3281) (hi:=3509) dat96_132_36_16 sav132_36_16_16_250000 sav132_36_16_20_368 (by decide +kernel)
private def e3281x9 : Device := ⟨⟨31,42,12,12,6,0,80⟩,67,0⟩
private theorem he3281x9 : proved 3281 3509 e3281x9 := paired (lo:=3281) (hi:=3509) dat31_42_12_6 sav42_12_6_0_67 sav42_12_6_0_80 (by decide +kernel)
private def e3281x10 : Device := ⟨⟨35,48,14,14,6,1,89⟩,135,1⟩
private theorem he3281x10 : proved 3281 3509 e3281x10 := paired (lo:=3281) (hi:=3509) dat35_48_14_6 sav48_14_6_1_135 sav48_14_6_1_89 (by decide +kernel)
private def e3281x11 : Device := ⟨⟨39,53,16,16,7,2,86⟩,135,1⟩
private theorem he3281x11 : proved 3281 3509 e3281x11 := paired (lo:=3281) (hi:=3509) dat39_53_16_7 sav53_16_7_1_135 sav53_16_7_2_86 (by decide +kernel)
private def e3281x12 : Device := ⟨⟨45,61,18,18,8,3,78⟩,135,1⟩
private theorem he3281x12 : proved 3281 3509 e3281x12 := paired (lo:=3281) (hi:=3509) dat45_61_18_8 sav61_18_8_1_135 sav61_18_8_3_78 (by decide +kernel)
private def e3281x13 : Device := ⟨⟨53,72,22,22,10,5,76⟩,135,1⟩
private theorem he3281x13 : proved 3281 3509 e3281x13 := paired (lo:=3281) (hi:=3509) dat53_72_22_10 sav72_22_10_1_135 sav72_22_10_5_76 (by decide +kernel)
private def e3281x14 : Device := ⟨⟨63,86,26,26,12,9,94⟩,203,2⟩
private theorem he3281x14 : proved 3281 3509 e3281x14 := paired (lo:=3281) (hi:=3509) dat63_86_26_12 sav86_26_12_2_203 sav86_26_12_9_94 (by decide +kernel)
private def e3281x15 : Device := ⟨⟨74,101,31,31,14,13,101⟩,203,2⟩
private theorem he3281x15 : proved 3281 3509 e3281x15 := paired (lo:=3281) (hi:=3509) dat74_101_31_14 sav101_31_14_2_203 sav101_31_14_13_101 (by decide +kernel)
private def e3281x16 : Device := ⟨⟨98,135,37,37,16,21,351⟩,111156,16⟩
private theorem he3281x16 : proved 3281 3509 e3281x16 := paired (lo:=3281) (hi:=3509) dat98_135_37_16 sav135_37_16_16_111156 sav135_37_16_21_351 (by decide +kernel)
private def e3281x17 : Device := ⟨⟨27,37,10,10,5,0,107⟩,130,0⟩
private theorem he3281x17 : proved 3281 3509 e3281x17 := paired (lo:=3281) (hi:=3509) dat27_37_10_5 sav37_10_5_0_130 sav37_10_5_0_107 (by decide +kernel)
private def e3281x18 : Device := ⟨⟨29,40,11,11,5,0,65⟩,130,0⟩
private theorem he3281x18 : proved 3281 3509 e3281x18 := paired (lo:=3281) (hi:=3509) dat29_40_11_5 sav40_11_5_0_130 sav40_11_5_0_65 (by decide +kernel)
private def e3281x19 : Device := ⟨⟨33,45,13,13,6,1,66⟩,130,0⟩
private theorem he3281x19 : proved 3281 3509 e3281x19 := paired (lo:=3281) (hi:=3509) dat33_45_13_6 sav45_13_6_0_130 sav45_13_6_1_66 (by decide +kernel)
private def e3281x20 : Device := ⟨⟨38,52,15,15,7,2,63⟩,130,0⟩
private theorem he3281x20 : proved 3281 3509 e3281x20 := paired (lo:=3281) (hi:=3509) dat38_52_15_7 sav52_15_7_0_130 sav52_15_7_2_63 (by decide +kernel)
private def e3281x21 : Device := ⟨⟨46,63,19,19,9,5,74⟩,130,0⟩
private theorem he3281x21 : proved 3281 3509 e3281x21 := paired (lo:=3281) (hi:=3509) dat46_63_19_9 sav63_19_9_0_130 sav63_19_9_5_74 (by decide +kernel)
private def e3281x22 : Device := ⟨⟨58,79,24,24,11,9,79⟩,261,1⟩
private theorem he3281x22 : proved 3281 3509 e3281x22 := paired (lo:=3281) (hi:=3509) dat58_79_24_11 sav79_24_11_1_261 sav79_24_11_9_79 (by decide +kernel)
private def e3281x23 : Device := ⟨⟨74,101,31,31,14,16,92⟩,261,1⟩
private theorem he3281x23 : proved 3281 3509 e3281x23 := paired (lo:=3281) (hi:=3509) dat74_101_31_14 sav101_31_14_1_261 sav101_31_14_16_92 (by decide +kernel)
private def e3281x24 : Device := ⟨⟨102,140,39,39,17,22,328⟩,33093,17⟩
private theorem he3281x24 : proved 3281 3509 e3281x24 := paired (lo:=3281) (hi:=3509) dat102_140_39_17 sav140_39_17_17_33093 sav140_39_17_22_328 (by decide +kernel)
private def e3281x25 : Device := ⟨⟨26,36,9,9,4,0,176⟩,243,0⟩
private theorem he3281x25 : proved 3281 3509 e3281x25 := paired (lo:=3281) (hi:=3509) dat26_36_9_4 sav36_9_4_0_243 sav36_9_4_0_176 (by decide +kernel)
private def e3281x26 : Device := ⟨⟨27,37,10,10,4,0,80⟩,243,0⟩
private theorem he3281x26 : proved 3281 3509 e3281x26 := paired (lo:=3281) (hi:=3509) dat27_37_10_4 sav37_10_4_0_243 sav37_10_4_0_80 (by decide +kernel)
private def e3281x27 : Device := ⟨⟨31,42,12,12,5,1,72⟩,243,0⟩
private theorem he3281x27 : proved 3281 3509 e3281x27 := paired (lo:=3281) (hi:=3509) dat31_42_12_5 sav42_12_5_0_243 sav42_12_5_1_72 (by decide +kernel)
private def e3281x28 : Device := ⟨⟨35,48,14,14,6,2,62⟩,243,0⟩
private theorem he3281x28 : proved 3281 3509 e3281x28 := paired (lo:=3281) (hi:=3509) dat35_48_14_6 sav48_14_6_0_243 sav48_14_6_2_62 (by decide +kernel)
private def e3281x29 : Device := ⟨⟨44,60,18,18,8,5,64⟩,243,0⟩
private theorem he3281x29 : proved 3281 3509 e3281x29 := paired (lo:=3281) (hi:=3509) dat44_60_18_8 sav60_18_8_0_243 sav60_18_8_5_64 (by decide +kernel)
private def e3281x30 : Device := ⟨⟨56,76,23,23,10,10,74⟩,243,0⟩
private theorem he3281x30 : proved 3281 3509 e3281x30 := paired (lo:=3281) (hi:=3509) dat56_76_23_10 sav76_23_10_0_243 sav76_23_10_10_74 (by decide +kernel)
private def e3281x31 : Device := ⟨⟨74,101,31,31,14,19,91⟩,487,1⟩
private theorem he3281x31 : proved 3281 3509 e3281x31 := paired (lo:=3281) (hi:=3509) dat74_101_31_14 sav101_31_14_1_487 sav101_31_14_19_91 (by decide +kernel)
private def e3281x32 : Device := ⟨⟨102,140,39,39,17,22,335⟩,11237,17⟩
private theorem he3281x32 : proved 3281 3509 e3281x32 := paired (lo:=3281) (hi:=3509) dat102_140_39_17 sav140_39_17_17_11237 sav140_39_17_22_335 (by decide +kernel)
private def e3281x33 : Device := ⟨⟨24,33,9,9,4,0,218⟩,414,0⟩
private theorem he3281x33 : proved 3281 3509 e3281x33 := paired (lo:=3281) (hi:=3509) dat24_33_9_4 sav33_9_4_0_414 sav33_9_4_0_218 (by decide +kernel)
private def e3281x34 : Device := ⟨⟨26,36,9,9,4,0,135⟩,414,0⟩
private theorem he3281x34 : proved 3281 3509 e3281x34 := paired (lo:=3281) (hi:=3509) dat26_36_9_4 sav36_9_4_0_414 sav36_9_4_0_135 (by decide +kernel)
private def e3281x35 : Device := ⟨⟨27,37,10,10,4,0,70⟩,414,0⟩
private theorem he3281x35 : proved 3281 3509 e3281x35 := paired (lo:=3281) (hi:=3509) dat27_37_10_4 sav37_10_4_0_414 sav37_10_4_0_70 (by decide +kernel)
private def e3281x36 : Device := ⟨⟨31,42,12,12,5,1,64⟩,414,0⟩
private theorem he3281x36 : proved 3281 3509 e3281x36 := paired (lo:=3281) (hi:=3509) dat31_42_12_5 sav42_12_5_0_414 sav42_12_5_1_64 (by decide +kernel)
private def e3281x37 : Device := ⟨⟨38,52,15,15,6,3,61⟩,414,0⟩
private theorem he3281x37 : proved 3281 3509 e3281x37 := paired (lo:=3281) (hi:=3509) dat38_52_15_6 sav52_15_6_0_414 sav52_15_6_3_61 (by decide +kernel)
private def e3281x38 : Device := ⟨⟨48,66,19,19,8,8,75⟩,414,0⟩
private theorem he3281x38 : proved 3281 3509 e3281x38 := paired (lo:=3281) (hi:=3509) dat48_66_19_8 sav66_19_8_0_414 sav66_19_8_8_75 (by decide +kernel)
private def e3281x39 : Device := ⟨⟨65,89,27,27,12,15,74⟩,414,0⟩
private theorem he3281x39 : proved 3281 3509 e3281x39 := paired (lo:=3281) (hi:=3509) dat65_89_27_12 sav89_27_12_0_414 sav89_27_12_15_74 (by decide +kernel)
private def e3281x40 : Device := ⟨⟨102,140,39,39,17,22,356⟩,3827,17⟩
private theorem he3281x40 : proved 3281 3509 e3281x40 := paired (lo:=3281) (hi:=3509) dat102_140_39_17 sav140_39_17_17_3827 sav140_39_17_22_356 (by decide +kernel)
private def e3281x41 : Device := ⟨⟨91,125,34,34,14,20,427⟩,250000,14⟩
private theorem he3281x41 : proved 3281 3509 e3281x41 := paired (lo:=3281) (hi:=3509) dat91_125_34_14 sav125_34_14_14_250000 sav125_34_14_20_427 (by decide +kernel)
private def e3281x42 : Device := ⟨⟨41,56,16,16,7,1,97⟩,104,2⟩
private theorem he3281x42 : proved 3281 3509 e3281x42 := paired (lo:=3281) (hi:=3509) dat41_56_16_7 sav56_16_7_2_104 sav56_16_7_1_97 (by decide +kernel)
private def e3281x43 : Device := ⟨⟨44,60,18,18,8,2,102⟩,104,2⟩
private theorem he3281x43 : proved 3281 3509 e3281x43 := paired (lo:=3281) (hi:=3509) dat44_60_18_8 sav60_18_8_2_104 sav60_18_8_2_102 (by decide +kernel)
private def e3281x44 : Device := ⟨⟨49,67,20,20,9,3,100⟩,104,2⟩
private theorem he3281x44 : proved 3281 3509 e3281x44 := paired (lo:=3281) (hi:=3509) dat49_67_20_9 sav67_20_9_2_104 sav67_20_9_3_100 (by decide +kernel)
private def e3281x45 : Device := ⟨⟨53,72,22,22,10,4,102⟩,104,2⟩
private theorem he3281x45 : proved 3281 3509 e3281x45 := paired (lo:=3281) (hi:=3509) dat53_72_22_10 sav72_22_10_2_104 sav72_22_10_4_102 (by decide +kernel)
private def e3281x46 : Device := ⟨⟨59,80,25,25,11,5,98⟩,104,2⟩
private theorem he3281x46 : proved 3281 3509 e3281x46 := paired (lo:=3281) (hi:=3509) dat59_80_25_11 sav80_25_11_2_104 sav80_25_11_5_98 (by decide +kernel)
private def e3281x47 : Device := ⟨⟨67,91,29,29,13,7,106⟩,104,2⟩
private theorem he3281x47 : proved 3281 3509 e3281x47 := paired (lo:=3281) (hi:=3509) dat67_91_29_13 sav91_29_13_2_104 sav91_29_13_7_106 (by decide +kernel)
private def e3281x48 : Device := ⟨⟨101,139,38,38,16,22,336⟩,250000,16⟩
private theorem he3281x48 : proved 3281 3509 e3281x48 := paired (lo:=3281) (hi:=3509) dat101_139_38_16 sav139_38_16_16_250000 sav139_38_16_22_336 (by decide +kernel)
private def e3281x49 : Device := ⟨⟨30,41,12,12,5,0,84⟩,67,0⟩
private theorem he3281x49 : proved 3281 3509 e3281x49 := paired (lo:=3281) (hi:=3509) dat30_41_12_5 sav41_12_5_0_67 sav41_12_5_0_84 (by decide +kernel)
private def e3281x50 : Device := ⟨⟨41,56,16,16,7,2,80⟩,135,1⟩
private theorem he3281x50 : proved 3281 3509 e3281x50 := paired (lo:=3281) (hi:=3509) dat41_56_16_7 sav56_16_7_1_135 sav56_16_7_2_80 (by decide +kernel)
private def e3281x51 : Device := ⟨⟨47,64,19,19,8,4,87⟩,135,1⟩
private theorem he3281x51 : proved 3281 3509 e3281x51 := paired (lo:=3281) (hi:=3509) dat47_64_19_8 sav64_19_8_1_135 sav64_19_8_4_87 (by decide +kernel)
private def e3281x52 : Device := ⟨⟨55,75,23,23,10,6,82⟩,135,1⟩
private theorem he3281x52 : proved 3281 3509 e3281x52 := paired (lo:=3281) (hi:=3509) dat55_75_23_10 sav75_23_10_1_135 sav75_23_10_6_82 (by decide +kernel)
private def e3281x53 : Device := ⟨⟨66,90,27,27,12,10,97⟩,203,2⟩
private theorem he3281x53 : proved 3281 3509 e3281x53 := paired (lo:=3281) (hi:=3509) dat66_90_27_12 sav90_27_12_2_203 sav90_27_12_10_97 (by decide +kernel)
private def e3281x54 : Device := ⟨⟨77,105,33,33,15,14,101⟩,203,2⟩
private theorem he3281x54 : proved 3281 3509 e3281x54 := paired (lo:=3281) (hi:=3509) dat77_105_33_15 sav105_33_15_2_203 sav105_33_15_14_101 (by decide +kernel)
private def e3281x55 : Device := ⟨⟨102,140,39,39,16,23,330⟩,106446,16⟩
private theorem he3281x55 : proved 3281 3509 e3281x55 := paired (lo:=3281) (hi:=3509) dat102_140_39_16 sav140_39_16_16_106446 sav140_39_16_23_330 (by decide +kernel)
private def e3281x56 : Device := ⟨⟨27,37,10,10,4,0,111⟩,130,0⟩
private theorem he3281x56 : proved 3281 3509 e3281x56 := paired (lo:=3281) (hi:=3509) dat27_37_10_4 sav37_10_4_0_130 sav37_10_4_0_111 (by decide +kernel)
private def e3281x57 : Device := ⟨⟨30,41,11,11,4,0,72⟩,130,0⟩
private theorem he3281x57 : proved 3281 3509 e3281x57 := paired (lo:=3281) (hi:=3509) dat30_41_11_4 sav41_11_4_0_130 sav41_11_4_0_72 (by decide +kernel)
private def e3281x58 : Device := ⟨⟨33,45,13,13,5,1,71⟩,130,0⟩
private theorem he3281x58 : proved 3281 3509 e3281x58 := paired (lo:=3281) (hi:=3509) dat33_45_13_5 sav45_13_5_0_130 sav45_13_5_1_71 (by decide +kernel)
private def e3281x59 : Device := ⟨⟨38,52,15,15,6,2,65⟩,130,0⟩
private theorem he3281x59 : proved 3281 3509 e3281x59 := paired (lo:=3281) (hi:=3509) dat38_52_15_6 sav52_15_6_0_130 sav52_15_6_2_65 (by decide +kernel)
private def e3281x60 : Device := ⟨⟨45,61,19,19,8,4,65⟩,130,0⟩
private theorem he3281x60 : proved 3281 3509 e3281x60 := paired (lo:=3281) (hi:=3509) dat45_61_19_8 sav61_19_8_0_130 sav61_19_8_4_65 (by decide +kernel)
private def e3281x61 : Device := ⟨⟨58,79,24,24,10,10,89⟩,261,1⟩
private theorem he3281x61 : proved 3281 3509 e3281x61 := paired (lo:=3281) (hi:=3509) dat58_79_24_10 sav79_24_10_1_261 sav79_24_10_10_89 (by decide +kernel)
private def e3281x62 : Device := ⟨⟨75,102,32,32,14,17,95⟩,261,1⟩
private theorem he3281x62 : proved 3281 3509 e3281x62 := paired (lo:=3281) (hi:=3509) dat75_102_32_14 sav102_32_14_1_261 sav102_32_14_17_95 (by decide +kernel)
private def e3281x63 : Device := ⟨⟨105,144,40,40,17,23,318⟩,32299,17⟩
private theorem he3281x63 : proved 3281 3509 e3281x63 := paired (lo:=3281) (hi:=3509) dat105_144_40_17 sav144_40_17_17_32299 sav144_40_17_23_318 (by decide +kernel)
private def e3281x64 : Device := ⟨⟨25,34,9,9,4,0,231⟩,243,0⟩
private theorem he3281x64 : proved 3281 3509 e3281x64 := paired (lo:=3281) (hi:=3509) dat25_34_9_4 sav34_9_4_0_243 sav34_9_4_0_231 (by decide +kernel)
private def e3281x65 : Device := ⟨⟨105,144,40,40,17,23,324⟩,11069,17⟩
private theorem he3281x65 : proved 3281 3509 e3281x65 := paired (lo:=3281) (hi:=3509) dat105_144_40_17 sav144_40_17_17_11069 sav144_40_17_23_324 (by decide +kernel)
private def e3281x66 : Device := ⟨⟨49,67,20,20,8,8,70⟩,414,0⟩
private theorem he3281x66 : proved 3281 3509 e3281x66 := paired (lo:=3281) (hi:=3509) dat49_67_20_8 sav67_20_8_0_414 sav67_20_8_8_70 (by decide +kernel)
private def e3281x67 : Device := ⟨⟨67,91,28,28,12,16,76⟩,414,0⟩
private theorem he3281x67 : proved 3281 3509 e3281x67 := paired (lo:=3281) (hi:=3509) dat67_91_28_12 sav91_28_12_0_414 sav91_28_12_16_76 (by decide +kernel)
private def e3281x68 : Device := ⟨⟨107,147,41,41,17,24,336⟩,3787,17⟩
private theorem he3281x68 : proved 3281 3509 e3281x68 := paired (lo:=3281) (hi:=3509) dat107_147_41_17 sav147_41_17_17_3787 sav147_41_17_24_336 (by decide +kernel)
private def e3281x69 : Device := ⟨⟨93,128,35,35,15,20,393⟩,250000,15⟩
private theorem he3281x69 : proved 3281 3509 e3281x69 := paired (lo:=3281) (hi:=3509) dat93_128_35_15 sav128_35_15_15_250000 sav128_35_15_20_393 (by decide +kernel)
private def e3281x70 : Device := ⟨⟨78,106,34,34,16,9,112⟩,104,2⟩
private theorem he3281x70 : proved 3281 3509 e3281x70 := paired (lo:=3281) (hi:=3509) dat78_106_34_16 sav106_34_16_2_104 sav106_34_16_9_112 (by decide +kernel)
private def e3281x71 : Device := ⟨⟨102,140,39,39,17,22,325⟩,250000,17⟩
private theorem he3281x71 : proved 3281 3509 e3281x71 := paired (lo:=3281) (hi:=3509) dat102_140_39_17 sav140_39_17_17_250000 sav140_39_17_22_325 (by decide +kernel)
private def e3281x72 : Device := ⟨⟨44,60,18,18,8,3,79⟩,135,1⟩
private theorem he3281x72 : proved 3281 3509 e3281x72 := paired (lo:=3281) (hi:=3509) dat44_60_18_8 sav60_18_8_1_135 sav60_18_8_3_79 (by decide +kernel)
private def e3281x73 : Device := ⟨⟨64,87,27,27,12,9,90⟩,203,2⟩
private theorem he3281x73 : proved 3281 3509 e3281x73 := paired (lo:=3281) (hi:=3509) dat64_87_27_12 sav87_27_12_2_203 sav87_27_12_9_90 (by decide +kernel)
private def e3281x74 : Device := ⟨⟨102,140,39,39,17,22,326⟩,103469,17⟩
private theorem he3281x74 : proved 3281 3509 e3281x74 := paired (lo:=3281) (hi:=3509) dat102_140_39_17 sav140_39_17_17_103469 sav140_39_17_22_326 (by decide +kernel)
private def e3281x75 : Device := ⟨⟨75,102,32,32,15,16,89⟩,261,1⟩
private theorem he3281x75 : proved 3281 3509 e3281x75 := paired (lo:=3281) (hi:=3509) dat75_102_32_15 sav102_32_15_1_261 sav102_32_15_16_89 (by decide +kernel)
private def e3281x76 : Device := ⟨⟨107,147,41,41,18,23,309⟩,31785,18⟩
private theorem he3281x76 : proved 3281 3509 e3281x76 := paired (lo:=3281) (hi:=3509) dat107_147_41_18 sav147_41_18_18_31785 sav147_41_18_23_309 (by decide +kernel)
private def e3281x77 : Device := ⟨⟨58,79,24,24,11,11,75⟩,243,0⟩
private theorem he3281x77 : proved 3281 3509 e3281x77 := paired (lo:=3281) (hi:=3509) dat58_79_24_11 sav79_24_11_0_243 sav79_24_11_11_75 (by decide +kernel)
private def e3281x78 : Device := ⟨⟨78,106,33,33,15,21,93⟩,487,1⟩
private theorem he3281x78 : proved 3281 3509 e3281x78 := paired (lo:=3281) (hi:=3509) dat78_106_33_15 sav106_33_15_1_487 sav106_33_15_21_93 (by decide +kernel)
private def e3281x79 : Device := ⟨⟨107,147,41,41,18,23,315⟩,10959,18⟩
private theorem he3281x79 : proved 3281 3509 e3281x79 := paired (lo:=3281) (hi:=3509) dat107_147_41_18 sav147_41_18_18_10959 sav147_41_18_23_315 (by decide +kernel)
private def e3281x80 : Device := ⟨⟨50,68,21,21,9,8,64⟩,414,0⟩
private theorem he3281x80 : proved 3281 3509 e3281x80 := paired (lo:=3281) (hi:=3509) dat50_68_21_9 sav68_21_9_0_414 sav68_21_9_8_64 (by decide +kernel)
private def e3281x81 : Device := ⟨⟨68,93,29,29,13,17,77⟩,414,0⟩
private theorem he3281x81 : proved 3281 3509 e3281x81 := paired (lo:=3281) (hi:=3509) dat68_93_29_13 sav93_29_13_0_414 sav93_29_13_17_77 (by decide +kernel)
private def e3281x82 : Device := ⟨⟨107,147,41,41,18,23,333⟩,3761,18⟩
private theorem he3281x82 : proved 3281 3509 e3281x82 := paired (lo:=3281) (hi:=3509) dat107_147_41_18 sav147_41_18_18_3761 sav147_41_18_23_333 (by decide +kernel)

private theorem band3281_8_2_34 : Slab 3281 3509 8 2 1 1 34 22340000000000000 :=
  slab_of (h:=((5562176,1456250,626770,1460910),50000)) (D:=28) (s:=e3281x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x0, (by simp)⟩) (by decide +kernel)

private theorem band3281_8_2_67 : Slab 3281 3509 8 2 1 35 67 22340000000000000 :=
  slab_of (h:=((4752720,1248256,560464,1251936),50000)) (D:=28) (s:=e3281x1) (ss:=[e3281x2, e3281x3, e3281x4, e3281x5, e3281x6, e3281x7, e3281x8])
    (a':=35) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x1, (List.forall_mem_cons.mpr ⟨he3281x2, (List.forall_mem_cons.mpr ⟨he3281x3, (List.forall_mem_cons.mpr ⟨he3281x4, (List.forall_mem_cons.mpr ⟨he3281x5, (List.forall_mem_cons.mpr ⟨he3281x6, (List.forall_mem_cons.mpr ⟨he3281x7, (List.forall_mem_cons.mpr ⟨he3281x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_8_2_130 : Slab 3281 3509 8 2 1 68 130 22340000000000000 :=
  slab_of (h:=((4626882,1221831,534573,1225341),50000)) (D:=28) (s:=e3281x9) (ss:=[e3281x10, e3281x11, e3281x12, e3281x13, e3281x14, e3281x15, e3281x16])
    (a':=68) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x9, (List.forall_mem_cons.mpr ⟨he3281x10, (List.forall_mem_cons.mpr ⟨he3281x11, (List.forall_mem_cons.mpr ⟨he3281x12, (List.forall_mem_cons.mpr ⟨he3281x13, (List.forall_mem_cons.mpr ⟨he3281x14, (List.forall_mem_cons.mpr ⟨he3281x15, (List.forall_mem_cons.mpr ⟨he3281x16, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_8_2_243 : Slab 3281 3509 8 2 1 131 243 22340000000000000 :=
  slab_of (h:=((4469656,1200152,528736,1203432),50000)) (D:=28) (s:=e3281x17) (ss:=[e3281x18, e3281x19, e3281x20, e3281x21, e3281x22, e3281x23, e3281x24])
    (a':=131) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x17, (List.forall_mem_cons.mpr ⟨he3281x18, (List.forall_mem_cons.mpr ⟨he3281x19, (List.forall_mem_cons.mpr ⟨he3281x20, (List.forall_mem_cons.mpr ⟨he3281x21, (List.forall_mem_cons.mpr ⟨he3281x22, (List.forall_mem_cons.mpr ⟨he3281x23, (List.forall_mem_cons.mpr ⟨he3281x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_8_2_414 : Slab 3281 3509 8 2 1 244 414 22340000000000000 :=
  slab_of (h:=((4565045,1225765,540020,1229115),50000)) (D:=28) (s:=e3281x25) (ss:=[e3281x26, e3281x27, e3281x28, e3281x29, e3281x30, e3281x31, e3281x32])
    (a':=244) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x25, (List.forall_mem_cons.mpr ⟨he3281x26, (List.forall_mem_cons.mpr ⟨he3281x27, (List.forall_mem_cons.mpr ⟨he3281x28, (List.forall_mem_cons.mpr ⟨he3281x29, (List.forall_mem_cons.mpr ⟨he3281x30, (List.forall_mem_cons.mpr ⟨he3281x31, (List.forall_mem_cons.mpr ⟨he3281x32, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_8_2_676 : Slab 3281 3509 8 2 1 415 676 22340000000000000 :=
  slab_of (h:=((4851212,1302604,573872,1306164),50000)) (D:=28) (s:=e3281x33) (ss:=[e3281x34, e3281x35, e3281x36, e3281x37, e3281x38, e3281x39, e3281x40])
    (a':=415) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x33, (List.forall_mem_cons.mpr ⟨he3281x34, (List.forall_mem_cons.mpr ⟨he3281x35, (List.forall_mem_cons.mpr ⟨he3281x36, (List.forall_mem_cons.mpr ⟨he3281x37, (List.forall_mem_cons.mpr ⟨he3281x38, (List.forall_mem_cons.mpr ⟨he3281x39, (List.forall_mem_cons.mpr ⟨he3281x40, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3281_8_2 : Slab 3281 3509 8 2 1 1 676 22340000000000000 :=
  (Slab.join band3281_8_2_34 (Slab.join band3281_8_2_67 (Slab.join band3281_8_2_130 (Slab.join band3281_8_2_243 (Slab.join band3281_8_2_414 band3281_8_2_676)))))

private theorem band3281_11_3_34 : Slab 3281 3509 11 3 1 1 34 37740000000000000 :=
  slab_of (h:=((5476702,1448384,574315,1452654),50000)) (D:=57) (s:=e3281x41) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x41, (by simp)⟩) (by decide +kernel)

private theorem band3281_11_3_67 : Slab 3281 3509 11 3 1 35 67 37740000000000000 :=
  slab_of (h:=((4728192,1259328,511728,1262688),50000)) (D:=57) (s:=e3281x42) (ss:=[e3281x43, e3281x44, e3281x45, e3281x46, e3281x47, e3281x7, e3281x48])
    (a':=35) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x42, (List.forall_mem_cons.mpr ⟨he3281x43, (List.forall_mem_cons.mpr ⟨he3281x44, (List.forall_mem_cons.mpr ⟨he3281x45, (List.forall_mem_cons.mpr ⟨he3281x46, (List.forall_mem_cons.mpr ⟨he3281x47, (List.forall_mem_cons.mpr ⟨he3281x7, (List.forall_mem_cons.mpr ⟨he3281x48, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_11_3_130 : Slab 3281 3509 11 3 1 68 130 37740000000000000 :=
  slab_of (h:=((4673130,1266210,502590,1269510),50000)) (D:=57) (s:=e3281x49) (ss:=[e3281x10, e3281x50, e3281x51, e3281x52, e3281x53, e3281x54, e3281x55])
    (a':=68) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x49, (List.forall_mem_cons.mpr ⟨he3281x10, (List.forall_mem_cons.mpr ⟨he3281x50, (List.forall_mem_cons.mpr ⟨he3281x51, (List.forall_mem_cons.mpr ⟨he3281x52, (List.forall_mem_cons.mpr ⟨he3281x53, (List.forall_mem_cons.mpr ⟨he3281x54, (List.forall_mem_cons.mpr ⟨he3281x55, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_11_3_243 : Slab 3281 3509 11 3 1 131 243 37740000000000000 :=
  slab_of (h:=((4616406,1248468,512616,1251648),50000)) (D:=57) (s:=e3281x56) (ss:=[e3281x57, e3281x58, e3281x59, e3281x60, e3281x61, e3281x62, e3281x63])
    (a':=131) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x56, (List.forall_mem_cons.mpr ⟨he3281x57, (List.forall_mem_cons.mpr ⟨he3281x58, (List.forall_mem_cons.mpr ⟨he3281x59, (List.forall_mem_cons.mpr ⟨he3281x60, (List.forall_mem_cons.mpr ⟨he3281x61, (List.forall_mem_cons.mpr ⟨he3281x62, (List.forall_mem_cons.mpr ⟨he3281x63, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_11_3_414 : Slab 3281 3509 11 3 1 244 414 37740000000000000 :=
  slab_of (h:=((4703508,1272024,522288,1275264),50000)) (D:=57) (s:=e3281x64) (ss:=[e3281x26, e3281x27, e3281x28, e3281x29, e3281x30, e3281x31, e3281x65])
    (a':=244) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x64, (List.forall_mem_cons.mpr ⟨he3281x26, (List.forall_mem_cons.mpr ⟨he3281x27, (List.forall_mem_cons.mpr ⟨he3281x28, (List.forall_mem_cons.mpr ⟨he3281x29, (List.forall_mem_cons.mpr ⟨he3281x30, (List.forall_mem_cons.mpr ⟨he3281x31, (List.forall_mem_cons.mpr ⟨he3281x65, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_11_3_676 : Slab 3281 3509 11 3 1 415 676 37740000000000000 :=
  slab_of (h:=((4967424,1349040,541632,1352400),50000)) (D:=57) (s:=e3281x33) (ss:=[e3281x34, e3281x35, e3281x36, e3281x37, e3281x66, e3281x67, e3281x68])
    (a':=415) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x33, (List.forall_mem_cons.mpr ⟨he3281x34, (List.forall_mem_cons.mpr ⟨he3281x35, (List.forall_mem_cons.mpr ⟨he3281x36, (List.forall_mem_cons.mpr ⟨he3281x37, (List.forall_mem_cons.mpr ⟨he3281x66, (List.forall_mem_cons.mpr ⟨he3281x67, (List.forall_mem_cons.mpr ⟨he3281x68, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3281_11_3 : Slab 3281 3509 11 3 1 1 676 37740000000000000 :=
  (Slab.join band3281_11_3_34 (Slab.join band3281_11_3_67 (Slab.join band3281_11_3_130 (Slab.join band3281_11_3_243 (Slab.join band3281_11_3_414 band3281_11_3_676)))))

private theorem band3281_13_4_34 : Slab 3281 3509 13 4 2 1 34 59630000000000000 :=
  slab_of (h:=((5285457,1437987,633516,1441917),50000)) (D:=88) (s:=e3281x69) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x69, (by simp)⟩) (by decide +kernel)

private theorem band3281_13_4_67 : Slab 3281 3509 13 4 2 35 67 59630000000000000 :=
  slab_of (h:=((4718025,1304875,581750,1308125),50000)) (D:=88) (s:=e3281x1) (ss:=[e3281x2, e3281x3, e3281x4, e3281x5, e3281x6, e3281x70, e3281x71])
    (a':=35) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x1, (List.forall_mem_cons.mpr ⟨he3281x2, (List.forall_mem_cons.mpr ⟨he3281x3, (List.forall_mem_cons.mpr ⟨he3281x4, (List.forall_mem_cons.mpr ⟨he3281x5, (List.forall_mem_cons.mpr ⟨he3281x6, (List.forall_mem_cons.mpr ⟨he3281x70, (List.forall_mem_cons.mpr ⟨he3281x71, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_13_4_130 : Slab 3281 3509 13 4 2 68 130 59630000000000000 :=
  slab_of (h:=((4732542,1308890,583540,1312150),50000)) (D:=88) (s:=e3281x9) (ss:=[e3281x10, e3281x11, e3281x72, e3281x13, e3281x73, e3281x54, e3281x74])
    (a':=68) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x9, (List.forall_mem_cons.mpr ⟨he3281x10, (List.forall_mem_cons.mpr ⟨he3281x11, (List.forall_mem_cons.mpr ⟨he3281x72, (List.forall_mem_cons.mpr ⟨he3281x13, (List.forall_mem_cons.mpr ⟨he3281x73, (List.forall_mem_cons.mpr ⟨he3281x54, (List.forall_mem_cons.mpr ⟨he3281x74, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_13_4_243 : Slab 3281 3509 13 4 2 131 243 59630000000000000 :=
  slab_of (h:=((4678260,1295637,580611,1298727),50000)) (D:=88) (s:=e3281x17) (ss:=[e3281x18, e3281x19, e3281x20, e3281x21, e3281x22, e3281x75, e3281x76])
    (a':=131) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x17, (List.forall_mem_cons.mpr ⟨he3281x18, (List.forall_mem_cons.mpr ⟨he3281x19, (List.forall_mem_cons.mpr ⟨he3281x20, (List.forall_mem_cons.mpr ⟨he3281x21, (List.forall_mem_cons.mpr ⟨he3281x22, (List.forall_mem_cons.mpr ⟨he3281x75, (List.forall_mem_cons.mpr ⟨he3281x76, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_13_4_414 : Slab 3281 3509 13 4 2 244 414 59630000000000000 :=
  slab_of (h:=((4769100,1320795,591885,1323945),50000)) (D:=88) (s:=e3281x64) (ss:=[e3281x26, e3281x27, e3281x28, e3281x29, e3281x77, e3281x78, e3281x79])
    (a':=244) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x64, (List.forall_mem_cons.mpr ⟨he3281x26, (List.forall_mem_cons.mpr ⟨he3281x27, (List.forall_mem_cons.mpr ⟨he3281x28, (List.forall_mem_cons.mpr ⟨he3281x29, (List.forall_mem_cons.mpr ⟨he3281x77, (List.forall_mem_cons.mpr ⟨he3281x78, (List.forall_mem_cons.mpr ⟨he3281x79, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3281_13_4_676 : Slab 3281 3509 13 4 2 415 676 59630000000000000 :=
  slab_of (h:=((5041620,1396269,625707,1399599),50000)) (D:=88) (s:=e3281x33) (ss:=[e3281x34, e3281x35, e3281x36, e3281x37, e3281x80, e3281x81, e3281x82])
    (a':=415) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3281x33, (List.forall_mem_cons.mpr ⟨he3281x34, (List.forall_mem_cons.mpr ⟨he3281x35, (List.forall_mem_cons.mpr ⟨he3281x36, (List.forall_mem_cons.mpr ⟨he3281x37, (List.forall_mem_cons.mpr ⟨he3281x80, (List.forall_mem_cons.mpr ⟨he3281x81, (List.forall_mem_cons.mpr ⟨he3281x82, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3281_13_4 : Slab 3281 3509 13 4 2 1 676 59630000000000000 :=
  (Slab.join band3281_13_4_34 (Slab.join band3281_13_4_67 (Slab.join band3281_13_4_130 (Slab.join band3281_13_4_243 (Slab.join band3281_13_4_414 band3281_13_4_676)))))

end Koala7049.Lift
