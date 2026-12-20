import ProximityPrize.SubmissionLower.Slab7049
import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G21
import ProximityPrize.SubmissionLower.Main7049G25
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
private def e3101x0 : Device := ⟨⟨93,128,35,35,15,20,471⟩,250000,15⟩
private theorem he3101x0 : proved 3101 3349 e3101x0 := paired (lo:=3101) (hi:=3349) dat93_128_35_15 sav128_35_15_15_250000 sav128_35_15_20_471 (by decide +kernel)
private def e3101x1 : Device := ⟨⟨42,57,17,17,8,1,97⟩,107,2⟩
private theorem he3101x1 : proved 3101 3349 e3101x1 := paired (lo:=3101) (hi:=3349) dat42_57_17_8 sav57_17_8_2_107 sav57_17_8_1_97 (by decide +kernel)
private def e3101x2 : Device := ⟨⟨47,64,19,19,9,2,97⟩,107,2⟩
private theorem he3101x2 : proved 3101 3349 e3101x2 := paired (lo:=3101) (hi:=3349) dat47_64_19_9 sav64_19_9_2_107 sav64_19_9_2_97 (by decide +kernel)
private def e3101x3 : Device := ⟨⟨51,70,21,21,10,3,100⟩,107,2⟩
private theorem he3101x3 : proved 3101 3349 e3101x3 := paired (lo:=3101) (hi:=3349) dat51_70_21_10 sav70_21_10_2_107 sav70_21_10_3_100 (by decide +kernel)
private def e3101x4 : Device := ⟨⟨56,76,23,23,11,4,101⟩,107,2⟩
private theorem he3101x4 : proved 3101 3349 e3101x4 := paired (lo:=3101) (hi:=3349) dat56_76_23_11 sav76_23_11_2_107 sav76_23_11_4_101 (by decide +kernel)
private def e3101x5 : Device := ⟨⟨61,83,26,26,12,5,98⟩,107,2⟩
private theorem he3101x5 : proved 3101 3349 e3101x5 := paired (lo:=3101) (hi:=3349) dat61_83_26_12 sav83_26_12_2_107 sav83_26_12_5_98 (by decide +kernel)
private def e3101x6 : Device := ⟨⟨70,95,30,30,14,7,105⟩,107,2⟩
private theorem he3101x6 : proved 3101 3349 e3101x6 := paired (lo:=3101) (hi:=3349) dat70_95_30_14 sav95_30_14_2_107 sav95_30_14_7_105 (by decide +kernel)
private def e3101x7 : Device := ⟨⟨81,110,35,35,16,10,123⟩,107,2⟩
private theorem he3101x7 : proved 3101 3349 e3101x7 := paired (lo:=3101) (hi:=3349) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_10_123 (by decide +kernel)
private def e3101x8 : Device := ⟨⟨102,140,39,39,17,22,364⟩,250000,17⟩
private theorem he3101x8 : proved 3101 3349 e3101x8 := paired (lo:=3101) (hi:=3349) dat102_140_39_17 sav140_39_17_17_250000 sav140_39_17_22_364 (by decide +kernel)
private def e3101x9 : Device := ⟨⟨31,42,12,12,6,0,102⟩,74,0⟩
private theorem he3101x9 : proved 3101 3349 e3101x9 := paired (lo:=3101) (hi:=3349) dat31_42_12_6 sav42_12_6_0_74 sav42_12_6_0_102 (by decide +kernel)
private def e3101x10 : Device := ⟨⟨33,45,13,13,6,0,71⟩,74,0⟩
private theorem he3101x10 : proved 3101 3349 e3101x10 := paired (lo:=3101) (hi:=3349) dat33_45_13_6 sav45_13_6_0_74 sav45_13_6_0_71 (by decide +kernel)
private def e3101x11 : Device := ⟨⟨37,50,15,15,7,1,83⟩,74,0⟩
private theorem he3101x11 : proved 3101 3349 e3101x11 := paired (lo:=3101) (hi:=3349) dat37_50_15_7 sav50_15_7_0_74 sav50_15_7_1_83 (by decide +kernel)
private def e3101x12 : Device := ⟨⟨42,57,17,17,8,2,77⟩,149,1⟩
private theorem he3101x12 : proved 3101 3349 e3101x12 := paired (lo:=3101) (hi:=3349) dat42_57_17_8 sav57_17_8_1_149 sav57_17_8_2_77 (by decide +kernel)
private def e3101x13 : Device := ⟨⟨49,67,20,20,9,4,81⟩,149,1⟩
private theorem he3101x13 : proved 3101 3349 e3101x13 := paired (lo:=3101) (hi:=3349) dat49_67_20_9 sav67_20_9_1_149 sav67_20_9_4_81 (by decide +kernel)
private def e3101x14 : Device := ⟨⟨58,79,24,24,11,7,89⟩,149,1⟩
private theorem he3101x14 : proved 3101 3349 e3101x14 := paired (lo:=3101) (hi:=3349) dat58_79_24_11 sav79_24_11_1_149 sav79_24_11_7_89 (by decide +kernel)
private def e3101x15 : Device := ⟨⟨74,101,31,31,14,13,102⟩,224,2⟩
private theorem he3101x15 : proved 3101 3349 e3101x15 := paired (lo:=3101) (hi:=3349) dat74_101_31_14 sav101_31_14_2_224 sav101_31_14_13_102 (by decide +kernel)
private def e3101x16 : Device := ⟨⟨102,140,39,39,17,22,365⟩,96547,17⟩
private theorem he3101x16 : proved 3101 3349 e3101x16 := paired (lo:=3101) (hi:=3349) dat102_140_39_17 sav140_39_17_17_96547 sav140_39_17_22_365 (by decide +kernel)
private def e3101x17 : Device := ⟨⟨29,40,10,10,5,0,181⟩,140,0⟩
private theorem he3101x17 : proved 3101 3349 e3101x17 := paired (lo:=3101) (hi:=3349) dat29_40_10_5 sav40_10_5_0_140 sav40_10_5_0_181 (by decide +kernel)
private def e3101x18 : Device := ⟨⟨30,41,11,11,5,0,84⟩,140,0⟩
private theorem he3101x18 : proved 3101 3349 e3101x18 := paired (lo:=3101) (hi:=3349) dat30_41_11_5 sav41_11_5_0_140 sav41_11_5_0_84 (by decide +kernel)
private def e3101x19 : Device := ⟨⟨33,45,13,13,6,1,82⟩,140,0⟩
private theorem he3101x19 : proved 3101 3349 e3101x19 := paired (lo:=3101) (hi:=3349) dat33_45_13_6 sav45_13_6_0_140 sav45_13_6_1_82 (by decide +kernel)
private def e3101x20 : Device := ⟨⟨38,52,15,15,7,2,72⟩,140,0⟩
private theorem he3101x20 : proved 3101 3349 e3101x20 := paired (lo:=3101) (hi:=3349) dat38_52_15_7 sav52_15_7_0_140 sav52_15_7_2_72 (by decide +kernel)
private def e3101x21 : Device := ⟨⟨47,64,19,19,9,5,80⟩,140,0⟩
private theorem he3101x21 : proved 3101 3349 e3101x21 := paired (lo:=3101) (hi:=3349) dat47_64_19_9 sav64_19_9_0_140 sav64_19_9_5_80 (by decide +kernel)
private def e3101x22 : Device := ⟨⟨58,79,24,24,11,9,84⟩,281,1⟩
private theorem he3101x22 : proved 3101 3349 e3101x22 := paired (lo:=3101) (hi:=3349) dat58_79_24_11 sav79_24_11_1_281 sav79_24_11_9_84 (by decide +kernel)
private def e3101x23 : Device := ⟨⟨74,101,31,31,14,15,89⟩,281,1⟩
private theorem he3101x23 : proved 3101 3349 e3101x23 := paired (lo:=3101) (hi:=3349) dat74_101_31_14 sav101_31_14_1_281 sav101_31_14_15_89 (by decide +kernel)
private def e3101x24 : Device := ⟨⟨107,147,41,41,18,23,339⟩,29614,18⟩
private theorem he3101x24 : proved 3101 3349 e3101x24 := paired (lo:=3101) (hi:=3349) dat107_147_41_18 sav147_41_18_18_29614 sav147_41_18_23_339 (by decide +kernel)
private def e3101x25 : Device := ⟨⟨27,37,10,10,5,0,126⟩,257,0⟩
private theorem he3101x25 : proved 3101 3349 e3101x25 := paired (lo:=3101) (hi:=3349) dat27_37_10_5 sav37_10_5_0_257 sav37_10_5_0_126 (by decide +kernel)
private def e3101x26 : Device := ⟨⟨29,40,11,11,5,0,68⟩,257,0⟩
private theorem he3101x26 : proved 3101 3349 e3101x26 := paired (lo:=3101) (hi:=3349) dat29_40_11_5 sav40_11_5_0_257 sav40_11_5_0_68 (by decide +kernel)
private def e3101x27 : Device := ⟨⟨33,45,13,13,6,1,64⟩,257,0⟩
private theorem he3101x27 : proved 3101 3349 e3101x27 := paired (lo:=3101) (hi:=3349) dat33_45_13_6 sav45_13_6_0_257 sav45_13_6_1_64 (by decide +kernel)
private def e3101x28 : Device := ⟨⟨38,52,15,15,7,2,58⟩,257,0⟩
private theorem he3101x28 : proved 3101 3349 e3101x28 := paired (lo:=3101) (hi:=3349) dat38_52_15_7 sav52_15_7_0_257 sav52_15_7_2_58 (by decide +kernel)
private def e3101x29 : Device := ⟨⟨47,64,19,19,9,6,73⟩,257,0⟩
private theorem he3101x29 : proved 3101 3349 e3101x29 := paired (lo:=3101) (hi:=3349) dat47_64_19_9 sav64_19_9_0_257 sav64_19_9_6_73 (by decide +kernel)
private def e3101x30 : Device := ⟨⟨58,79,24,24,11,11,80⟩,257,0⟩
private theorem he3101x30 : proved 3101 3349 e3101x30 := paired (lo:=3101) (hi:=3349) dat58_79_24_11 sav79_24_11_0_257 sav79_24_11_11_80 (by decide +kernel)
private def e3101x31 : Device := ⟨⟨78,106,33,33,15,20,92⟩,515,1⟩
private theorem he3101x31 : proved 3101 3349 e3101x31 := paired (lo:=3101) (hi:=3349) dat78_106_33_15 sav106_33_15_1_515 sav106_33_15_20_92 (by decide +kernel)
private def e3101x32 : Device := ⟨⟨107,147,41,41,18,23,345⟩,12072,18⟩
private theorem he3101x32 : proved 3101 3349 e3101x32 := paired (lo:=3101) (hi:=3349) dat107_147_41_18 sav147_41_18_18_12072 sav147_41_18_23_345 (by decide +kernel)
private def e3101x33 : Device := ⟨⟨25,34,10,10,5,0,267⟩,400,0⟩
private theorem he3101x33 : proved 3101 3349 e3101x33 := paired (lo:=3101) (hi:=3349) dat25_34_10_5 sav34_10_5_0_400 sav34_10_5_0_267 (by decide +kernel)
private def e3101x34 : Device := ⟨⟨27,37,10,10,5,0,107⟩,400,0⟩
private theorem he3101x34 : proved 3101 3349 e3101x34 := paired (lo:=3101) (hi:=3349) dat27_37_10_5 sav37_10_5_0_400 sav37_10_5_0_107 (by decide +kernel)
private def e3101x35 : Device := ⟨⟨29,40,11,11,5,0,62⟩,400,0⟩
private theorem he3101x35 : proved 3101 3349 e3101x35 := paired (lo:=3101) (hi:=3349) dat29_40_11_5 sav40_11_5_0_400 sav40_11_5_0_62 (by decide +kernel)
private def e3101x36 : Device := ⟨⟨33,45,13,13,6,1,59⟩,400,0⟩
private theorem he3101x36 : proved 3101 3349 e3101x36 := paired (lo:=3101) (hi:=3349) dat33_45_13_6 sav45_13_6_0_400 sav45_13_6_1_59 (by decide +kernel)
private def e3101x37 : Device := ⟨⟨41,56,16,16,7,4,72⟩,400,0⟩
private theorem he3101x37 : proved 3101 3349 e3101x37 := paired (lo:=3101) (hi:=3349) dat41_56_16_7 sav56_16_7_0_400 sav56_16_7_4_72 (by decide +kernel)
private def e3101x38 : Device := ⟨⟨52,71,21,21,9,9,76⟩,400,0⟩
private theorem he3101x38 : proved 3101 3349 e3101x38 := paired (lo:=3101) (hi:=3349) dat52_71_21_9 sav71_21_9_0_400 sav71_21_9_9_76 (by decide +kernel)
private def e3101x39 : Device := ⟨⟨69,94,29,29,13,16,77⟩,400,0⟩
private theorem he3101x39 : proved 3101 3349 e3101x39 := paired (lo:=3101) (hi:=3349) dat69_94_29_13 sav94_29_13_0_400 sav94_29_13_16_77 (by decide +kernel)
private def e3101x40 : Device := ⟨⟨107,147,41,41,18,23,361⟩,4727,18⟩
private theorem he3101x40 : proved 3101 3349 e3101x40 := paired (lo:=3101) (hi:=3349) dat107_147_41_18 sav147_41_18_18_4727 sav147_41_18_23_361 (by decide +kernel)
private def e3101x41 : Device := ⟨⟨96,132,36,36,15,21,435⟩,250000,15⟩
private theorem he3101x41 : proved 3101 3349 e3101x41 := paired (lo:=3101) (hi:=3349) dat96_132_36_15 sav132_36_15_15_250000 sav132_36_15_21_435 (by decide +kernel)
private def e3101x42 : Device := ⟨⟨42,57,17,17,7,1,101⟩,107,2⟩
private theorem he3101x42 : proved 3101 3349 e3101x42 := paired (lo:=3101) (hi:=3349) dat42_57_17_7 sav57_17_7_2_107 sav57_17_7_1_101 (by decide +kernel)
private def e3101x43 : Device := ⟨⟨46,63,19,19,8,2,102⟩,107,2⟩
private theorem he3101x43 : proved 3101 3349 e3101x43 := paired (lo:=3101) (hi:=3349) dat46_63_19_8 sav63_19_8_2_107 sav63_19_8_2_102 (by decide +kernel)
private def e3101x44 : Device := ⟨⟨50,68,21,21,9,3,104⟩,107,2⟩
private theorem he3101x44 : proved 3101 3349 e3101x44 := paired (lo:=3101) (hi:=3349) dat50_68_21_9 sav68_21_9_2_107 sav68_21_9_3_104 (by decide +kernel)
private def e3101x45 : Device := ⟨⟨56,76,23,23,10,4,102⟩,107,2⟩
private theorem he3101x45 : proved 3101 3349 e3101x45 := paired (lo:=3101) (hi:=3349) dat56_76_23_10 sav76_23_10_2_107 sav76_23_10_4_102 (by decide +kernel)
private def e3101x46 : Device := ⟨⟨63,86,27,27,12,6,108⟩,107,2⟩
private theorem he3101x46 : proved 3101 3349 e3101x46 := paired (lo:=3101) (hi:=3349) dat63_86_27_12 sav86_27_12_2_107 sav86_27_12_6_108 (by decide +kernel)
private def e3101x47 : Device := ⟨⟨72,98,31,31,14,8,114⟩,107,2⟩
private theorem he3101x47 : proved 3101 3349 e3101x47 := paired (lo:=3101) (hi:=3349) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_8_114 (by decide +kernel)
private def e3101x48 : Device := ⟨⟨104,143,40,40,17,23,351⟩,250000,17⟩
private theorem he3101x48 : proved 3101 3349 e3101x48 := paired (lo:=3101) (hi:=3349) dat104_143_40_17 sav143_40_17_17_250000 sav143_40_17_23_351 (by decide +kernel)
private def e3101x49 : Device := ⟨⟨33,45,13,13,5,0,78⟩,74,0⟩
private theorem he3101x49 : proved 3101 3349 e3101x49 := paired (lo:=3101) (hi:=3349) dat33_45_13_5 sav45_13_5_0_74 sav45_13_5_0_78 (by decide +kernel)
private def e3101x50 : Device := ⟨⟨36,49,15,15,6,1,92⟩,74,0⟩
private theorem he3101x50 : proved 3101 3349 e3101x50 := paired (lo:=3101) (hi:=3349) dat36_49_15_6 sav49_15_6_0_74 sav49_15_6_1_92 (by decide +kernel)
private def e3101x51 : Device := ⟨⟨41,56,17,17,7,2,83⟩,149,1⟩
private theorem he3101x51 : proved 3101 3349 e3101x51 := paired (lo:=3101) (hi:=3349) dat41_56_17_7 sav56_17_7_1_149 sav56_17_7_2_83 (by decide +kernel)
private def e3101x52 : Device := ⟨⟨47,64,19,19,8,3,75⟩,149,1⟩
private theorem he3101x52 : proved 3101 3349 e3101x52 := paired (lo:=3101) (hi:=3349) dat47_64_19_8 sav64_19_8_1_149 sav64_19_8_3_75 (by decide +kernel)
private def e3101x53 : Device := ⟨⟨55,75,23,23,10,6,86⟩,149,1⟩
private theorem he3101x53 : proved 3101 3349 e3101x53 := paired (lo:=3101) (hi:=3349) dat55_75_23_10 sav75_23_10_1_149 sav75_23_10_6_86 (by decide +kernel)
private def e3101x54 : Device := ⟨⟨67,91,28,28,12,10,96⟩,224,2⟩
private theorem he3101x54 : proved 3101 3349 e3101x54 := paired (lo:=3101) (hi:=3349) dat67_91_28_12 sav91_28_12_2_224 sav91_28_12_10_96 (by decide +kernel)
private def e3101x55 : Device := ⟨⟨80,109,34,34,15,15,104⟩,224,2⟩
private theorem he3101x55 : proved 3101 3349 e3101x55 := paired (lo:=3101) (hi:=3349) dat80_109_34_15 sav109_34_15_2_224 sav109_34_15_15_104 (by decide +kernel)
private def e3101x56 : Device := ⟨⟨107,147,41,41,17,24,340⟩,96547,17⟩
private theorem he3101x56 : proved 3101 3349 e3101x56 := paired (lo:=3101) (hi:=3349) dat107_147_41_17 sav147_41_17_17_96547 sav147_41_17_24_340 (by decide +kernel)
private def e3101x57 : Device := ⟨⟨28,38,11,11,4,0,135⟩,140,0⟩
private theorem he3101x57 : proved 3101 3349 e3101x57 := paired (lo:=3101) (hi:=3349) dat28_38_11_4 sav38_11_4_0_140 sav38_11_4_0_135 (by decide +kernel)
private def e3101x58 : Device := ⟨⟨30,41,11,11,4,0,99⟩,140,0⟩
private theorem he3101x58 : proved 3101 3349 e3101x58 := paired (lo:=3101) (hi:=3349) dat30_41_11_4 sav41_11_4_0_140 sav41_11_4_0_99 (by decide +kernel)
private def e3101x59 : Device := ⟨⟨33,45,13,13,5,1,91⟩,140,0⟩
private theorem he3101x59 : proved 3101 3349 e3101x59 := paired (lo:=3101) (hi:=3349) dat33_45_13_5 sav45_13_5_0_140 sav45_13_5_1_91 (by decide +kernel)
private def e3101x60 : Device := ⟨⟨38,52,15,15,6,2,76⟩,140,0⟩
private theorem he3101x60 : proved 3101 3349 e3101x60 := paired (lo:=3101) (hi:=3349) dat38_52_15_6 sav52_15_6_0_140 sav52_15_6_2_76 (by decide +kernel)
private def e3101x61 : Device := ⟨⟨46,63,19,19,8,4,69⟩,140,0⟩
private theorem he3101x61 : proved 3101 3349 e3101x61 := paired (lo:=3101) (hi:=3349) dat46_63_19_8 sav63_19_8_0_140 sav63_19_8_4_69 (by decide +kernel)
private def e3101x62 : Device := ⟨⟨58,79,24,24,10,9,86⟩,281,1⟩
private theorem he3101x62 : proved 3101 3349 e3101x62 := paired (lo:=3101) (hi:=3349) dat58_79_24_10 sav79_24_10_1_281 sav79_24_10_9_86 (by decide +kernel)
private def e3101x63 : Device := ⟨⟨75,102,32,32,14,16,92⟩,281,1⟩
private theorem he3101x63 : proved 3101 3349 e3101x63 := paired (lo:=3101) (hi:=3349) dat75_102_32_14 sav102_32_14_1_281 sav102_32_14_16_92 (by decide +kernel)
private def e3101x64 : Device := ⟨⟨107,147,41,41,17,24,343⟩,29614,17⟩
private theorem he3101x64 : proved 3101 3349 e3101x64 := paired (lo:=3101) (hi:=3349) dat107_147_41_17 sav147_41_17_17_29614 sav147_41_17_24_343 (by decide +kernel)
private def e3101x65 : Device := ⟨⟨27,37,10,10,4,0,133⟩,257,0⟩
private theorem he3101x65 : proved 3101 3349 e3101x65 := paired (lo:=3101) (hi:=3349) dat27_37_10_4 sav37_10_4_0_257 sav37_10_4_0_133 (by decide +kernel)
private def e3101x66 : Device := ⟨⟨30,41,11,11,4,0,75⟩,257,0⟩
private theorem he3101x66 : proved 3101 3349 e3101x66 := paired (lo:=3101) (hi:=3349) dat30_41_11_4 sav41_11_4_0_257 sav41_11_4_0_75 (by decide +kernel)
private def e3101x67 : Device := ⟨⟨33,45,13,13,5,1,70⟩,257,0⟩
private theorem he3101x67 : proved 3101 3349 e3101x67 := paired (lo:=3101) (hi:=3349) dat33_45_13_5 sav45_13_5_0_257 sav45_13_5_1_70 (by decide +kernel)
private def e3101x68 : Device := ⟨⟨38,52,15,15,6,2,61⟩,257,0⟩
private theorem he3101x68 : proved 3101 3349 e3101x68 := paired (lo:=3101) (hi:=3349) dat38_52_15_6 sav52_15_6_0_257 sav52_15_6_2_61 (by decide +kernel)
private def e3101x69 : Device := ⟨⟨47,64,19,19,8,6,74⟩,257,0⟩
private theorem he3101x69 : proved 3101 3349 e3101x69 := paired (lo:=3101) (hi:=3349) dat47_64_19_8 sav64_19_8_0_257 sav64_19_8_6_74 (by decide +kernel)
private def e3101x70 : Device := ⟨⟨60,82,25,25,11,12,82⟩,257,0⟩
private theorem he3101x70 : proved 3101 3349 e3101x70 := paired (lo:=3101) (hi:=3349) dat60_82_25_11 sav82_25_11_0_257 sav82_25_11_12_82 (by decide +kernel)
private def e3101x71 : Device := ⟨⟨80,109,34,34,15,21,93⟩,515,1⟩
private theorem he3101x71 : proved 3101 3349 e3101x71 := paired (lo:=3101) (hi:=3349) dat80_109_34_15 sav109_34_15_1_515 sav109_34_15_21_93 (by decide +kernel)
private def e3101x72 : Device := ⟨⟨110,151,42,42,18,24,334⟩,12072,18⟩
private theorem he3101x72 : proved 3101 3349 e3101x72 := paired (lo:=3101) (hi:=3349) dat110_151_42_18 sav151_42_18_18_12072 sav151_42_18_24_334 (by decide +kernel)
private def e3101x73 : Device := ⟨⟨25,34,10,10,4,0,311⟩,400,0⟩
private theorem he3101x73 : proved 3101 3349 e3101x73 := paired (lo:=3101) (hi:=3349) dat25_34_10_4 sav34_10_4_0_400 sav34_10_4_0_311 (by decide +kernel)
private def e3101x74 : Device := ⟨⟨27,37,10,10,4,0,112⟩,400,0⟩
private theorem he3101x74 : proved 3101 3349 e3101x74 := paired (lo:=3101) (hi:=3349) dat27_37_10_4 sav37_10_4_0_400 sav37_10_4_0_112 (by decide +kernel)
private def e3101x75 : Device := ⟨⟨30,41,11,11,4,0,68⟩,400,0⟩
private theorem he3101x75 : proved 3101 3349 e3101x75 := paired (lo:=3101) (hi:=3349) dat30_41_11_4 sav41_11_4_0_400 sav41_11_4_0_68 (by decide +kernel)
private def e3101x76 : Device := ⟨⟨33,45,13,13,5,1,64⟩,400,0⟩
private theorem he3101x76 : proved 3101 3349 e3101x76 := paired (lo:=3101) (hi:=3349) dat33_45_13_5 sav45_13_5_0_400 sav45_13_5_1_64 (by decide +kernel)
private def e3101x77 : Device := ⟨⟨38,52,15,15,6,3,73⟩,400,0⟩
private theorem he3101x77 : proved 3101 3349 e3101x77 := paired (lo:=3101) (hi:=3349) dat38_52_15_6 sav52_15_6_0_400 sav52_15_6_3_73 (by decide +kernel)
private def e3101x78 : Device := ⟨⟨49,67,20,20,8,7,70⟩,400,0⟩
private theorem he3101x78 : proved 3101 3349 e3101x78 := paired (lo:=3101) (hi:=3349) dat49_67_20_8 sav67_20_8_0_400 sav67_20_8_7_70 (by decide +kernel)
private def e3101x79 : Device := ⟨⟨66,90,28,28,12,15,77⟩,400,0⟩
private theorem he3101x79 : proved 3101 3349 e3101x79 := paired (lo:=3101) (hi:=3349) dat66_90_28_12 sav90_28_12_0_400 sav90_28_12_15_77 (by decide +kernel)
private def e3101x80 : Device := ⟨⟨109,150,42,42,18,24,351⟩,4727,18⟩
private theorem he3101x80 : proved 3101 3349 e3101x80 := paired (lo:=3101) (hi:=3349) dat109_150_42_18 sav150_42_18_18_4727 sav150_42_18_24_351 (by decide +kernel)
private def e3101x81 : Device := ⟨⟨64,87,27,27,12,6,107⟩,107,2⟩
private theorem he3101x81 : proved 3101 3349 e3101x81 := paired (lo:=3101) (hi:=3349) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_6_107 (by decide +kernel)
private def e3101x82 : Device := ⟨⟨105,144,40,40,17,23,349⟩,250000,17⟩
private theorem he3101x82 : proved 3101 3349 e3101x82 := paired (lo:=3101) (hi:=3349) dat105_144_40_17 sav144_40_17_17_250000 sav144_40_17_23_349 (by decide +kernel)
private def e3101x83 : Device := ⟨⟨32,44,12,12,5,0,98⟩,74,0⟩
private theorem he3101x83 : proved 3101 3349 e3101x83 := paired (lo:=3101) (hi:=3349) dat32_44_12_5 sav44_12_5_0_74 sav44_12_5_0_98 (by decide +kernel)
private def e3101x84 : Device := ⟨⟨35,48,14,14,6,1,107⟩,74,0⟩
private theorem he3101x84 : proved 3101 3349 e3101x84 := paired (lo:=3101) (hi:=3349) dat35_48_14_6 sav48_14_6_0_74 sav48_14_6_1_107 (by decide +kernel)
private def e3101x85 : Device := ⟨⟨41,56,16,16,7,2,91⟩,149,1⟩
private theorem he3101x85 : proved 3101 3349 e3101x85 := paired (lo:=3101) (hi:=3349) dat41_56_16_7 sav56_16_7_1_149 sav56_16_7_2_91 (by decide +kernel)
private def e3101x86 : Device := ⟨⟨56,76,23,23,10,6,85⟩,149,1⟩
private theorem he3101x86 : proved 3101 3349 e3101x86 := paired (lo:=3101) (hi:=3349) dat56_76_23_10 sav76_23_10_1_149 sav76_23_10_6_85 (by decide +kernel)
private def e3101x87 : Device := ⟨⟨107,147,41,41,17,24,340⟩,92720,17⟩
private theorem he3101x87 : proved 3101 3349 e3101x87 := paired (lo:=3101) (hi:=3349) dat107_147_41_17 sav147_41_17_17_92720 sav147_41_17_24_340 (by decide +kernel)
private def e3101x88 : Device := ⟨⟨109,150,42,42,18,24,330⟩,28938,18⟩
private theorem he3101x88 : proved 3101 3349 e3101x88 := paired (lo:=3101) (hi:=3349) dat109_150_42_18 sav150_42_18_18_28938 sav150_42_18_24_330 (by decide +kernel)
private def e3101x89 : Device := ⟨⟨110,151,42,42,18,24,334⟩,11886,18⟩
private theorem he3101x89 : proved 3101 3349 e3101x89 := paired (lo:=3101) (hi:=3349) dat110_151_42_18 sav151_42_18_18_11886 sav151_42_18_24_334 (by decide +kernel)
private def e3101x90 : Device := ⟨⟨41,56,16,16,6,4,78⟩,400,0⟩
private theorem he3101x90 : proved 3101 3349 e3101x90 := paired (lo:=3101) (hi:=3349) dat41_56_16_6 sav56_16_6_0_400 sav56_16_6_4_78 (by decide +kernel)
private def e3101x91 : Device := ⟨⟨54,74,22,22,9,9,71⟩,400,0⟩
private theorem he3101x91 : proved 3101 3349 e3101x91 := paired (lo:=3101) (hi:=3349) dat54_74_22_9 sav74_22_9_0_400 sav74_22_9_9_71 (by decide +kernel)
private def e3101x92 : Device := ⟨⟨72,98,30,30,13,19,87⟩,400,0⟩
private theorem he3101x92 : proved 3101 3349 e3101x92 := paired (lo:=3101) (hi:=3349) dat72_98_30_13 sav98_30_13_0_400 sav98_30_13_19_87 (by decide +kernel)
private def e3101x93 : Device := ⟨⟨112,154,43,43,18,25,342⟩,4675,18⟩
private theorem he3101x93 : proved 3101 3349 e3101x93 := paired (lo:=3101) (hi:=3349) dat112_154_43_18 sav154_43_18_18_4675 sav154_43_18_25_342 (by decide +kernel)
private def e3101x94 : Device := ⟨⟨97,133,37,37,16,21,409⟩,250000,16⟩
private theorem he3101x94 : proved 3101 3349 e3101x94 := paired (lo:=3101) (hi:=3349) dat97_133_37_16 sav133_37_16_16_250000 sav133_37_16_21_409 (by decide +kernel)
private def e3101x95 : Device := ⟨⟨46,63,19,19,9,2,100⟩,107,2⟩
private theorem he3101x95 : proved 3101 3349 e3101x95 := paired (lo:=3101) (hi:=3349) dat46_63_19_9 sav63_19_9_2_107 sav63_19_9_2_100 (by decide +kernel)
private def e3101x96 : Device := ⟨⟨50,68,21,21,10,3,103⟩,107,2⟩
private theorem he3101x96 : proved 3101 3349 e3101x96 := paired (lo:=3101) (hi:=3349) dat50_68_21_10 sav68_21_10_2_107 sav68_21_10_3_103 (by decide +kernel)
private def e3101x97 : Device := ⟨⟨55,75,23,23,11,4,102⟩,107,2⟩
private theorem he3101x97 : proved 3101 3349 e3101x97 := paired (lo:=3101) (hi:=3349) dat55_75_23_11 sav75_23_11_2_107 sav75_23_11_4_102 (by decide +kernel)
private def e3101x98 : Device := ⟨⟨107,147,41,41,18,23,335⟩,250000,18⟩
private theorem he3101x98 : proved 3101 3349 e3101x98 := paired (lo:=3101) (hi:=3349) dat107_147_41_18 sav147_41_18_18_250000 sav147_41_18_23_335 (by decide +kernel)
private def e3101x99 : Device := ⟨⟨36,49,15,15,7,1,86⟩,74,0⟩
private theorem he3101x99 : proved 3101 3349 e3101x99 := paired (lo:=3101) (hi:=3349) dat36_49_15_7 sav49_15_7_0_74 sav49_15_7_1_86 (by decide +kernel)
private def e3101x100 : Device := ⟨⟨61,83,26,26,12,8,89⟩,149,1⟩
private theorem he3101x100 : proved 3101 3349 e3101x100 := paired (lo:=3101) (hi:=3349) dat61_83_26_12 sav83_26_12_1_149 sav83_26_12_8_89 (by decide +kernel)
private def e3101x101 : Device := ⟨⟨78,106,33,33,15,14,101⟩,224,2⟩
private theorem he3101x101 : proved 3101 3349 e3101x101 := paired (lo:=3101) (hi:=3349) dat78_106_33_15 sav106_33_15_2_224 sav106_33_15_14_101 (by decide +kernel)
private def e3101x102 : Device := ⟨⟨107,147,41,41,18,23,336⟩,91495,18⟩
private theorem he3101x102 : proved 3101 3349 e3101x102 := paired (lo:=3101) (hi:=3349) dat107_147_41_18 sav147_41_18_18_91495 sav147_41_18_23_336 (by decide +kernel)
private def e3101x103 : Device := ⟨⟨28,38,11,11,5,0,102⟩,140,0⟩
private theorem he3101x103 : proved 3101 3349 e3101x103 := paired (lo:=3101) (hi:=3349) dat28_38_11_5 sav38_11_5_0_140 sav38_11_5_0_102 (by decide +kernel)
private def e3101x104 : Device := ⟨⟨30,41,12,12,5,0,65⟩,140,0⟩
private theorem he3101x104 : proved 3101 3349 e3101x104 := paired (lo:=3101) (hi:=3349) dat30_41_12_5 sav41_12_5_0_140 sav41_12_5_0_65 (by decide +kernel)
private def e3101x105 : Device := ⟨⟨34,46,14,14,6,1,69⟩,140,0⟩
private theorem he3101x105 : proved 3101 3349 e3101x105 := paired (lo:=3101) (hi:=3349) dat34_46_14_6 sav46_14_6_0_140 sav46_14_6_1_69 (by decide +kernel)
private def e3101x106 : Device := ⟨⟨41,56,16,16,7,3,80⟩,140,0⟩
private theorem he3101x106 : proved 3101 3349 e3101x106 := paired (lo:=3101) (hi:=3349) dat41_56_16_7 sav56_16_7_0_140 sav56_16_7_3_80 (by decide +kernel)
private def e3101x107 : Device := ⟨⟨49,67,20,20,9,5,72⟩,140,0⟩
private theorem he3101x107 : proved 3101 3349 e3101x107 := paired (lo:=3101) (hi:=3349) dat49_67_20_9 sav67_20_9_0_140 sav67_20_9_5_72 (by decide +kernel)
private def e3101x108 : Device := ⟨⟨61,83,26,26,12,10,82⟩,281,1⟩
private theorem he3101x108 : proved 3101 3349 e3101x108 := paired (lo:=3101) (hi:=3349) dat61_83_26_12 sav83_26_12_1_281 sav83_26_12_10_82 (by decide +kernel)
private def e3101x109 : Device := ⟨⟨78,106,33,33,15,18,98⟩,281,1⟩
private theorem he3101x109 : proved 3101 3349 e3101x109 := paired (lo:=3101) (hi:=3349) dat78_106_33_15 sav106_33_15_1_281 sav106_33_15_18_98 (by decide +kernel)
private def e3101x110 : Device := ⟨⟨111,152,43,43,19,24,322⟩,28718,19⟩
private theorem he3101x110 : proved 3101 3349 e3101x110 := paired (lo:=3101) (hi:=3349) dat111_152_43_19 sav152_43_19_19_28718 sav152_43_19_24_322 (by decide +kernel)
private def e3101x111 : Device := ⟨⟨111,152,43,43,19,24,327⟩,11825,19⟩
private theorem he3101x111 : proved 3101 3349 e3101x111 := paired (lo:=3101) (hi:=3349) dat111_152_43_19 sav152_43_19_19_11825 sav152_43_19_24_327 (by decide +kernel)
private def e3101x112 : Device := ⟨⟨54,74,22,22,10,9,69⟩,400,0⟩
private theorem he3101x112 : proved 3101 3349 e3101x112 := paired (lo:=3101) (hi:=3349) dat54_74_22_10 sav74_22_10_0_400 sav74_22_10_9_69 (by decide +kernel)
private def e3101x113 : Device := ⟨⟨74,101,31,31,14,19,83⟩,400,0⟩
private theorem he3101x113 : proved 3101 3349 e3101x113 := paired (lo:=3101) (hi:=3349) dat74_101_31_14 sav101_31_14_0_400 sav101_31_14_19_83 (by decide +kernel)
private def e3101x114 : Device := ⟨⟨111,152,43,43,19,24,342⟩,4658,19⟩
private theorem he3101x114 : proved 3101 3349 e3101x114 := paired (lo:=3101) (hi:=3349) dat111_152_43_19 sav152_43_19_19_4658 sav152_43_19_24_342 (by decide +kernel)

private theorem band3101_8_2_35 : Slab 3101 3349 8 2 1 1 35 23610000000000000 :=
  slab_of (h:=((5915289,1555713,675414,1560423),50000)) (D:=28) (s:=e3101x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x0, (by simp)⟩) (by decide +kernel)

private theorem band3101_8_2_74 : Slab 3101 3349 8 2 1 36 74 23610000000000000 :=
  slab_of (h:=((4960228,1331876,586768,1335516),50000)) (D:=28) (s:=e3101x1) (ss:=[e3101x2, e3101x3, e3101x4, e3101x5, e3101x6, e3101x7, e3101x8])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x1, (List.forall_mem_cons.mpr ⟨he3101x2, (List.forall_mem_cons.mpr ⟨he3101x3, (List.forall_mem_cons.mpr ⟨he3101x4, (List.forall_mem_cons.mpr ⟨he3101x5, (List.forall_mem_cons.mpr ⟨he3101x6, (List.forall_mem_cons.mpr ⟨he3101x7, (List.forall_mem_cons.mpr ⟨he3101x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_2_140 : Slab 3101 3349 8 2 1 75 140 23610000000000000 :=
  slab_of (h:=((4973855,1335535,588380,1339185),50000)) (D:=28) (s:=e3101x9) (ss:=[e3101x10, e3101x11, e3101x12, e3101x13, e3101x14, e3101x15, e3101x16])
    (a':=75) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x9, (List.forall_mem_cons.mpr ⟨he3101x10, (List.forall_mem_cons.mpr ⟨he3101x11, (List.forall_mem_cons.mpr ⟨he3101x12, (List.forall_mem_cons.mpr ⟨he3101x13, (List.forall_mem_cons.mpr ⟨he3101x14, (List.forall_mem_cons.mpr ⟨he3101x15, (List.forall_mem_cons.mpr ⟨he3101x16, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_2_257 : Slab 3101 3349 8 2 1 141 257 23610000000000000 :=
  slab_of (h:=((4830750,1300743,576639,1304133),50000)) (D:=28) (s:=e3101x17) (ss:=[e3101x18, e3101x19, e3101x20, e3101x21, e3101x22, e3101x23, e3101x24])
    (a':=141) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x17, (List.forall_mem_cons.mpr ⟨he3101x18, (List.forall_mem_cons.mpr ⟨he3101x19, (List.forall_mem_cons.mpr ⟨he3101x20, (List.forall_mem_cons.mpr ⟨he3101x21, (List.forall_mem_cons.mpr ⟨he3101x22, (List.forall_mem_cons.mpr ⟨he3101x23, (List.forall_mem_cons.mpr ⟨he3101x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_2_400 : Slab 3101 3349 8 2 1 258 400 23610000000000000 :=
  slab_of (h:=((4916250,1323765,586845,1327215),50000)) (D:=28) (s:=e3101x25) (ss:=[e3101x26, e3101x27, e3101x28, e3101x29, e3101x30, e3101x31, e3101x32])
    (a':=258) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x25, (List.forall_mem_cons.mpr ⟨he3101x26, (List.forall_mem_cons.mpr ⟨he3101x27, (List.forall_mem_cons.mpr ⟨he3101x28, (List.forall_mem_cons.mpr ⟨he3101x29, (List.forall_mem_cons.mpr ⟨he3101x30, (List.forall_mem_cons.mpr ⟨he3101x31, (List.forall_mem_cons.mpr ⟨he3101x32, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_2_617 : Slab 3101 3349 8 2 1 401 617 23610000000000000 :=
  slab_of (h:=((5144250,1385157,614061,1388767),50000)) (D:=28) (s:=e3101x33) (ss:=[e3101x34, e3101x35, e3101x36, e3101x37, e3101x38, e3101x39, e3101x40])
    (a':=401) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x33, (List.forall_mem_cons.mpr ⟨he3101x34, (List.forall_mem_cons.mpr ⟨he3101x35, (List.forall_mem_cons.mpr ⟨he3101x36, (List.forall_mem_cons.mpr ⟨he3101x37, (List.forall_mem_cons.mpr ⟨he3101x38, (List.forall_mem_cons.mpr ⟨he3101x39, (List.forall_mem_cons.mpr ⟨he3101x40, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3101_8_2 : Slab 3101 3349 8 2 1 1 617 23610000000000000 :=
  (Slab.join band3101_8_2_35 (Slab.join band3101_8_2_74 (Slab.join band3101_8_2_140 (Slab.join band3101_8_2_257 (Slab.join band3101_8_2_400 band3101_8_2_617)))))

private theorem band3101_8_3_35 : Slab 3101 3349 8 3 1 1 35 32600000000000000 :=
  slab_of (h:=((5618025,1552950,623790,1557300),50000)) (D:=39) (s:=e3101x41) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x41, (by simp)⟩) (by decide +kernel)

private theorem band3101_8_3_74 : Slab 3101 3349 8 3 1 36 74 32600000000000000 :=
  slab_of (h:=((4876794,1378026,565812,1381536),50000)) (D:=39) (s:=e3101x42) (ss:=[e3101x43, e3101x44, e3101x45, e3101x46, e3101x47, e3101x7, e3101x48])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x42, (List.forall_mem_cons.mpr ⟨he3101x43, (List.forall_mem_cons.mpr ⟨he3101x44, (List.forall_mem_cons.mpr ⟨he3101x45, (List.forall_mem_cons.mpr ⟨he3101x46, (List.forall_mem_cons.mpr ⟨he3101x47, (List.forall_mem_cons.mpr ⟨he3101x7, (List.forall_mem_cons.mpr ⟨he3101x48, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_3_140 : Slab 3101 3349 8 3 1 75 140 32600000000000000 :=
  slab_of (h:=((4845000,1365100,548080,1368500),50000)) (D:=39) (s:=e3101x49) (ss:=[e3101x50, e3101x51, e3101x52, e3101x53, e3101x54, e3101x55, e3101x56])
    (a':=75) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x49, (List.forall_mem_cons.mpr ⟨he3101x50, (List.forall_mem_cons.mpr ⟨he3101x51, (List.forall_mem_cons.mpr ⟨he3101x52, (List.forall_mem_cons.mpr ⟨he3101x53, (List.forall_mem_cons.mpr ⟨he3101x54, (List.forall_mem_cons.mpr ⟨he3101x55, (List.forall_mem_cons.mpr ⟨he3101x56, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_3_257 : Slab 3101 3349 8 3 1 141 257 32600000000000000 :=
  slab_of (h:=((4887750,1377145,552916,1380575),50000)) (D:=39) (s:=e3101x57) (ss:=[e3101x58, e3101x59, e3101x60, e3101x61, e3101x62, e3101x63, e3101x64])
    (a':=141) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x57, (List.forall_mem_cons.mpr ⟨he3101x58, (List.forall_mem_cons.mpr ⟨he3101x59, (List.forall_mem_cons.mpr ⟨he3101x60, (List.forall_mem_cons.mpr ⟨he3101x61, (List.forall_mem_cons.mpr ⟨he3101x62, (List.forall_mem_cons.mpr ⟨he3101x63, (List.forall_mem_cons.mpr ⟨he3101x64, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_3_400 : Slab 3101 3349 8 3 1 258 400 32600000000000000 :=
  slab_of (h:=((4878404,1370736,568134,1374076),50000)) (D:=39) (s:=e3101x65) (ss:=[e3101x66, e3101x67, e3101x68, e3101x69, e3101x70, e3101x71, e3101x72])
    (a':=258) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x65, (List.forall_mem_cons.mpr ⟨he3101x66, (List.forall_mem_cons.mpr ⟨he3101x67, (List.forall_mem_cons.mpr ⟨he3101x68, (List.forall_mem_cons.mpr ⟨he3101x69, (List.forall_mem_cons.mpr ⟨he3101x70, (List.forall_mem_cons.mpr ⟨he3101x71, (List.forall_mem_cons.mpr ⟨he3101x72, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_8_3_617 : Slab 3101 3349 8 3 1 401 617 32600000000000000 :=
  slab_of (h:=((5095467,1440504,597051,1444014),50000)) (D:=39) (s:=e3101x73) (ss:=[e3101x74, e3101x75, e3101x76, e3101x77, e3101x78, e3101x79, e3101x80])
    (a':=401) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x73, (List.forall_mem_cons.mpr ⟨he3101x74, (List.forall_mem_cons.mpr ⟨he3101x75, (List.forall_mem_cons.mpr ⟨he3101x76, (List.forall_mem_cons.mpr ⟨he3101x77, (List.forall_mem_cons.mpr ⟨he3101x78, (List.forall_mem_cons.mpr ⟨he3101x79, (List.forall_mem_cons.mpr ⟨he3101x80, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3101_8_3 : Slab 3101 3349 8 3 1 1 617 32600000000000000 :=
  (Slab.join band3101_8_3_35 (Slab.join band3101_8_3_74 (Slab.join band3101_8_3_140 (Slab.join band3101_8_3_257 (Slab.join band3101_8_3_400 band3101_8_3_617)))))

private theorem band3101_11_3_35 : Slab 3101 3349 11 3 1 1 35 39360000000000000 :=
  slab_of (h:=((5850315,1552950,623790,1557300),50000)) (D:=57) (s:=e3101x41) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x41, (by simp)⟩) (by decide +kernel)

private theorem band3101_11_3_74 : Slab 3101 3349 11 3 1 36 74 39360000000000000 :=
  slab_of (h:=((5066433,1370174,562588,1373664),50000)) (D:=57) (s:=e3101x42) (ss:=[e3101x43, e3101x44, e3101x45, e3101x81, e3101x47, e3101x7, e3101x82])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x42, (List.forall_mem_cons.mpr ⟨he3101x43, (List.forall_mem_cons.mpr ⟨he3101x44, (List.forall_mem_cons.mpr ⟨he3101x45, (List.forall_mem_cons.mpr ⟨he3101x81, (List.forall_mem_cons.mpr ⟨he3101x47, (List.forall_mem_cons.mpr ⟨he3101x7, (List.forall_mem_cons.mpr ⟨he3101x82, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_11_3_140 : Slab 3101 3349 11 3 1 75 140 39360000000000000 :=
  slab_of (h:=((5026560,1365100,548080,1368500),50000)) (D:=57) (s:=e3101x83) (ss:=[e3101x84, e3101x85, e3101x52, e3101x86, e3101x54, e3101x55, e3101x87])
    (a':=75) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x83, (List.forall_mem_cons.mpr ⟨he3101x84, (List.forall_mem_cons.mpr ⟨he3101x85, (List.forall_mem_cons.mpr ⟨he3101x52, (List.forall_mem_cons.mpr ⟨he3101x86, (List.forall_mem_cons.mpr ⟨he3101x54, (List.forall_mem_cons.mpr ⟨he3101x55, (List.forall_mem_cons.mpr ⟨he3101x87, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_11_3_257 : Slab 3101 3349 11 3 1 141 257 39360000000000000 :=
  slab_of (h:=((4966830,1354320,561330,1357620),50000)) (D:=57) (s:=e3101x57) (ss:=[e3101x58, e3101x59, e3101x60, e3101x61, e3101x62, e3101x63, e3101x88])
    (a':=141) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x57, (List.forall_mem_cons.mpr ⟨he3101x58, (List.forall_mem_cons.mpr ⟨he3101x59, (List.forall_mem_cons.mpr ⟨he3101x60, (List.forall_mem_cons.mpr ⟨he3101x61, (List.forall_mem_cons.mpr ⟨he3101x62, (List.forall_mem_cons.mpr ⟨he3101x63, (List.forall_mem_cons.mpr ⟨he3101x88, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_11_3_400 : Slab 3101 3349 11 3 1 258 400 39360000000000000 :=
  slab_of (h:=((5056760,1370736,568134,1374076),50000)) (D:=57) (s:=e3101x65) (ss:=[e3101x66, e3101x67, e3101x68, e3101x69, e3101x70, e3101x71, e3101x89])
    (a':=258) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x65, (List.forall_mem_cons.mpr ⟨he3101x66, (List.forall_mem_cons.mpr ⟨he3101x67, (List.forall_mem_cons.mpr ⟨he3101x68, (List.forall_mem_cons.mpr ⟨he3101x69, (List.forall_mem_cons.mpr ⟨he3101x70, (List.forall_mem_cons.mpr ⟨he3101x71, (List.forall_mem_cons.mpr ⟨he3101x89, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_11_3_617 : Slab 3101 3349 11 3 1 401 617 39360000000000000 :=
  slab_of (h:=((5269194,1434006,581742,1437426),50000)) (D:=57) (s:=e3101x73) (ss:=[e3101x74, e3101x75, e3101x76, e3101x90, e3101x91, e3101x92, e3101x93])
    (a':=401) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x73, (List.forall_mem_cons.mpr ⟨he3101x74, (List.forall_mem_cons.mpr ⟨he3101x75, (List.forall_mem_cons.mpr ⟨he3101x76, (List.forall_mem_cons.mpr ⟨he3101x90, (List.forall_mem_cons.mpr ⟨he3101x91, (List.forall_mem_cons.mpr ⟨he3101x92, (List.forall_mem_cons.mpr ⟨he3101x93, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3101_11_3 : Slab 3101 3349 11 3 1 1 617 39360000000000000 :=
  (Slab.join band3101_11_3_35 (Slab.join band3101_11_3_74 (Slab.join band3101_11_3_140 (Slab.join band3101_11_3_257 (Slab.join band3101_11_3_400 band3101_11_3_617)))))

private theorem band3101_12_4_35 : Slab 3101 3349 12 4 2 1 35 59370000000000000 :=
  slab_of (h:=((5609844,1569333,695709,1573423),50000)) (D:=80) (s:=e3101x94) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x94, (by simp)⟩) (by decide +kernel)

private theorem band3101_12_4_74 : Slab 3101 3349 12 4 2 36 74 59370000000000000 :=
  slab_of (h:=((5012270,1404655,629465,1408005),50000)) (D:=80) (s:=e3101x1) (ss:=[e3101x95, e3101x96, e3101x97, e3101x5, e3101x6, e3101x7, e3101x98])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x1, (List.forall_mem_cons.mpr ⟨he3101x95, (List.forall_mem_cons.mpr ⟨he3101x96, (List.forall_mem_cons.mpr ⟨he3101x97, (List.forall_mem_cons.mpr ⟨he3101x5, (List.forall_mem_cons.mpr ⟨he3101x6, (List.forall_mem_cons.mpr ⟨he3101x7, (List.forall_mem_cons.mpr ⟨he3101x98, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_12_4_140 : Slab 3101 3349 12 4 2 75 140 59370000000000000 :=
  slab_of (h:=((5027232,1408848,631344,1412208),50000)) (D:=80) (s:=e3101x9) (ss:=[e3101x10, e3101x99, e3101x12, e3101x13, e3101x100, e3101x101, e3101x102])
    (a':=75) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x9, (List.forall_mem_cons.mpr ⟨he3101x10, (List.forall_mem_cons.mpr ⟨he3101x99, (List.forall_mem_cons.mpr ⟨he3101x12, (List.forall_mem_cons.mpr ⟨he3101x13, (List.forall_mem_cons.mpr ⟨he3101x100, (List.forall_mem_cons.mpr ⟨he3101x101, (List.forall_mem_cons.mpr ⟨he3101x102, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_12_4_257 : Slab 3101 3349 12 4 2 141 257 59370000000000000 :=
  slab_of (h:=((4961054,1407462,633696,1410682),50000)) (D:=80) (s:=e3101x103) (ss:=[e3101x104, e3101x105, e3101x106, e3101x107, e3101x108, e3101x109, e3101x110])
    (a':=141) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x103, (List.forall_mem_cons.mpr ⟨he3101x104, (List.forall_mem_cons.mpr ⟨he3101x105, (List.forall_mem_cons.mpr ⟨he3101x106, (List.forall_mem_cons.mpr ⟨he3101x107, (List.forall_mem_cons.mpr ⟨he3101x108, (List.forall_mem_cons.mpr ⟨he3101x109, (List.forall_mem_cons.mpr ⟨he3101x110, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_12_4_400 : Slab 3101 3349 12 4 2 258 400 59370000000000000 :=
  slab_of (h:=((5038089,1429317,643536,1432587),50000)) (D:=80) (s:=e3101x25) (ss:=[e3101x26, e3101x27, e3101x28, e3101x29, e3101x30, e3101x31, e3101x111])
    (a':=258) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x25, (List.forall_mem_cons.mpr ⟨he3101x26, (List.forall_mem_cons.mpr ⟨he3101x27, (List.forall_mem_cons.mpr ⟨he3101x28, (List.forall_mem_cons.mpr ⟨he3101x29, (List.forall_mem_cons.mpr ⟨he3101x30, (List.forall_mem_cons.mpr ⟨he3101x31, (List.forall_mem_cons.mpr ⟨he3101x111, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band3101_12_4_617 : Slab 3101 3349 12 4 2 401 617 59370000000000000 :=
  slab_of (h:=((5269194,1494882,673056,1498302),50000)) (D:=80) (s:=e3101x33) (ss:=[e3101x34, e3101x35, e3101x36, e3101x37, e3101x112, e3101x113, e3101x114])
    (a':=401) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he3101x33, (List.forall_mem_cons.mpr ⟨he3101x34, (List.forall_mem_cons.mpr ⟨he3101x35, (List.forall_mem_cons.mpr ⟨he3101x36, (List.forall_mem_cons.mpr ⟨he3101x37, (List.forall_mem_cons.mpr ⟨he3101x112, (List.forall_mem_cons.mpr ⟨he3101x113, (List.forall_mem_cons.mpr ⟨he3101x114, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band3101_12_4 : Slab 3101 3349 12 4 2 1 617 59370000000000000 :=
  (Slab.join band3101_12_4_35 (Slab.join band3101_12_4_74 (Slab.join band3101_12_4_140 (Slab.join band3101_12_4_257 (Slab.join band3101_12_4_400 band3101_12_4_617)))))

end Koala7049.Lift
