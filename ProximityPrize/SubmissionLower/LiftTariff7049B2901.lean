import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G10
import ProximityPrize.SubmissionLower.LiftFact7049G11
import ProximityPrize.SubmissionLower.LiftFact7049G12
import ProximityPrize.SubmissionLower.LiftFact7049G13
import ProximityPrize.SubmissionLower.LiftFact7049G14
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.LiftFact7049G8
import ProximityPrize.SubmissionLower.LiftFact7049G9
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G21
import ProximityPrize.SubmissionLower.Main7049G7
import ProximityPrize.SubmissionLower.Main7049G9
import ProximityPrize.SubmissionLower.Slab7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049.Lift
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7039.Projection (Device proved)
open Koala7049.Facts
private def e2901x0 : Device := ⟨⟨97,133,37,37,16,21,545⟩,250000,16⟩
private theorem he2901x0 : proved 2901 3100 e2901x0 := paired (lo:=2901) (hi:=3100) dat97_133_37_16 sav133_37_16_16_250000 sav133_37_16_21_545 (by decide +kernel)
private def e2901x1 : Device := ⟨⟨107,147,41,41,18,23,402⟩,250000,18⟩
private theorem he2901x1 : proved 2901 3100 e2901x1 := paired (lo:=2901) (hi:=3100) dat107_147_41_18 sav147_41_18_18_250000 sav147_41_18_23_402 (by decide +kernel)
private def e2901x2 : Device := ⟨⟨81,110,35,35,16,9,123⟩,107,2⟩
private theorem he2901x2 : proved 2901 3100 e2901x2 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_9_123 (by decide +kernel)
private def e2901x3 : Device := ⟨⟨72,98,31,31,14,7,113⟩,107,2⟩
private theorem he2901x3 : proved 2901 3100 e2901x3 := paired (lo:=2901) (hi:=3100) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_7_113 (by decide +kernel)
private def e2901x4 : Device := ⟨⟨64,87,27,27,12,5,105⟩,107,2⟩
private theorem he2901x4 : proved 2901 3100 e2901x4 := paired (lo:=2901) (hi:=3100) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_5_105 (by decide +kernel)
private def e2901x5 : Device := ⟨⟨58,79,24,24,11,4,109⟩,107,2⟩
private theorem he2901x5 : proved 2901 3100 e2901x5 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_2_107 sav79_24_11_4_109 (by decide +kernel)
private def e2901x6 : Device := ⟨⟨53,72,22,22,10,3,108⟩,107,2⟩
private theorem he2901x6 : proved 2901 3100 e2901x6 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_2_107 sav72_22_10_3_108 (by decide +kernel)
private def e2901x7 : Device := ⟨⟨49,67,20,20,9,2,105⟩,107,2⟩
private theorem he2901x7 : proved 2901 3100 e2901x7 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_2_107 sav67_20_9_2_105 (by decide +kernel)
private def e2901x8 : Device := ⟨⟨44,60,18,18,8,1,104⟩,107,2⟩
private theorem he2901x8 : proved 2901 3100 e2901x8 := paired (lo:=2901) (hi:=3100) dat44_60_18_8 sav60_18_8_2_107 sav60_18_8_1_104 (by decide +kernel)
private def e2901x9 : Device := ⟨⟨111,152,43,43,19,24,373⟩,90293,19⟩
private theorem he2901x9 : proved 2901 3100 e2901x9 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_90293 sav152_43_19_24_373 (by decide +kernel)
private def e2901x10 : Device := ⟨⟨80,109,34,34,16,15,111⟩,233,2⟩
private theorem he2901x10 : proved 2901 3100 e2901x10 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_2_233 sav109_34_16_15_111 (by decide +kernel)
private def e2901x11 : Device := ⟨⟨67,91,28,28,13,10,105⟩,233,2⟩
private theorem he2901x11 : proved 2901 3100 e2901x11 := paired (lo:=2901) (hi:=3100) dat67_91_28_13 sav91_28_13_2_233 sav91_28_13_10_105 (by decide +kernel)
private def e2901x12 : Device := ⟨⟨55,75,23,23,11,5,83⟩,155,1⟩
private theorem he2901x12 : proved 2901 3100 e2901x12 := paired (lo:=2901) (hi:=3100) dat55_75_23_11 sav75_23_11_1_155 sav75_23_11_5_83 (by decide +kernel)
private def e2901x13 : Device := ⟨⟨47,64,19,19,9,3,88⟩,155,1⟩
private theorem he2901x13 : proved 2901 3100 e2901x13 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_1_155 sav64_19_9_3_88 (by decide +kernel)
private def e2901x14 : Device := ⟨⟨42,57,17,17,8,2,98⟩,155,1⟩
private theorem he2901x14 : proved 2901 3100 e2901x14 := paired (lo:=2901) (hi:=3100) dat42_57_17_8 sav57_17_8_1_155 sav57_17_8_2_98 (by decide +kernel)
private def e2901x15 : Device := ⟨⟨38,52,15,15,7,1,104⟩,155,1⟩
private theorem he2901x15 : proved 2901 3100 e2901x15 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_1_155 sav52_15_7_1_104 (by decide +kernel)
private def e2901x16 : Device := ⟨⟨33,45,13,13,6,0,102⟩,77,0⟩
private theorem he2901x16 : proved 2901 3100 e2901x16 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_77 sav45_13_6_0_102 (by decide +kernel)
private def e2901x17 : Device := ⟨⟨111,152,43,43,19,24,376⟩,27447,19⟩
private theorem he2901x17 : proved 2901 3100 e2901x17 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_27447 sav152_43_19_24_376 (by decide +kernel)
private def e2901x18 : Device := ⟨⟨80,109,34,34,16,18,101⟩,291,1⟩
private theorem he2901x18 : proved 2901 3100 e2901x18 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_291 sav109_34_16_18_101 (by decide +kernel)
private def e2901x19 : Device := ⟨⟨63,86,26,26,12,9,81⟩,291,1⟩
private theorem he2901x19 : proved 2901 3100 e2901x19 := paired (lo:=2901) (hi:=3100) dat63_86_26_12 sav86_26_12_1_291 sav86_26_12_9_81 (by decide +kernel)
private def e2901x20 : Device := ⟨⟨49,67,20,20,9,5,84⟩,145,0⟩
private theorem he2901x20 : proved 2901 3100 e2901x20 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_0_145 sav67_20_9_5_84 (by decide +kernel)
private def e2901x21 : Device := ⟨⟨40,55,16,16,7,2,77⟩,145,0⟩
private theorem he2901x21 : proved 2901 3100 e2901x21 := paired (lo:=2901) (hi:=3100) dat40_55_16_7 sav55_16_7_0_145 sav55_16_7_2_77 (by decide +kernel)
private def e2901x22 : Device := ⟨⟨35,48,14,14,6,1,85⟩,145,0⟩
private theorem he2901x22 : proved 2901 3100 e2901x22 := paired (lo:=2901) (hi:=3100) dat35_48_14_6 sav48_14_6_0_145 sav48_14_6_1_85 (by decide +kernel)
private def e2901x23 : Device := ⟨⟨32,44,12,12,5,0,86⟩,145,0⟩
private theorem he2901x23 : proved 2901 3100 e2901x23 := paired (lo:=2901) (hi:=3100) dat32_44_12_5 sav44_12_5_0_145 sav44_12_5_0_86 (by decide +kernel)
private def e2901x24 : Device := ⟨⟨30,41,11,11,5,0,157⟩,145,0⟩
private theorem he2901x24 : proved 2901 3100 e2901x24 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_145 sav41_11_5_0_157 (by decide +kernel)
private def e2901x25 : Device := ⟨⟨113,155,44,44,19,25,369⟩,12457,19⟩
private theorem he2901x25 : proved 2901 3100 e2901x25 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_12457 sav155_44_19_25_369 (by decide +kernel)
private def e2901x26 : Device := ⟨⟨80,109,34,34,16,20,95⟩,535,1⟩
private theorem he2901x26 : proved 2901 3100 e2901x26 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_535 sav109_34_16_20_95 (by decide +kernel)
private def e2901x27 : Device := ⟨⟨60,82,25,25,12,11,84⟩,267,0⟩
private theorem he2901x27 : proved 2901 3100 e2901x27 := paired (lo:=2901) (hi:=3100) dat60_82_25_12 sav82_25_12_0_267 sav82_25_12_11_84 (by decide +kernel)
private def e2901x28 : Device := ⟨⟨47,64,19,19,9,5,74⟩,267,0⟩
private theorem he2901x28 : proved 2901 3100 e2901x28 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_0_267 sav64_19_9_5_74 (by decide +kernel)
private def e2901x29 : Device := ⟨⟨38,52,15,15,7,2,74⟩,267,0⟩
private theorem he2901x29 : proved 2901 3100 e2901x29 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_267 sav52_15_7_2_74 (by decide +kernel)
private def e2901x30 : Device := ⟨⟨33,45,13,13,6,1,92⟩,267,0⟩
private theorem he2901x30 : proved 2901 3100 e2901x30 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_267 sav45_13_6_1_92 (by decide +kernel)
private def e2901x31 : Device := ⟨⟨30,41,11,11,5,0,105⟩,267,0⟩
private theorem he2901x31 : proved 2901 3100 e2901x31 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_267 sav41_11_5_0_105 (by decide +kernel)
private def e2901x32 : Device := ⟨⟨28,38,11,11,5,0,154⟩,267,0⟩
private theorem he2901x32 : proved 2901 3100 e2901x32 := paired (lo:=2901) (hi:=3100) dat28_38_11_5 sav38_11_5_0_267 sav38_11_5_0_154 (by decide +kernel)
private def e2901x33 : Device := ⟨⟨115,158,45,45,20,25,368⟩,6499,20⟩
private theorem he2901x33 : proved 2901 3100 e2901x33 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_6499 sav158_45_20_25_368 (by decide +kernel)
private def e2901x34 : Device := ⟨⟨78,106,33,33,15,21,93⟩,394,0⟩
private theorem he2901x34 : proved 2901 3100 e2901x34 := paired (lo:=2901) (hi:=3100) dat78_106_33_15 sav106_33_15_0_394 sav106_33_15_21_93 (by decide +kernel)
private def e2901x35 : Device := ⟨⟨58,79,24,24,11,10,75⟩,394,0⟩
private theorem he2901x35 : proved 2901 3100 e2901x35 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_0_394 sav79_24_11_10_75 (by decide +kernel)
private def e2901x36 : Device := ⟨⟨46,63,18,18,8,5,76⟩,394,0⟩
private theorem he2901x36 : proved 2901 3100 e2901x36 := paired (lo:=2901) (hi:=3100) dat46_63_18_8 sav63_18_8_0_394 sav63_18_8_5_76 (by decide +kernel)
private def e2901x37 : Device := ⟨⟨38,52,15,15,7,2,68⟩,394,0⟩
private theorem he2901x37 : proved 2901 3100 e2901x37 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_394 sav52_15_7_2_68 (by decide +kernel)
private def e2901x38 : Device := ⟨⟨33,45,13,13,6,1,83⟩,394,0⟩
private theorem he2901x38 : proved 2901 3100 e2901x38 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_394 sav45_13_6_1_83 (by decide +kernel)
private def e2901x39 : Device := ⟨⟨30,41,11,11,5,0,93⟩,394,0⟩
private theorem he2901x39 : proved 2901 3100 e2901x39 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_394 sav41_11_5_0_93 (by decide +kernel)
private def e2901x40 : Device := ⟨⟨29,40,10,10,5,0,263⟩,394,0⟩
private theorem he2901x40 : proved 2901 3100 e2901x40 := paired (lo:=2901) (hi:=3100) dat29_40_10_5 sav40_10_5_0_394 sav40_10_5_0_263 (by decide +kernel)
private def e2901x41 : Device := ⟨⟨115,158,45,45,20,25,370⟩,5859,20⟩
private theorem he2901x41 : proved 2901 3100 e2901x41 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_5859 sav158_45_20_25_370 (by decide +kernel)
private def e2901x42 : Device := ⟨⟨99,136,38,38,16,22,502⟩,250000,16⟩
private theorem he2901x42 : proved 2901 3100 e2901x42 := paired (lo:=2901) (hi:=3100) dat99_136_38_16 sav136_38_16_16_250000 sav136_38_16_22_502 (by decide +kernel)
private def e2901x43 : Device := ⟨⟨108,148,42,42,18,24,391⟩,250000,18⟩
private theorem he2901x43 : proved 2901 3100 e2901x43 := paired (lo:=2901) (hi:=3100) dat108_148_42_18 sav148_42_18_18_250000 sav148_42_18_24_391 (by decide +kernel)
private def e2901x44 : Device := ⟨⟨81,110,35,35,16,9,123⟩,107,2⟩
private theorem he2901x44 : proved 2901 3100 e2901x44 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_9_123 (by decide +kernel)
private def e2901x45 : Device := ⟨⟨72,98,31,31,14,7,113⟩,107,2⟩
private theorem he2901x45 : proved 2901 3100 e2901x45 := paired (lo:=2901) (hi:=3100) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_7_113 (by decide +kernel)
private def e2901x46 : Device := ⟨⟨64,87,27,27,12,5,105⟩,107,2⟩
private theorem he2901x46 : proved 2901 3100 e2901x46 := paired (lo:=2901) (hi:=3100) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_5_105 (by decide +kernel)
private def e2901x47 : Device := ⟨⟨57,78,24,24,11,4,110⟩,107,2⟩
private theorem he2901x47 : proved 2901 3100 e2901x47 := paired (lo:=2901) (hi:=3100) dat57_78_24_11 sav78_24_11_2_107 sav78_24_11_4_110 (by decide +kernel)
private def e2901x48 : Device := ⟨⟨53,72,22,22,10,3,108⟩,107,2⟩
private theorem he2901x48 : proved 2901 3100 e2901x48 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_2_107 sav72_22_10_3_108 (by decide +kernel)
private def e2901x49 : Device := ⟨⟨49,67,20,20,9,2,105⟩,107,2⟩
private theorem he2901x49 : proved 2901 3100 e2901x49 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_2_107 sav67_20_9_2_105 (by decide +kernel)
private def e2901x50 : Device := ⟨⟨44,60,18,18,8,1,104⟩,107,2⟩
private theorem he2901x50 : proved 2901 3100 e2901x50 := paired (lo:=2901) (hi:=3100) dat44_60_18_8 sav60_18_8_2_107 sav60_18_8_1_104 (by decide +kernel)
private def e2901x51 : Device := ⟨⟨113,155,44,44,19,25,360⟩,90293,19⟩
private theorem he2901x51 : proved 2901 3100 e2901x51 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_90293 sav155_44_19_25_360 (by decide +kernel)
private def e2901x52 : Device := ⟨⟨80,109,34,34,15,14,104⟩,233,2⟩
private theorem he2901x52 : proved 2901 3100 e2901x52 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_2_233 sav109_34_15_14_104 (by decide +kernel)
private def e2901x53 : Device := ⟨⟨67,91,28,28,12,9,96⟩,233,2⟩
private theorem he2901x53 : proved 2901 3100 e2901x53 := paired (lo:=2901) (hi:=3100) dat67_91_28_12 sav91_28_12_2_233 sav91_28_12_9_96 (by decide +kernel)
private def e2901x54 : Device := ⟨⟨55,75,23,23,10,5,84⟩,155,1⟩
private theorem he2901x54 : proved 2901 3100 e2901x54 := paired (lo:=2901) (hi:=3100) dat55_75_23_10 sav75_23_10_1_155 sav75_23_10_5_84 (by decide +kernel)
private def e2901x55 : Device := ⟨⟨47,64,19,19,8,3,90⟩,155,1⟩
private theorem he2901x55 : proved 2901 3100 e2901x55 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_1_155 sav64_19_8_3_90 (by decide +kernel)
private def e2901x56 : Device := ⟨⟨42,57,17,17,7,2,103⟩,155,1⟩
private theorem he2901x56 : proved 2901 3100 e2901x56 := paired (lo:=2901) (hi:=3100) dat42_57_17_7 sav57_17_7_1_155 sav57_17_7_2_103 (by decide +kernel)
private def e2901x57 : Device := ⟨⟨38,52,15,15,6,1,113⟩,155,1⟩
private theorem he2901x57 : proved 2901 3100 e2901x57 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_1_155 sav52_15_6_1_113 (by decide +kernel)
private def e2901x58 : Device := ⟨⟨33,45,13,13,6,0,102⟩,77,0⟩
private theorem he2901x58 : proved 2901 3100 e2901x58 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_77 sav45_13_6_0_102 (by decide +kernel)
private def e2901x59 : Device := ⟨⟨113,155,44,44,19,25,363⟩,27447,19⟩
private theorem he2901x59 : proved 2901 3100 e2901x59 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_27447 sav155_44_19_25_363 (by decide +kernel)
private def e2901x60 : Device := ⟨⟨80,109,34,34,15,18,102⟩,291,1⟩
private theorem he2901x60 : proved 2901 3100 e2901x60 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_1_291 sav109_34_15_18_102 (by decide +kernel)
private def e2901x61 : Device := ⟨⟨63,86,26,26,11,10,90⟩,291,1⟩
private theorem he2901x61 : proved 2901 3100 e2901x61 := paired (lo:=2901) (hi:=3100) dat63_86_26_11 sav86_26_11_1_291 sav86_26_11_10_90 (by decide +kernel)
private def e2901x62 : Device := ⟨⟨50,68,21,21,9,5,79⟩,145,0⟩
private theorem he2901x62 : proved 2901 3100 e2901x62 := paired (lo:=2901) (hi:=3100) dat50_68_21_9 sav68_21_9_0_145 sav68_21_9_5_79 (by decide +kernel)
private def e2901x63 : Device := ⟨⟨41,56,17,17,7,2,69⟩,145,0⟩
private theorem he2901x63 : proved 2901 3100 e2901x63 := paired (lo:=2901) (hi:=3100) dat41_56_17_7 sav56_17_7_0_145 sav56_17_7_2_69 (by decide +kernel)
private def e2901x64 : Device := ⟨⟨35,48,14,14,6,1,85⟩,145,0⟩
private theorem he2901x64 : proved 2901 3100 e2901x64 := paired (lo:=2901) (hi:=3100) dat35_48_14_6 sav48_14_6_0_145 sav48_14_6_1_85 (by decide +kernel)
private def e2901x65 : Device := ⟨⟨31,42,12,12,5,0,95⟩,145,0⟩
private theorem he2901x65 : proved 2901 3100 e2901x65 := paired (lo:=2901) (hi:=3100) dat31_42_12_5 sav42_12_5_0_145 sav42_12_5_0_95 (by decide +kernel)
private def e2901x66 : Device := ⟨⟨29,40,11,11,5,0,179⟩,145,0⟩
private theorem he2901x66 : proved 2901 3100 e2901x66 := paired (lo:=2901) (hi:=3100) dat29_40_11_5 sav40_11_5_0_145 sav40_11_5_0_179 (by decide +kernel)
private def e2901x67 : Device := ⟨⟨113,155,44,44,19,25,369⟩,12457,19⟩
private theorem he2901x67 : proved 2901 3100 e2901x67 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_12457 sav155_44_19_25_369 (by decide +kernel)
private def e2901x68 : Device := ⟨⟨80,109,34,34,15,19,91⟩,535,1⟩
private theorem he2901x68 : proved 2901 3100 e2901x68 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_1_535 sav109_34_15_19_91 (by decide +kernel)
private def e2901x69 : Device := ⟨⟨61,83,25,25,11,11,84⟩,267,0⟩
private theorem he2901x69 : proved 2901 3100 e2901x69 := paired (lo:=2901) (hi:=3100) dat61_83_25_11 sav83_25_11_0_267 sav83_25_11_11_84 (by decide +kernel)
private def e2901x70 : Device := ⟨⟨47,64,19,19,8,5,75⟩,267,0⟩
private theorem he2901x70 : proved 2901 3100 e2901x70 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_267 sav64_19_8_5_75 (by decide +kernel)
private def e2901x71 : Device := ⟨⟨38,52,15,15,6,2,77⟩,267,0⟩
private theorem he2901x71 : proved 2901 3100 e2901x71 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_0_267 sav52_15_6_2_77 (by decide +kernel)
private def e2901x72 : Device := ⟨⟨33,45,13,13,5,1,105⟩,267,0⟩
private theorem he2901x72 : proved 2901 3100 e2901x72 := paired (lo:=2901) (hi:=3100) dat33_45_13_5 sav45_13_5_0_267 sav45_13_5_1_105 (by decide +kernel)
private def e2901x73 : Device := ⟨⟨30,41,11,11,4,0,133⟩,267,0⟩
private theorem he2901x73 : proved 2901 3100 e2901x73 := paired (lo:=2901) (hi:=3100) dat30_41_11_4 sav41_11_4_0_267 sav41_11_4_0_133 (by decide +kernel)
private def e2901x74 : Device := ⟨⟨28,38,11,11,4,0,250⟩,267,0⟩
private theorem he2901x74 : proved 2901 3100 e2901x74 := paired (lo:=2901) (hi:=3100) dat28_38_11_4 sav38_11_4_0_267 sav38_11_4_0_250 (by decide +kernel)
private def e2901x75 : Device := ⟨⟨116,159,45,45,19,26,369⟩,6499,19⟩
private theorem he2901x75 : proved 2901 3100 e2901x75 := paired (lo:=2901) (hi:=3100) dat116_159_45_19 sav159_45_19_19_6499 sav159_45_19_26_369 (by decide +kernel)
private def e2901x76 : Device := ⟨⟨80,109,34,34,15,21,90⟩,394,0⟩
private theorem he2901x76 : proved 2901 3100 e2901x76 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_0_394 sav109_34_15_21_90 (by decide +kernel)
private def e2901x77 : Device := ⟨⟨61,83,25,25,11,12,82⟩,394,0⟩
private theorem he2901x77 : proved 2901 3100 e2901x77 := paired (lo:=2901) (hi:=3100) dat61_83_25_11 sav83_25_11_0_394 sav83_25_11_12_82 (by decide +kernel)
private def e2901x78 : Device := ⟨⟨47,64,19,19,8,5,69⟩,394,0⟩
private theorem he2901x78 : proved 2901 3100 e2901x78 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_394 sav64_19_8_5_69 (by decide +kernel)
private def e2901x79 : Device := ⟨⟨38,52,15,15,6,2,71⟩,394,0⟩
private theorem he2901x79 : proved 2901 3100 e2901x79 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_0_394 sav52_15_6_2_71 (by decide +kernel)
private def e2901x80 : Device := ⟨⟨33,45,13,13,5,1,93⟩,394,0⟩
private theorem he2901x80 : proved 2901 3100 e2901x80 := paired (lo:=2901) (hi:=3100) dat33_45_13_5 sav45_13_5_0_394 sav45_13_5_1_93 (by decide +kernel)
private def e2901x81 : Device := ⟨⟨30,41,11,11,4,0,114⟩,394,0⟩
private theorem he2901x81 : proved 2901 3100 e2901x81 := paired (lo:=2901) (hi:=3100) dat30_41_11_4 sav41_11_4_0_394 sav41_11_4_0_114 (by decide +kernel)
private def e2901x82 : Device := ⟨⟨29,40,10,10,4,0,289⟩,394,0⟩
private theorem he2901x82 : proved 2901 3100 e2901x82 := paired (lo:=2901) (hi:=3100) dat29_40_10_4 sav40_10_4_0_394 sav40_10_4_0_289 (by decide +kernel)
private def e2901x83 : Device := ⟨⟨116,159,45,45,19,26,371⟩,5857,19⟩
private theorem he2901x83 : proved 2901 3100 e2901x83 := paired (lo:=2901) (hi:=3100) dat116_159_45_19 sav159_45_19_19_5857 sav159_45_19_26_371 (by decide +kernel)
private def e2901x84 : Device := ⟨⟨99,136,38,38,16,22,502⟩,250000,16⟩
private theorem he2901x84 : proved 2901 3100 e2901x84 := paired (lo:=2901) (hi:=3100) dat99_136_38_16 sav136_38_16_16_250000 sav136_38_16_22_502 (by decide +kernel)
private def e2901x85 : Device := ⟨⟨110,151,42,42,18,24,385⟩,250000,18⟩
private theorem he2901x85 : proved 2901 3100 e2901x85 := paired (lo:=2901) (hi:=3100) dat110_151_42_18 sav151_42_18_18_250000 sav151_42_18_24_385 (by decide +kernel)
private def e2901x86 : Device := ⟨⟨81,110,35,35,16,9,123⟩,107,2⟩
private theorem he2901x86 : proved 2901 3100 e2901x86 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_9_123 (by decide +kernel)
private def e2901x87 : Device := ⟨⟨72,98,31,31,14,7,113⟩,107,2⟩
private theorem he2901x87 : proved 2901 3100 e2901x87 := paired (lo:=2901) (hi:=3100) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_7_113 (by decide +kernel)
private def e2901x88 : Device := ⟨⟨64,87,27,27,12,5,105⟩,107,2⟩
private theorem he2901x88 : proved 2901 3100 e2901x88 := paired (lo:=2901) (hi:=3100) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_5_105 (by decide +kernel)
private def e2901x89 : Device := ⟨⟨58,79,24,24,11,4,109⟩,107,2⟩
private theorem he2901x89 : proved 2901 3100 e2901x89 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_2_107 sav79_24_11_4_109 (by decide +kernel)
private def e2901x90 : Device := ⟨⟨53,72,22,22,10,3,108⟩,107,2⟩
private theorem he2901x90 : proved 2901 3100 e2901x90 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_2_107 sav72_22_10_3_108 (by decide +kernel)
private def e2901x91 : Device := ⟨⟨49,67,20,20,9,2,105⟩,107,2⟩
private theorem he2901x91 : proved 2901 3100 e2901x91 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_2_107 sav67_20_9_2_105 (by decide +kernel)
private def e2901x92 : Device := ⟨⟨44,60,18,18,8,1,104⟩,107,2⟩
private theorem he2901x92 : proved 2901 3100 e2901x92 := paired (lo:=2901) (hi:=3100) dat44_60_18_8 sav60_18_8_2_107 sav60_18_8_1_104 (by decide +kernel)
private def e2901x93 : Device := ⟨⟨113,155,44,44,19,25,360⟩,86826,19⟩
private theorem he2901x93 : proved 2901 3100 e2901x93 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_86826 sav155_44_19_25_360 (by decide +kernel)
private def e2901x94 : Device := ⟨⟨80,109,34,34,15,14,104⟩,233,2⟩
private theorem he2901x94 : proved 2901 3100 e2901x94 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_2_233 sav109_34_15_14_104 (by decide +kernel)
private def e2901x95 : Device := ⟨⟨67,91,28,28,12,9,96⟩,233,2⟩
private theorem he2901x95 : proved 2901 3100 e2901x95 := paired (lo:=2901) (hi:=3100) dat67_91_28_12 sav91_28_12_2_233 sav91_28_12_9_96 (by decide +kernel)
private def e2901x96 : Device := ⟨⟨55,75,23,23,10,5,84⟩,155,1⟩
private theorem he2901x96 : proved 2901 3100 e2901x96 := paired (lo:=2901) (hi:=3100) dat55_75_23_10 sav75_23_10_1_155 sav75_23_10_5_84 (by decide +kernel)
private def e2901x97 : Device := ⟨⟨47,64,19,19,8,3,90⟩,155,1⟩
private theorem he2901x97 : proved 2901 3100 e2901x97 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_1_155 sav64_19_8_3_90 (by decide +kernel)
private def e2901x98 : Device := ⟨⟨42,57,17,17,7,2,103⟩,155,1⟩
private theorem he2901x98 : proved 2901 3100 e2901x98 := paired (lo:=2901) (hi:=3100) dat42_57_17_7 sav57_17_7_1_155 sav57_17_7_2_103 (by decide +kernel)
private def e2901x99 : Device := ⟨⟨38,52,15,15,6,1,113⟩,155,1⟩
private theorem he2901x99 : proved 2901 3100 e2901x99 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_1_155 sav52_15_6_1_113 (by decide +kernel)
private def e2901x100 : Device := ⟨⟨33,45,13,13,6,0,102⟩,77,0⟩
private theorem he2901x100 : proved 2901 3100 e2901x100 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_77 sav45_13_6_0_102 (by decide +kernel)
private def e2901x101 : Device := ⟨⟨113,155,44,44,19,25,363⟩,26842,19⟩
private theorem he2901x101 : proved 2901 3100 e2901x101 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_26842 sav155_44_19_25_363 (by decide +kernel)
private def e2901x102 : Device := ⟨⟨79,108,33,33,15,17,99⟩,291,1⟩
private theorem he2901x102 : proved 2901 3100 e2901x102 := paired (lo:=2901) (hi:=3100) dat79_108_33_15 sav108_33_15_1_291 sav108_33_15_17_99 (by decide +kernel)
private def e2901x103 : Device := ⟨⟨60,82,25,25,11,9,88⟩,291,1⟩
private theorem he2901x103 : proved 2901 3100 e2901x103 := paired (lo:=2901) (hi:=3100) dat60_82_25_11 sav82_25_11_1_291 sav82_25_11_9_88 (by decide +kernel)
private def e2901x104 : Device := ⟨⟨47,64,19,19,8,4,80⟩,145,0⟩
private theorem he2901x104 : proved 2901 3100 e2901x104 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_145 sav64_19_8_4_80 (by decide +kernel)
private def e2901x105 : Device := ⟨⟨39,53,16,16,7,2,81⟩,145,0⟩
private theorem he2901x105 : proved 2901 3100 e2901x105 := paired (lo:=2901) (hi:=3100) dat39_53_16_7 sav53_16_7_0_145 sav53_16_7_2_81 (by decide +kernel)
private def e2901x106 : Device := ⟨⟨35,48,14,14,6,1,85⟩,145,0⟩
private theorem he2901x106 : proved 2901 3100 e2901x106 := paired (lo:=2901) (hi:=3100) dat35_48_14_6 sav48_14_6_0_145 sav48_14_6_1_85 (by decide +kernel)
private def e2901x107 : Device := ⟨⟨32,44,12,12,5,0,86⟩,145,0⟩
private theorem he2901x107 : proved 2901 3100 e2901x107 := paired (lo:=2901) (hi:=3100) dat32_44_12_5 sav44_12_5_0_145 sav44_12_5_0_86 (by decide +kernel)
private def e2901x108 : Device := ⟨⟨30,41,11,11,5,0,157⟩,145,0⟩
private theorem he2901x108 : proved 2901 3100 e2901x108 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_145 sav41_11_5_0_157 (by decide +kernel)
private def e2901x109 : Device := ⟨⟨116,159,45,45,19,26,359⟩,12263,19⟩
private theorem he2901x109 : proved 2901 3100 e2901x109 := paired (lo:=2901) (hi:=3100) dat116_159_45_19 sav159_45_19_19_12263 sav159_45_19_26_359 (by decide +kernel)
private def e2901x110 : Device := ⟨⟨80,109,34,34,15,19,91⟩,535,1⟩
private theorem he2901x110 : proved 2901 3100 e2901x110 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_1_535 sav109_34_15_19_91 (by decide +kernel)
private def e2901x111 : Device := ⟨⟨61,83,25,25,11,11,84⟩,267,0⟩
private theorem he2901x111 : proved 2901 3100 e2901x111 := paired (lo:=2901) (hi:=3100) dat61_83_25_11 sav83_25_11_0_267 sav83_25_11_11_84 (by decide +kernel)
private def e2901x112 : Device := ⟨⟨47,64,19,19,8,5,75⟩,267,0⟩
private theorem he2901x112 : proved 2901 3100 e2901x112 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_267 sav64_19_8_5_75 (by decide +kernel)
private def e2901x113 : Device := ⟨⟨38,52,15,15,6,2,77⟩,267,0⟩
private theorem he2901x113 : proved 2901 3100 e2901x113 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_0_267 sav52_15_6_2_77 (by decide +kernel)
private def e2901x114 : Device := ⟨⟨33,45,13,13,5,1,105⟩,267,0⟩
private theorem he2901x114 : proved 2901 3100 e2901x114 := paired (lo:=2901) (hi:=3100) dat33_45_13_5 sav45_13_5_0_267 sav45_13_5_1_105 (by decide +kernel)
private def e2901x115 : Device := ⟨⟨30,41,11,11,4,0,133⟩,267,0⟩
private theorem he2901x115 : proved 2901 3100 e2901x115 := paired (lo:=2901) (hi:=3100) dat30_41_11_4 sav41_11_4_0_267 sav41_11_4_0_133 (by decide +kernel)
private def e2901x116 : Device := ⟨⟨28,38,11,11,4,0,250⟩,267,0⟩
private theorem he2901x116 : proved 2901 3100 e2901x116 := paired (lo:=2901) (hi:=3100) dat28_38_11_4 sav38_11_4_0_267 sav38_11_4_0_250 (by decide +kernel)
private def e2901x117 : Device := ⟨⟨118,162,46,46,20,26,356⟩,6420,20⟩
private theorem he2901x117 : proved 2901 3100 e2901x117 := paired (lo:=2901) (hi:=3100) dat118_162_46_20 sav162_46_20_20_6420 sav162_46_20_26_356 (by decide +kernel)
private def e2901x118 : Device := ⟨⟨80,109,34,34,15,21,90⟩,394,0⟩
private theorem he2901x118 : proved 2901 3100 e2901x118 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_0_394 sav109_34_15_21_90 (by decide +kernel)
private def e2901x119 : Device := ⟨⟨61,83,25,25,11,12,82⟩,394,0⟩
private theorem he2901x119 : proved 2901 3100 e2901x119 := paired (lo:=2901) (hi:=3100) dat61_83_25_11 sav83_25_11_0_394 sav83_25_11_12_82 (by decide +kernel)
private def e2901x120 : Device := ⟨⟨47,64,19,19,8,5,69⟩,394,0⟩
private theorem he2901x120 : proved 2901 3100 e2901x120 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_394 sav64_19_8_5_69 (by decide +kernel)
private def e2901x121 : Device := ⟨⟨38,52,15,15,6,2,71⟩,394,0⟩
private theorem he2901x121 : proved 2901 3100 e2901x121 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_0_394 sav52_15_6_2_71 (by decide +kernel)
private def e2901x122 : Device := ⟨⟨33,45,13,13,5,1,93⟩,394,0⟩
private theorem he2901x122 : proved 2901 3100 e2901x122 := paired (lo:=2901) (hi:=3100) dat33_45_13_5 sav45_13_5_0_394 sav45_13_5_1_93 (by decide +kernel)
private def e2901x123 : Device := ⟨⟨30,41,11,11,4,0,114⟩,394,0⟩
private theorem he2901x123 : proved 2901 3100 e2901x123 := paired (lo:=2901) (hi:=3100) dat30_41_11_4 sav41_11_4_0_394 sav41_11_4_0_114 (by decide +kernel)
private def e2901x124 : Device := ⟨⟨29,40,10,10,4,0,289⟩,394,0⟩
private theorem he2901x124 : proved 2901 3100 e2901x124 := paired (lo:=2901) (hi:=3100) dat29_40_10_4 sav40_10_4_0_394 sav40_10_4_0_289 (by decide +kernel)
private def e2901x125 : Device := ⟨⟨118,162,46,46,20,26,359⟩,5798,20⟩
private theorem he2901x125 : proved 2901 3100 e2901x125 := paired (lo:=2901) (hi:=3100) dat118_162_46_20 sav162_46_20_20_5798 sav162_46_20_26_359 (by decide +kernel)
private def e2901x126 : Device := ⟨⟨102,140,39,39,17,22,455⟩,250000,17⟩
private theorem he2901x126 : proved 2901 3100 e2901x126 := paired (lo:=2901) (hi:=3100) dat102_140_39_17 sav140_39_17_17_250000 sav140_39_17_22_455 (by decide +kernel)
private def e2901x127 : Device := ⟨⟨111,152,43,43,19,24,372⟩,250000,19⟩
private theorem he2901x127 : proved 2901 3100 e2901x127 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_250000 sav152_43_19_24_372 (by decide +kernel)
private def e2901x128 : Device := ⟨⟨81,110,35,35,16,9,123⟩,107,2⟩
private theorem he2901x128 : proved 2901 3100 e2901x128 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_9_123 (by decide +kernel)
private def e2901x129 : Device := ⟨⟨72,98,31,31,14,7,113⟩,107,2⟩
private theorem he2901x129 : proved 2901 3100 e2901x129 := paired (lo:=2901) (hi:=3100) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_7_113 (by decide +kernel)
private def e2901x130 : Device := ⟨⟨64,87,27,27,12,5,105⟩,107,2⟩
private theorem he2901x130 : proved 2901 3100 e2901x130 := paired (lo:=2901) (hi:=3100) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_5_105 (by decide +kernel)
private def e2901x131 : Device := ⟨⟨57,78,24,24,11,4,110⟩,107,2⟩
private theorem he2901x131 : proved 2901 3100 e2901x131 := paired (lo:=2901) (hi:=3100) dat57_78_24_11 sav78_24_11_2_107 sav78_24_11_4_110 (by decide +kernel)
private def e2901x132 : Device := ⟨⟨53,72,22,22,10,3,108⟩,107,2⟩
private theorem he2901x132 : proved 2901 3100 e2901x132 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_2_107 sav72_22_10_3_108 (by decide +kernel)
private def e2901x133 : Device := ⟨⟨49,67,20,20,9,2,105⟩,107,2⟩
private theorem he2901x133 : proved 2901 3100 e2901x133 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_2_107 sav67_20_9_2_105 (by decide +kernel)
private def e2901x134 : Device := ⟨⟨44,60,18,18,8,1,104⟩,107,2⟩
private theorem he2901x134 : proved 2901 3100 e2901x134 := paired (lo:=2901) (hi:=3100) dat44_60_18_8 sav60_18_8_2_107 sav60_18_8_1_104 (by decide +kernel)
private def e2901x135 : Device := ⟨⟨115,158,45,45,20,25,349⟩,85714,20⟩
private theorem he2901x135 : proved 2901 3100 e2901x135 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_85714 sav158_45_20_25_349 (by decide +kernel)
private def e2901x136 : Device := ⟨⟨81,110,35,35,16,14,101⟩,233,2⟩
private theorem he2901x136 : proved 2901 3100 e2901x136 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_233 sav110_35_16_14_101 (by decide +kernel)
private def e2901x137 : Device := ⟨⟨67,91,28,28,13,10,105⟩,233,2⟩
private theorem he2901x137 : proved 2901 3100 e2901x137 := paired (lo:=2901) (hi:=3100) dat67_91_28_13 sav91_28_13_2_233 sav91_28_13_10_105 (by decide +kernel)
private def e2901x138 : Device := ⟨⟨55,75,23,23,11,5,83⟩,155,1⟩
private theorem he2901x138 : proved 2901 3100 e2901x138 := paired (lo:=2901) (hi:=3100) dat55_75_23_11 sav75_23_11_1_155 sav75_23_11_5_83 (by decide +kernel)
private def e2901x139 : Device := ⟨⟨47,64,19,19,9,3,88⟩,155,1⟩
private theorem he2901x139 : proved 2901 3100 e2901x139 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_1_155 sav64_19_9_3_88 (by decide +kernel)
private def e2901x140 : Device := ⟨⟨42,57,17,17,8,2,98⟩,155,1⟩
private theorem he2901x140 : proved 2901 3100 e2901x140 := paired (lo:=2901) (hi:=3100) dat42_57_17_8 sav57_17_8_1_155 sav57_17_8_2_98 (by decide +kernel)
private def e2901x141 : Device := ⟨⟨38,52,15,15,7,1,104⟩,155,1⟩
private theorem he2901x141 : proved 2901 3100 e2901x141 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_1_155 sav52_15_7_1_104 (by decide +kernel)
private def e2901x142 : Device := ⟨⟨33,45,13,13,6,0,102⟩,77,0⟩
private theorem he2901x142 : proved 2901 3100 e2901x142 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_77 sav45_13_6_0_102 (by decide +kernel)
private def e2901x143 : Device := ⟨⟨115,158,45,45,20,25,352⟩,26645,20⟩
private theorem he2901x143 : proved 2901 3100 e2901x143 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_26645 sav158_45_20_25_352 (by decide +kernel)
private def e2901x144 : Device := ⟨⟨80,109,34,34,16,18,101⟩,291,1⟩
private theorem he2901x144 : proved 2901 3100 e2901x144 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_291 sav109_34_16_18_101 (by decide +kernel)
private def e2901x145 : Device := ⟨⟨63,86,26,26,12,9,81⟩,291,1⟩
private theorem he2901x145 : proved 2901 3100 e2901x145 := paired (lo:=2901) (hi:=3100) dat63_86_26_12 sav86_26_12_1_291 sav86_26_12_9_81 (by decide +kernel)
private def e2901x146 : Device := ⟨⟨49,67,20,20,9,5,84⟩,145,0⟩
private theorem he2901x146 : proved 2901 3100 e2901x146 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_0_145 sav67_20_9_5_84 (by decide +kernel)
private def e2901x147 : Device := ⟨⟨40,55,16,16,7,2,77⟩,145,0⟩
private theorem he2901x147 : proved 2901 3100 e2901x147 := paired (lo:=2901) (hi:=3100) dat40_55_16_7 sav55_16_7_0_145 sav55_16_7_2_77 (by decide +kernel)
private def e2901x148 : Device := ⟨⟨35,48,14,14,6,1,85⟩,145,0⟩
private theorem he2901x148 : proved 2901 3100 e2901x148 := paired (lo:=2901) (hi:=3100) dat35_48_14_6 sav48_14_6_0_145 sav48_14_6_1_85 (by decide +kernel)
private def e2901x149 : Device := ⟨⟨32,44,12,12,5,0,86⟩,145,0⟩
private theorem he2901x149 : proved 2901 3100 e2901x149 := paired (lo:=2901) (hi:=3100) dat32_44_12_5 sav44_12_5_0_145 sav44_12_5_0_86 (by decide +kernel)
private def e2901x150 : Device := ⟨⟨30,41,11,11,5,0,157⟩,145,0⟩
private theorem he2901x150 : proved 2901 3100 e2901x150 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_145 sav41_11_5_0_157 (by decide +kernel)
private def e2901x151 : Device := ⟨⟨116,159,45,45,20,25,357⟩,12199,20⟩
private theorem he2901x151 : proved 2901 3100 e2901x151 := paired (lo:=2901) (hi:=3100) dat116_159_45_20 sav159_45_20_20_12199 sav159_45_20_25_357 (by decide +kernel)
private def e2901x152 : Device := ⟨⟨80,109,34,34,16,20,95⟩,535,1⟩
private theorem he2901x152 : proved 2901 3100 e2901x152 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_535 sav109_34_16_20_95 (by decide +kernel)
private def e2901x153 : Device := ⟨⟨60,82,25,25,12,11,84⟩,267,0⟩
private theorem he2901x153 : proved 2901 3100 e2901x153 := paired (lo:=2901) (hi:=3100) dat60_82_25_12 sav82_25_12_0_267 sav82_25_12_11_84 (by decide +kernel)
private def e2901x154 : Device := ⟨⟨47,64,19,19,9,5,74⟩,267,0⟩
private theorem he2901x154 : proved 2901 3100 e2901x154 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_0_267 sav64_19_9_5_74 (by decide +kernel)
private def e2901x155 : Device := ⟨⟨38,52,15,15,7,2,74⟩,267,0⟩
private theorem he2901x155 : proved 2901 3100 e2901x155 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_267 sav52_15_7_2_74 (by decide +kernel)
private def e2901x156 : Device := ⟨⟨33,45,13,13,6,1,92⟩,267,0⟩
private theorem he2901x156 : proved 2901 3100 e2901x156 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_267 sav45_13_6_1_92 (by decide +kernel)
private def e2901x157 : Device := ⟨⟨30,41,11,11,5,0,105⟩,267,0⟩
private theorem he2901x157 : proved 2901 3100 e2901x157 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_267 sav41_11_5_0_105 (by decide +kernel)
private def e2901x158 : Device := ⟨⟨28,38,11,11,5,0,154⟩,267,0⟩
private theorem he2901x158 : proved 2901 3100 e2901x158 := paired (lo:=2901) (hi:=3100) dat28_38_11_5 sav38_11_5_0_267 sav38_11_5_0_154 (by decide +kernel)
private def e2901x159 : Device := ⟨⟨118,162,46,46,20,26,356⟩,6394,20⟩
private theorem he2901x159 : proved 2901 3100 e2901x159 := paired (lo:=2901) (hi:=3100) dat118_162_46_20 sav162_46_20_20_6394 sav162_46_20_26_356 (by decide +kernel)
private def e2901x160 : Device := ⟨⟨75,102,32,32,15,19,88⟩,394,0⟩
private theorem he2901x160 : proved 2901 3100 e2901x160 := paired (lo:=2901) (hi:=3100) dat75_102_32_15 sav102_32_15_0_394 sav102_32_15_19_88 (by decide +kernel)
private def e2901x161 : Device := ⟨⟨53,72,22,22,10,8,74⟩,394,0⟩
private theorem he2901x161 : proved 2901 3100 e2901x161 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_0_394 sav72_22_10_8_74 (by decide +kernel)
private def e2901x162 : Device := ⟨⟨41,56,16,16,7,3,72⟩,394,0⟩
private theorem he2901x162 : proved 2901 3100 e2901x162 := paired (lo:=2901) (hi:=3100) dat41_56_16_7 sav56_16_7_0_394 sav56_16_7_3_72 (by decide +kernel)
private def e2901x163 : Device := ⟨⟨33,45,13,13,6,1,83⟩,394,0⟩
private theorem he2901x163 : proved 2901 3100 e2901x163 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_394 sav45_13_6_1_83 (by decide +kernel)
private def e2901x164 : Device := ⟨⟨30,41,11,11,5,0,93⟩,394,0⟩
private theorem he2901x164 : proved 2901 3100 e2901x164 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_394 sav41_11_5_0_93 (by decide +kernel)
private def e2901x165 : Device := ⟨⟨29,40,10,10,5,0,263⟩,394,0⟩
private theorem he2901x165 : proved 2901 3100 e2901x165 := paired (lo:=2901) (hi:=3100) dat29_40_10_5 sav40_10_5_0_394 sav40_10_5_0_263 (by decide +kernel)
private def e2901x166 : Device := ⟨⟨118,162,46,46,20,26,359⟩,5776,20⟩
private theorem he2901x166 : proved 2901 3100 e2901x166 := paired (lo:=2901) (hi:=3100) dat118_162_46_20 sav162_46_20_20_5776 sav162_46_20_26_359 (by decide +kernel)
private def e2901x167 : Device := ⟨⟨97,133,37,37,16,21,545⟩,250000,16⟩
private theorem he2901x167 : proved 2901 3100 e2901x167 := paired (lo:=2901) (hi:=3100) dat97_133_37_16 sav133_37_16_16_250000 sav133_37_16_21_545 (by decide +kernel)
private def e2901x168 : Device := ⟨⟨107,147,41,41,18,23,402⟩,250000,18⟩
private theorem he2901x168 : proved 2901 3100 e2901x168 := paired (lo:=2901) (hi:=3100) dat107_147_41_18 sav147_41_18_18_250000 sav147_41_18_23_402 (by decide +kernel)
private def e2901x169 : Device := ⟨⟨81,110,35,35,16,9,123⟩,107,2⟩
private theorem he2901x169 : proved 2901 3100 e2901x169 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_9_123 (by decide +kernel)
private def e2901x170 : Device := ⟨⟨72,98,31,31,14,7,113⟩,107,2⟩
private theorem he2901x170 : proved 2901 3100 e2901x170 := paired (lo:=2901) (hi:=3100) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_7_113 (by decide +kernel)
private def e2901x171 : Device := ⟨⟨64,87,27,27,12,5,105⟩,107,2⟩
private theorem he2901x171 : proved 2901 3100 e2901x171 := paired (lo:=2901) (hi:=3100) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_5_105 (by decide +kernel)
private def e2901x172 : Device := ⟨⟨58,79,24,24,11,4,109⟩,107,2⟩
private theorem he2901x172 : proved 2901 3100 e2901x172 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_2_107 sav79_24_11_4_109 (by decide +kernel)
private def e2901x173 : Device := ⟨⟨53,72,22,22,10,3,108⟩,107,2⟩
private theorem he2901x173 : proved 2901 3100 e2901x173 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_2_107 sav72_22_10_3_108 (by decide +kernel)
private def e2901x174 : Device := ⟨⟨49,67,20,20,9,2,105⟩,107,2⟩
private theorem he2901x174 : proved 2901 3100 e2901x174 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_2_107 sav67_20_9_2_105 (by decide +kernel)
private def e2901x175 : Device := ⟨⟨44,60,18,18,8,1,104⟩,107,2⟩
private theorem he2901x175 : proved 2901 3100 e2901x175 := paired (lo:=2901) (hi:=3100) dat44_60_18_8 sav60_18_8_2_107 sav60_18_8_1_104 (by decide +kernel)
private def e2901x176 : Device := ⟨⟨111,152,43,43,19,24,373⟩,90293,19⟩
private theorem he2901x176 : proved 2901 3100 e2901x176 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_90293 sav152_43_19_24_373 (by decide +kernel)
private def e2901x177 : Device := ⟨⟨80,109,34,34,16,15,111⟩,233,2⟩
private theorem he2901x177 : proved 2901 3100 e2901x177 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_2_233 sav109_34_16_15_111 (by decide +kernel)
private def e2901x178 : Device := ⟨⟨67,91,28,28,13,10,105⟩,233,2⟩
private theorem he2901x178 : proved 2901 3100 e2901x178 := paired (lo:=2901) (hi:=3100) dat67_91_28_13 sav91_28_13_2_233 sav91_28_13_10_105 (by decide +kernel)
private def e2901x179 : Device := ⟨⟨55,75,23,23,11,5,83⟩,155,1⟩
private theorem he2901x179 : proved 2901 3100 e2901x179 := paired (lo:=2901) (hi:=3100) dat55_75_23_11 sav75_23_11_1_155 sav75_23_11_5_83 (by decide +kernel)
private def e2901x180 : Device := ⟨⟨47,64,19,19,9,3,88⟩,155,1⟩
private theorem he2901x180 : proved 2901 3100 e2901x180 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_1_155 sav64_19_9_3_88 (by decide +kernel)
private def e2901x181 : Device := ⟨⟨42,57,17,17,8,2,98⟩,155,1⟩
private theorem he2901x181 : proved 2901 3100 e2901x181 := paired (lo:=2901) (hi:=3100) dat42_57_17_8 sav57_17_8_1_155 sav57_17_8_2_98 (by decide +kernel)
private def e2901x182 : Device := ⟨⟨38,52,15,15,7,1,104⟩,155,1⟩
private theorem he2901x182 : proved 2901 3100 e2901x182 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_1_155 sav52_15_7_1_104 (by decide +kernel)
private def e2901x183 : Device := ⟨⟨33,45,13,13,6,0,102⟩,77,0⟩
private theorem he2901x183 : proved 2901 3100 e2901x183 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_77 sav45_13_6_0_102 (by decide +kernel)
private def e2901x184 : Device := ⟨⟨111,152,43,43,19,24,376⟩,27447,19⟩
private theorem he2901x184 : proved 2901 3100 e2901x184 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_27447 sav152_43_19_24_376 (by decide +kernel)
private def e2901x185 : Device := ⟨⟨80,109,34,34,16,18,101⟩,291,1⟩
private theorem he2901x185 : proved 2901 3100 e2901x185 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_291 sav109_34_16_18_101 (by decide +kernel)
private def e2901x186 : Device := ⟨⟨63,86,26,26,12,9,81⟩,291,1⟩
private theorem he2901x186 : proved 2901 3100 e2901x186 := paired (lo:=2901) (hi:=3100) dat63_86_26_12 sav86_26_12_1_291 sav86_26_12_9_81 (by decide +kernel)
private def e2901x187 : Device := ⟨⟨49,67,20,20,9,5,84⟩,145,0⟩
private theorem he2901x187 : proved 2901 3100 e2901x187 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_0_145 sav67_20_9_5_84 (by decide +kernel)
private def e2901x188 : Device := ⟨⟨40,55,16,16,7,2,77⟩,145,0⟩
private theorem he2901x188 : proved 2901 3100 e2901x188 := paired (lo:=2901) (hi:=3100) dat40_55_16_7 sav55_16_7_0_145 sav55_16_7_2_77 (by decide +kernel)
private def e2901x189 : Device := ⟨⟨35,48,14,14,6,1,85⟩,145,0⟩
private theorem he2901x189 : proved 2901 3100 e2901x189 := paired (lo:=2901) (hi:=3100) dat35_48_14_6 sav48_14_6_0_145 sav48_14_6_1_85 (by decide +kernel)
private def e2901x190 : Device := ⟨⟨32,44,12,12,5,0,86⟩,145,0⟩
private theorem he2901x190 : proved 2901 3100 e2901x190 := paired (lo:=2901) (hi:=3100) dat32_44_12_5 sav44_12_5_0_145 sav44_12_5_0_86 (by decide +kernel)
private def e2901x191 : Device := ⟨⟨30,41,11,11,5,0,157⟩,145,0⟩
private theorem he2901x191 : proved 2901 3100 e2901x191 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_145 sav41_11_5_0_157 (by decide +kernel)
private def e2901x192 : Device := ⟨⟨113,155,44,44,19,25,369⟩,12457,19⟩
private theorem he2901x192 : proved 2901 3100 e2901x192 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_12457 sav155_44_19_25_369 (by decide +kernel)
private def e2901x193 : Device := ⟨⟨80,109,34,34,16,20,95⟩,535,1⟩
private theorem he2901x193 : proved 2901 3100 e2901x193 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_535 sav109_34_16_20_95 (by decide +kernel)
private def e2901x194 : Device := ⟨⟨60,82,25,25,12,11,84⟩,267,0⟩
private theorem he2901x194 : proved 2901 3100 e2901x194 := paired (lo:=2901) (hi:=3100) dat60_82_25_12 sav82_25_12_0_267 sav82_25_12_11_84 (by decide +kernel)
private def e2901x195 : Device := ⟨⟨47,64,19,19,9,5,74⟩,267,0⟩
private theorem he2901x195 : proved 2901 3100 e2901x195 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_0_267 sav64_19_9_5_74 (by decide +kernel)
private def e2901x196 : Device := ⟨⟨38,52,15,15,7,2,74⟩,267,0⟩
private theorem he2901x196 : proved 2901 3100 e2901x196 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_267 sav52_15_7_2_74 (by decide +kernel)
private def e2901x197 : Device := ⟨⟨33,45,13,13,6,1,92⟩,267,0⟩
private theorem he2901x197 : proved 2901 3100 e2901x197 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_267 sav45_13_6_1_92 (by decide +kernel)
private def e2901x198 : Device := ⟨⟨30,41,11,11,5,0,105⟩,267,0⟩
private theorem he2901x198 : proved 2901 3100 e2901x198 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_267 sav41_11_5_0_105 (by decide +kernel)
private def e2901x199 : Device := ⟨⟨28,38,11,11,5,0,154⟩,267,0⟩
private theorem he2901x199 : proved 2901 3100 e2901x199 := paired (lo:=2901) (hi:=3100) dat28_38_11_5 sav38_11_5_0_267 sav38_11_5_0_154 (by decide +kernel)
private def e2901x200 : Device := ⟨⟨115,158,45,45,20,25,368⟩,6499,20⟩
private theorem he2901x200 : proved 2901 3100 e2901x200 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_6499 sav158_45_20_25_368 (by decide +kernel)
private def e2901x201 : Device := ⟨⟨78,106,33,33,15,21,93⟩,394,0⟩
private theorem he2901x201 : proved 2901 3100 e2901x201 := paired (lo:=2901) (hi:=3100) dat78_106_33_15 sav106_33_15_0_394 sav106_33_15_21_93 (by decide +kernel)
private def e2901x202 : Device := ⟨⟨58,79,24,24,11,10,75⟩,394,0⟩
private theorem he2901x202 : proved 2901 3100 e2901x202 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_0_394 sav79_24_11_10_75 (by decide +kernel)
private def e2901x203 : Device := ⟨⟨46,63,18,18,8,5,76⟩,394,0⟩
private theorem he2901x203 : proved 2901 3100 e2901x203 := paired (lo:=2901) (hi:=3100) dat46_63_18_8 sav63_18_8_0_394 sav63_18_8_5_76 (by decide +kernel)
private def e2901x204 : Device := ⟨⟨38,52,15,15,7,2,68⟩,394,0⟩
private theorem he2901x204 : proved 2901 3100 e2901x204 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_394 sav52_15_7_2_68 (by decide +kernel)
private def e2901x205 : Device := ⟨⟨33,45,13,13,6,1,83⟩,394,0⟩
private theorem he2901x205 : proved 2901 3100 e2901x205 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_394 sav45_13_6_1_83 (by decide +kernel)
private def e2901x206 : Device := ⟨⟨30,41,11,11,5,0,93⟩,394,0⟩
private theorem he2901x206 : proved 2901 3100 e2901x206 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_394 sav41_11_5_0_93 (by decide +kernel)
private def e2901x207 : Device := ⟨⟨29,40,10,10,5,0,263⟩,394,0⟩
private theorem he2901x207 : proved 2901 3100 e2901x207 := paired (lo:=2901) (hi:=3100) dat29_40_10_5 sav40_10_5_0_394 sav40_10_5_0_263 (by decide +kernel)
private def e2901x208 : Device := ⟨⟨115,158,45,45,20,25,370⟩,5905,20⟩
private theorem he2901x208 : proved 2901 3100 e2901x208 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_5905 sav158_45_20_25_370 (by decide +kernel)

private theorem band2901_8_2_35 : Slab 2901 3100 8 2 1 1 35 25340000000000000 :=
  slab_of (h:=((7087180,1897145,830035,1902595),5450)) (D:=28) (s:=e2901x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x0, (by simp)⟩) (by decide +kernel)

private theorem band2901_8_2_77 : Slab 2901 3100 8 2 1 36 77 25340000000000000 :=
  slab_of (h:=((5728500,1542474,683802,1546494),4020)) (D:=28) (s:=e2901x8) (ss:=[e2901x7, e2901x6, e2901x5, e2901x4, e2901x3, e2901x2, e2901x1])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x8, (List.forall_mem_cons.mpr ⟨he2901x7, (List.forall_mem_cons.mpr ⟨he2901x6, (List.forall_mem_cons.mpr ⟨he2901x5, (List.forall_mem_cons.mpr ⟨he2901x4, (List.forall_mem_cons.mpr ⟨he2901x3, (List.forall_mem_cons.mpr ⟨he2901x2, (List.forall_mem_cons.mpr ⟨he2901x1, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_145 : Slab 2901 3100 8 2 1 78 145 25340000000000000 :=
  slab_of (h:=((5481235,1497595,667670,1501325),3730)) (D:=28) (s:=e2901x16) (ss:=[e2901x15, e2901x14, e2901x13, e2901x12, e2901x11, e2901x10, e2901x9])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x16, (List.forall_mem_cons.mpr ⟨he2901x15, (List.forall_mem_cons.mpr ⟨he2901x14, (List.forall_mem_cons.mpr ⟨he2901x13, (List.forall_mem_cons.mpr ⟨he2901x12, (List.forall_mem_cons.mpr ⟨he2901x11, (List.forall_mem_cons.mpr ⟨he2901x10, (List.forall_mem_cons.mpr ⟨he2901x9, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_267 : Slab 2901 3100 8 2 1 146 267 25340000000000000 :=
  slab_of (h:=((5525320,1509640,673040,1513400),3760)) (D:=28) (s:=e2901x24) (ss:=[e2901x23, e2901x22, e2901x21, e2901x20, e2901x19, e2901x18, e2901x17])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x24, (List.forall_mem_cons.mpr ⟨he2901x23, (List.forall_mem_cons.mpr ⟨he2901x22, (List.forall_mem_cons.mpr ⟨he2901x21, (List.forall_mem_cons.mpr ⟨he2901x20, (List.forall_mem_cons.mpr ⟨he2901x19, (List.forall_mem_cons.mpr ⟨he2901x18, (List.forall_mem_cons.mpr ⟨he2901x17, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_394 : Slab 2901 3100 8 2 1 268 394 25340000000000000 :=
  slab_of (h:=((5520978,1514376,660510,1518066),3690)) (D:=28) (s:=e2901x32) (ss:=[e2901x31, e2901x30, e2901x29, e2901x28, e2901x27, e2901x26, e2901x25])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x32, (List.forall_mem_cons.mpr ⟨he2901x31, (List.forall_mem_cons.mpr ⟨he2901x30, (List.forall_mem_cons.mpr ⟨he2901x29, (List.forall_mem_cons.mpr ⟨he2901x28, (List.forall_mem_cons.mpr ⟨he2901x27, (List.forall_mem_cons.mpr ⟨he2901x26, (List.forall_mem_cons.mpr ⟨he2901x25, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_563 : Slab 2901 3100 8 2 1 395 563 25340000000000000 :=
  slab_of (h:=((5634730,1551410,695230,1555110),3700)) (D:=28) (s:=e2901x40) (ss:=[e2901x39, e2901x38, e2901x37, e2901x36, e2901x35, e2901x34, e2901x41])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x40, (List.forall_mem_cons.mpr ⟨he2901x39, (List.forall_mem_cons.mpr ⟨he2901x38, (List.forall_mem_cons.mpr ⟨he2901x37, (List.forall_mem_cons.mpr ⟨he2901x36, (List.forall_mem_cons.mpr ⟨he2901x35, (List.forall_mem_cons.mpr ⟨he2901x34, (List.forall_mem_cons.mpr ⟨he2901x41, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_8_2 : Slab 2901 3100 8 2 1 1 563 25340000000000000 :=
  (Slab.join band2901_8_2_35 (Slab.join band2901_8_2_77 (Slab.join band2901_8_2_145 (Slab.join band2901_8_2_267 (Slab.join band2901_8_2_394 band2901_8_2_563)))))

private theorem band2901_8_3_35 : Slab 2901 3100 8 3 1 1 35 35080000000000000 :=
  slab_of (h:=((6662042,1881496,764546,1886516),5020)) (D:=39) (s:=e2901x42) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x42, (by simp)⟩) (by decide +kernel)

private theorem band2901_8_3_77 : Slab 2901 3100 8 3 1 36 77 35080000000000000 :=
  slab_of (h:=((5606549,1604664,665091,1608574),3910)) (D:=39) (s:=e2901x50) (ss:=[e2901x49, e2901x48, e2901x47, e2901x46, e2901x45, e2901x44, e2901x43])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x50, (List.forall_mem_cons.mpr ⟨he2901x49, (List.forall_mem_cons.mpr ⟨he2901x48, (List.forall_mem_cons.mpr ⟨he2901x47, (List.forall_mem_cons.mpr ⟨he2901x46, (List.forall_mem_cons.mpr ⟨he2901x45, (List.forall_mem_cons.mpr ⟨he2901x44, (List.forall_mem_cons.mpr ⟨he2901x43, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_145 : Slab 2901 3100 8 3 1 78 145 35080000000000000 :=
  slab_of (h:=((5386320,1541520,644400,1545120),3600)) (D:=39) (s:=e2901x58) (ss:=[e2901x57, e2901x56, e2901x55, e2901x54, e2901x53, e2901x52, e2901x51])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x58, (List.forall_mem_cons.mpr ⟨he2901x57, (List.forall_mem_cons.mpr ⟨he2901x56, (List.forall_mem_cons.mpr ⟨he2901x55, (List.forall_mem_cons.mpr ⟨he2901x54, (List.forall_mem_cons.mpr ⟨he2901x53, (List.forall_mem_cons.mpr ⟨he2901x52, (List.forall_mem_cons.mpr ⟨he2901x51, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_267 : Slab 2901 3100 8 3 1 146 267 35080000000000000 :=
  slab_of (h:=((5431206,1554366,649770,1557996),3630)) (D:=39) (s:=e2901x66) (ss:=[e2901x65, e2901x64, e2901x63, e2901x62, e2901x61, e2901x60, e2901x59])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x66, (List.forall_mem_cons.mpr ⟨he2901x65, (List.forall_mem_cons.mpr ⟨he2901x64, (List.forall_mem_cons.mpr ⟨he2901x63, (List.forall_mem_cons.mpr ⟨he2901x62, (List.forall_mem_cons.mpr ⟨he2901x61, (List.forall_mem_cons.mpr ⟨he2901x60, (List.forall_mem_cons.mpr ⟨he2901x59, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_394 : Slab 2901 3100 8 3 1 268 394 35080000000000000 :=
  slab_of (h:=((5520978,1580058,660510,1583748),3690)) (D:=39) (s:=e2901x74) (ss:=[e2901x73, e2901x72, e2901x71, e2901x70, e2901x69, e2901x68, e2901x67])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x74, (List.forall_mem_cons.mpr ⟨he2901x73, (List.forall_mem_cons.mpr ⟨he2901x72, (List.forall_mem_cons.mpr ⟨he2901x71, (List.forall_mem_cons.mpr ⟨he2901x70, (List.forall_mem_cons.mpr ⟨he2901x69, (List.forall_mem_cons.mpr ⟨he2901x68, (List.forall_mem_cons.mpr ⟨he2901x67, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_563 : Slab 2901 3100 8 3 1 395 563 35080000000000000 :=
  slab_of (h:=((5682978,1621641,664090,1625351),3710)) (D:=39) (s:=e2901x82) (ss:=[e2901x81, e2901x80, e2901x79, e2901x78, e2901x77, e2901x76, e2901x83])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x82, (List.forall_mem_cons.mpr ⟨he2901x81, (List.forall_mem_cons.mpr ⟨he2901x80, (List.forall_mem_cons.mpr ⟨he2901x79, (List.forall_mem_cons.mpr ⟨he2901x78, (List.forall_mem_cons.mpr ⟨he2901x77, (List.forall_mem_cons.mpr ⟨he2901x76, (List.forall_mem_cons.mpr ⟨he2901x83, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_8_3 : Slab 2901 3100 8 3 1 1 563 35080000000000000 :=
  (Slab.join band2901_8_3_35 (Slab.join band2901_8_3_77 (Slab.join band2901_8_3_145 (Slab.join band2901_8_3_267 (Slab.join band2901_8_3_394 band2901_8_3_563)))))

private theorem band2901_11_3_35 : Slab 2901 3100 11 3 1 1 35 42180000000000000 :=
  slab_of (h:=((6930110,1881496,764546,1886516),5020)) (D:=57) (s:=e2901x84) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x84, (by simp)⟩) (by decide +kernel)

private theorem band2901_11_3_77 : Slab 2901 3100 11 3 1 36 77 42180000000000000 :=
  slab_of (h:=((5828900,1580040,654885,1583890),3850)) (D:=57) (s:=e2901x92) (ss:=[e2901x91, e2901x90, e2901x89, e2901x88, e2901x87, e2901x86, e2901x85])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x92, (List.forall_mem_cons.mpr ⟨he2901x91, (List.forall_mem_cons.mpr ⟨he2901x90, (List.forall_mem_cons.mpr ⟨he2901x89, (List.forall_mem_cons.mpr ⟨he2901x88, (List.forall_mem_cons.mpr ⟨he2901x87, (List.forall_mem_cons.mpr ⟨he2901x86, (List.forall_mem_cons.mpr ⟨he2901x85, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_145 : Slab 2901 3100 11 3 1 78 145 42180000000000000 :=
  slab_of (h:=((5578560,1541520,644400,1545120),3600)) (D:=57) (s:=e2901x100) (ss:=[e2901x99, e2901x98, e2901x97, e2901x96, e2901x95, e2901x94, e2901x93])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x100, (List.forall_mem_cons.mpr ⟨he2901x99, (List.forall_mem_cons.mpr ⟨he2901x98, (List.forall_mem_cons.mpr ⟨he2901x97, (List.forall_mem_cons.mpr ⟨he2901x96, (List.forall_mem_cons.mpr ⟨he2901x95, (List.forall_mem_cons.mpr ⟨he2901x94, (List.forall_mem_cons.mpr ⟨he2901x93, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_267 : Slab 2901 3100 11 3 1 146 267 42180000000000000 :=
  slab_of (h:=((5625048,1554366,649770,1557996),3630)) (D:=57) (s:=e2901x108) (ss:=[e2901x107, e2901x106, e2901x105, e2901x104, e2901x103, e2901x102, e2901x101])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x108, (List.forall_mem_cons.mpr ⟨he2901x107, (List.forall_mem_cons.mpr ⟨he2901x106, (List.forall_mem_cons.mpr ⟨he2901x105, (List.forall_mem_cons.mpr ⟨he2901x104, (List.forall_mem_cons.mpr ⟨he2901x103, (List.forall_mem_cons.mpr ⟨he2901x102, (List.forall_mem_cons.mpr ⟨he2901x101, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_394 : Slab 2901 3100 11 3 1 268 394 42180000000000000 :=
  slab_of (h:=((5690868,1569189,642610,1572779),3590)) (D:=57) (s:=e2901x116) (ss:=[e2901x115, e2901x114, e2901x113, e2901x112, e2901x111, e2901x110, e2901x109])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x116, (List.forall_mem_cons.mpr ⟨he2901x115, (List.forall_mem_cons.mpr ⟨he2901x114, (List.forall_mem_cons.mpr ⟨he2901x113, (List.forall_mem_cons.mpr ⟨he2901x112, (List.forall_mem_cons.mpr ⟨he2901x111, (List.forall_mem_cons.mpr ⟨he2901x110, (List.forall_mem_cons.mpr ⟨he2901x109, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_563 : Slab 2901 3100 11 3 1 395 563 42180000000000000 :=
  slab_of (h:=((5786721,1601140,674561,1604730),3590)) (D:=57) (s:=e2901x124) (ss:=[e2901x123, e2901x122, e2901x121, e2901x120, e2901x119, e2901x118, e2901x125])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x124, (List.forall_mem_cons.mpr ⟨he2901x123, (List.forall_mem_cons.mpr ⟨he2901x122, (List.forall_mem_cons.mpr ⟨he2901x121, (List.forall_mem_cons.mpr ⟨he2901x120, (List.forall_mem_cons.mpr ⟨he2901x119, (List.forall_mem_cons.mpr ⟨he2901x118, (List.forall_mem_cons.mpr ⟨he2901x125, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_11_3 : Slab 2901 3100 11 3 1 1 563 42180000000000000 :=
  (Slab.join band2901_11_3_35 (Slab.join band2901_11_3_77 (Slab.join band2901_11_3_145 (Slab.join band2901_11_3_267 (Slab.join band2901_11_3_394 band2901_11_3_563)))))

private theorem band2901_12_4_35 : Slab 2901 3100 12 4 2 1 35 64090000000000000 :=
  slab_of (h:=((6524245,1826825,814450,1831375),4550)) (D:=80) (s:=e2901x126) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x126, (by simp)⟩) (by decide +kernel)

private theorem band2901_12_4_77 : Slab 2901 3100 12 4 2 36 77 64090000000000000 :=
  slab_of (h:=((5731404,1626012,732096,1629732),3720)) (D:=80) (s:=e2901x134) (ss:=[e2901x133, e2901x132, e2901x131, e2901x130, e2901x129, e2901x128, e2901x127])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x134, (List.forall_mem_cons.mpr ⟨he2901x133, (List.forall_mem_cons.mpr ⟨he2901x132, (List.forall_mem_cons.mpr ⟨he2901x131, (List.forall_mem_cons.mpr ⟨he2901x130, (List.forall_mem_cons.mpr ⟨he2901x129, (List.forall_mem_cons.mpr ⟨he2901x128, (List.forall_mem_cons.mpr ⟨he2901x127, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_145 : Slab 2901 3100 12 4 2 78 145 64090000000000000 :=
  slab_of (h:=((5563409,1587601,717893,1591091),3490)) (D:=80) (s:=e2901x142) (ss:=[e2901x141, e2901x140, e2901x139, e2901x138, e2901x137, e2901x136, e2901x135])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x142, (List.forall_mem_cons.mpr ⟨he2901x141, (List.forall_mem_cons.mpr ⟨he2901x140, (List.forall_mem_cons.mpr ⟨he2901x139, (List.forall_mem_cons.mpr ⟨he2901x138, (List.forall_mem_cons.mpr ⟨he2901x137, (List.forall_mem_cons.mpr ⟨he2901x136, (List.forall_mem_cons.mpr ⟨he2901x135, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_267 : Slab 2901 3100 12 4 2 146 267 64090000000000000 :=
  slab_of (h:=((5611232,1601248,724064,1604768),3520)) (D:=80) (s:=e2901x150) (ss:=[e2901x149, e2901x148, e2901x147, e2901x146, e2901x145, e2901x144, e2901x143])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x150, (List.forall_mem_cons.mpr ⟨he2901x149, (List.forall_mem_cons.mpr ⟨he2901x148, (List.forall_mem_cons.mpr ⟨he2901x147, (List.forall_mem_cons.mpr ⟨he2901x146, (List.forall_mem_cons.mpr ⟨he2901x145, (List.forall_mem_cons.mpr ⟨he2901x144, (List.forall_mem_cons.mpr ⟨he2901x143, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_394 : Slab 2901 3100 12 4 2 268 394 64090000000000000 :=
  slab_of (h:=((5722710,1623993,734349,1627563),3570)) (D:=80) (s:=e2901x158) (ss:=[e2901x157, e2901x156, e2901x155, e2901x154, e2901x153, e2901x152, e2901x151])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x158, (List.forall_mem_cons.mpr ⟨he2901x157, (List.forall_mem_cons.mpr ⟨he2901x156, (List.forall_mem_cons.mpr ⟨he2901x155, (List.forall_mem_cons.mpr ⟨he2901x154, (List.forall_mem_cons.mpr ⟨he2901x153, (List.forall_mem_cons.mpr ⟨he2901x152, (List.forall_mem_cons.mpr ⟨he2901x151, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_563 : Slab 2901 3100 12 4 2 395 563 64090000000000000 :=
  slab_of (h:=((5850623,1665042,738463,1668632),3590)) (D:=80) (s:=e2901x165) (ss:=[e2901x165, e2901x164, e2901x163, e2901x162, e2901x161, e2901x160, e2901x166])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x165, (List.forall_mem_cons.mpr ⟨he2901x165, (List.forall_mem_cons.mpr ⟨he2901x164, (List.forall_mem_cons.mpr ⟨he2901x163, (List.forall_mem_cons.mpr ⟨he2901x162, (List.forall_mem_cons.mpr ⟨he2901x161, (List.forall_mem_cons.mpr ⟨he2901x160, (List.forall_mem_cons.mpr ⟨he2901x166, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_12_4 : Slab 2901 3100 12 4 2 1 563 64090000000000000 :=
  (Slab.join band2901_12_4_35 (Slab.join band2901_12_4_77 (Slab.join band2901_12_4_145 (Slab.join band2901_12_4_267 (Slab.join band2901_12_4_394 band2901_12_4_563)))))

private theorem band2901_6_2_35 : Slab 2901 3100 6 2 1 1 35 21660000000000000 :=
  slab_of (h:=((6893160,1897145,830035,1902595),5450)) (D:=28) (s:=e2901x167) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x167, (by simp)⟩) (by decide +kernel)

private theorem band2901_6_2_77 : Slab 2901 3100 6 2 1 36 77 21660000000000000 :=
  slab_of (h:=((5585388,1542474,683802,1546494),4020)) (D:=28) (s:=e2901x175) (ss:=[e2901x174, e2901x173, e2901x172, e2901x171, e2901x170, e2901x169, e2901x168])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x175, (List.forall_mem_cons.mpr ⟨he2901x174, (List.forall_mem_cons.mpr ⟨he2901x173, (List.forall_mem_cons.mpr ⟨he2901x172, (List.forall_mem_cons.mpr ⟨he2901x171, (List.forall_mem_cons.mpr ⟨he2901x170, (List.forall_mem_cons.mpr ⟨he2901x169, (List.forall_mem_cons.mpr ⟨he2901x168, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_6_2_145 : Slab 2901 3100 6 2 1 78 145 21660000000000000 :=
  slab_of (h:=((5348447,1497595,667670,1501325),3730)) (D:=28) (s:=e2901x183) (ss:=[e2901x182, e2901x181, e2901x180, e2901x179, e2901x178, e2901x177, e2901x176])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x183, (List.forall_mem_cons.mpr ⟨he2901x182, (List.forall_mem_cons.mpr ⟨he2901x181, (List.forall_mem_cons.mpr ⟨he2901x180, (List.forall_mem_cons.mpr ⟨he2901x179, (List.forall_mem_cons.mpr ⟨he2901x178, (List.forall_mem_cons.mpr ⟨he2901x177, (List.forall_mem_cons.mpr ⟨he2901x176, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_6_2_267 : Slab 2901 3100 6 2 1 146 267 21660000000000000 :=
  slab_of (h:=((5391464,1509640,673040,1513400),3760)) (D:=28) (s:=e2901x191) (ss:=[e2901x190, e2901x189, e2901x188, e2901x187, e2901x186, e2901x185, e2901x184])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x191, (List.forall_mem_cons.mpr ⟨he2901x190, (List.forall_mem_cons.mpr ⟨he2901x189, (List.forall_mem_cons.mpr ⟨he2901x188, (List.forall_mem_cons.mpr ⟨he2901x187, (List.forall_mem_cons.mpr ⟨he2901x186, (List.forall_mem_cons.mpr ⟨he2901x185, (List.forall_mem_cons.mpr ⟨he2901x184, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_6_2_394 : Slab 2901 3100 6 2 1 268 394 21660000000000000 :=
  slab_of (h:=((5389614,1514376,660510,1518066),3690)) (D:=28) (s:=e2901x199) (ss:=[e2901x198, e2901x197, e2901x196, e2901x195, e2901x194, e2901x193, e2901x192])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x199, (List.forall_mem_cons.mpr ⟨he2901x198, (List.forall_mem_cons.mpr ⟨he2901x197, (List.forall_mem_cons.mpr ⟨he2901x196, (List.forall_mem_cons.mpr ⟨he2901x195, (List.forall_mem_cons.mpr ⟨he2901x194, (List.forall_mem_cons.mpr ⟨he2901x193, (List.forall_mem_cons.mpr ⟨he2901x192, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_6_2_563 : Slab 2901 3100 6 2 1 395 563 21660000000000000 :=
  slab_of (h:=((5503010,1551410,695230,1555110),3700)) (D:=28) (s:=e2901x207) (ss:=[e2901x206, e2901x205, e2901x204, e2901x203, e2901x202, e2901x201, e2901x208])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x207, (List.forall_mem_cons.mpr ⟨he2901x206, (List.forall_mem_cons.mpr ⟨he2901x205, (List.forall_mem_cons.mpr ⟨he2901x204, (List.forall_mem_cons.mpr ⟨he2901x203, (List.forall_mem_cons.mpr ⟨he2901x202, (List.forall_mem_cons.mpr ⟨he2901x201, (List.forall_mem_cons.mpr ⟨he2901x208, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_6_2 : Slab 2901 3100 6 2 1 1 563 21660000000000000 :=
  (Slab.join band2901_6_2_35 (Slab.join band2901_6_2_77 (Slab.join band2901_6_2_145 (Slab.join band2901_6_2_267 (Slab.join band2901_6_2_394 band2901_6_2_563)))))

end Koala7049.Lift
