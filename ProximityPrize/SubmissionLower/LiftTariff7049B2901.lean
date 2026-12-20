import ProximityPrize.SubmissionLower.Slab7049
import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G21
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
private def e2901x0 : Device := ⟨⟨97,133,37,37,16,21,504⟩,250000,16⟩
private theorem he2901x0 : proved 2901 3100 e2901x0 := paired (lo:=2901) (hi:=3100) dat97_133_37_16 sav133_37_16_16_250000 sav133_37_16_21_504 (by decide +kernel)
private def e2901x1 : Device := ⟨⟨44,60,18,18,8,1,101⟩,107,2⟩
private theorem he2901x1 : proved 2901 3100 e2901x1 := paired (lo:=2901) (hi:=3100) dat44_60_18_8 sav60_18_8_2_107 sav60_18_8_1_101 (by decide +kernel)
private def e2901x2 : Device := ⟨⟨49,67,20,20,9,2,102⟩,107,2⟩
private theorem he2901x2 : proved 2901 3100 e2901x2 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_2_107 sav67_20_9_2_102 (by decide +kernel)
private def e2901x3 : Device := ⟨⟨53,72,22,22,10,3,105⟩,107,2⟩
private theorem he2901x3 : proved 2901 3100 e2901x3 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_2_107 sav72_22_10_3_105 (by decide +kernel)
private def e2901x4 : Device := ⟨⟨58,79,24,24,11,4,106⟩,107,2⟩
private theorem he2901x4 : proved 2901 3100 e2901x4 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_2_107 sav79_24_11_4_106 (by decide +kernel)
private def e2901x5 : Device := ⟨⟨64,87,27,27,12,5,102⟩,107,2⟩
private theorem he2901x5 : proved 2901 3100 e2901x5 := paired (lo:=2901) (hi:=3100) dat64_87_27_12 sav87_27_12_2_107 sav87_27_12_5_102 (by decide +kernel)
private def e2901x6 : Device := ⟨⟨72,98,31,31,14,7,111⟩,107,2⟩
private theorem he2901x6 : proved 2901 3100 e2901x6 := paired (lo:=2901) (hi:=3100) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_7_111 (by decide +kernel)
private def e2901x7 : Device := ⟨⟨81,110,35,35,16,9,120⟩,107,2⟩
private theorem he2901x7 : proved 2901 3100 e2901x7 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_9_120 (by decide +kernel)
private def e2901x8 : Device := ⟨⟨107,147,41,41,18,23,381⟩,250000,18⟩
private theorem he2901x8 : proved 2901 3100 e2901x8 := paired (lo:=2901) (hi:=3100) dat107_147_41_18 sav147_41_18_18_250000 sav147_41_18_23_381 (by decide +kernel)
private def e2901x9 : Device := ⟨⟨33,45,13,13,6,0,98⟩,77,0⟩
private theorem he2901x9 : proved 2901 3100 e2901x9 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_77 sav45_13_6_0_98 (by decide +kernel)
private def e2901x10 : Device := ⟨⟨38,52,15,15,7,1,100⟩,155,1⟩
private theorem he2901x10 : proved 2901 3100 e2901x10 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_1_155 sav52_15_7_1_100 (by decide +kernel)
private def e2901x11 : Device := ⟨⟨42,57,17,17,8,2,95⟩,155,1⟩
private theorem he2901x11 : proved 2901 3100 e2901x11 := paired (lo:=2901) (hi:=3100) dat42_57_17_8 sav57_17_8_1_155 sav57_17_8_2_95 (by decide +kernel)
private def e2901x12 : Device := ⟨⟨47,64,19,19,9,3,86⟩,155,1⟩
private theorem he2901x12 : proved 2901 3100 e2901x12 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_1_155 sav64_19_9_3_86 (by decide +kernel)
private def e2901x13 : Device := ⟨⟨55,75,23,23,11,5,81⟩,155,1⟩
private theorem he2901x13 : proved 2901 3100 e2901x13 := paired (lo:=2901) (hi:=3100) dat55_75_23_11 sav75_23_11_1_155 sav75_23_11_5_81 (by decide +kernel)
private def e2901x14 : Device := ⟨⟨67,91,28,28,13,10,102⟩,233,2⟩
private theorem he2901x14 : proved 2901 3100 e2901x14 := paired (lo:=2901) (hi:=3100) dat67_91_28_13 sav91_28_13_2_233 sav91_28_13_10_102 (by decide +kernel)
private def e2901x15 : Device := ⟨⟨80,109,34,34,16,15,108⟩,233,2⟩
private theorem he2901x15 : proved 2901 3100 e2901x15 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_2_233 sav109_34_16_15_108 (by decide +kernel)
private def e2901x16 : Device := ⟨⟨111,152,43,43,19,24,355⟩,90293,19⟩
private theorem he2901x16 : proved 2901 3100 e2901x16 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_90293 sav152_43_19_24_355 (by decide +kernel)
private def e2901x17 : Device := ⟨⟨30,41,11,11,5,0,147⟩,145,0⟩
private theorem he2901x17 : proved 2901 3100 e2901x17 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_145 sav41_11_5_0_147 (by decide +kernel)
private def e2901x18 : Device := ⟨⟨32,44,12,12,5,0,83⟩,145,0⟩
private theorem he2901x18 : proved 2901 3100 e2901x18 := paired (lo:=2901) (hi:=3100) dat32_44_12_5 sav44_12_5_0_145 sav44_12_5_0_83 (by decide +kernel)
private def e2901x19 : Device := ⟨⟨35,48,14,14,6,1,83⟩,145,0⟩
private theorem he2901x19 : proved 2901 3100 e2901x19 := paired (lo:=2901) (hi:=3100) dat35_48_14_6 sav48_14_6_0_145 sav48_14_6_1_83 (by decide +kernel)
private def e2901x20 : Device := ⟨⟨40,55,16,16,7,2,75⟩,145,0⟩
private theorem he2901x20 : proved 2901 3100 e2901x20 := paired (lo:=2901) (hi:=3100) dat40_55_16_7 sav55_16_7_0_145 sav55_16_7_2_75 (by decide +kernel)
private def e2901x21 : Device := ⟨⟨49,67,20,20,9,5,82⟩,145,0⟩
private theorem he2901x21 : proved 2901 3100 e2901x21 := paired (lo:=2901) (hi:=3100) dat49_67_20_9 sav67_20_9_0_145 sav67_20_9_5_82 (by decide +kernel)
private def e2901x22 : Device := ⟨⟨63,86,26,26,12,9,79⟩,291,1⟩
private theorem he2901x22 : proved 2901 3100 e2901x22 := paired (lo:=2901) (hi:=3100) dat63_86_26_12 sav86_26_12_1_291 sav86_26_12_9_79 (by decide +kernel)
private def e2901x23 : Device := ⟨⟨80,109,34,34,16,18,99⟩,291,1⟩
private theorem he2901x23 : proved 2901 3100 e2901x23 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_291 sav109_34_16_18_99 (by decide +kernel)
private def e2901x24 : Device := ⟨⟨111,152,43,43,19,24,358⟩,27447,19⟩
private theorem he2901x24 : proved 2901 3100 e2901x24 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_27447 sav152_43_19_24_358 (by decide +kernel)
private def e2901x25 : Device := ⟨⟨28,38,11,11,5,0,144⟩,267,0⟩
private theorem he2901x25 : proved 2901 3100 e2901x25 := paired (lo:=2901) (hi:=3100) dat28_38_11_5 sav38_11_5_0_267 sav38_11_5_0_144 (by decide +kernel)
private def e2901x26 : Device := ⟨⟨30,41,11,11,5,0,100⟩,267,0⟩
private theorem he2901x26 : proved 2901 3100 e2901x26 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_267 sav41_11_5_0_100 (by decide +kernel)
private def e2901x27 : Device := ⟨⟨33,45,13,13,6,1,89⟩,267,0⟩
private theorem he2901x27 : proved 2901 3100 e2901x27 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_267 sav45_13_6_1_89 (by decide +kernel)
private def e2901x28 : Device := ⟨⟨38,52,15,15,7,2,72⟩,267,0⟩
private theorem he2901x28 : proved 2901 3100 e2901x28 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_267 sav52_15_7_2_72 (by decide +kernel)
private def e2901x29 : Device := ⟨⟨47,64,19,19,9,5,72⟩,267,0⟩
private theorem he2901x29 : proved 2901 3100 e2901x29 := paired (lo:=2901) (hi:=3100) dat47_64_19_9 sav64_19_9_0_267 sav64_19_9_5_72 (by decide +kernel)
private def e2901x30 : Device := ⟨⟨60,82,25,25,12,11,82⟩,267,0⟩
private theorem he2901x30 : proved 2901 3100 e2901x30 := paired (lo:=2901) (hi:=3100) dat60_82_25_12 sav82_25_12_0_267 sav82_25_12_11_82 (by decide +kernel)
private def e2901x31 : Device := ⟨⟨80,109,34,34,16,20,93⟩,535,1⟩
private theorem he2901x31 : proved 2901 3100 e2901x31 := paired (lo:=2901) (hi:=3100) dat80_109_34_16 sav109_34_16_1_535 sav109_34_16_20_93 (by decide +kernel)
private def e2901x32 : Device := ⟨⟨113,155,44,44,19,25,352⟩,12457,19⟩
private theorem he2901x32 : proved 2901 3100 e2901x32 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_12457 sav155_44_19_25_352 (by decide +kernel)
private def e2901x33 : Device := ⟨⟨29,40,10,10,5,0,236⟩,394,0⟩
private theorem he2901x33 : proved 2901 3100 e2901x33 := paired (lo:=2901) (hi:=3100) dat29_40_10_5 sav40_10_5_0_394 sav40_10_5_0_236 (by decide +kernel)
private def e2901x34 : Device := ⟨⟨30,41,11,11,5,0,90⟩,394,0⟩
private theorem he2901x34 : proved 2901 3100 e2901x34 := paired (lo:=2901) (hi:=3100) dat30_41_11_5 sav41_11_5_0_394 sav41_11_5_0_90 (by decide +kernel)
private def e2901x35 : Device := ⟨⟨33,45,13,13,6,1,80⟩,394,0⟩
private theorem he2901x35 : proved 2901 3100 e2901x35 := paired (lo:=2901) (hi:=3100) dat33_45_13_6 sav45_13_6_0_394 sav45_13_6_1_80 (by decide +kernel)
private def e2901x36 : Device := ⟨⟨38,52,15,15,7,2,66⟩,394,0⟩
private theorem he2901x36 : proved 2901 3100 e2901x36 := paired (lo:=2901) (hi:=3100) dat38_52_15_7 sav52_15_7_0_394 sav52_15_7_2_66 (by decide +kernel)
private def e2901x37 : Device := ⟨⟨46,63,18,18,8,5,74⟩,394,0⟩
private theorem he2901x37 : proved 2901 3100 e2901x37 := paired (lo:=2901) (hi:=3100) dat46_63_18_8 sav63_18_8_0_394 sav63_18_8_5_74 (by decide +kernel)
private def e2901x38 : Device := ⟨⟨58,79,24,24,11,10,73⟩,394,0⟩
private theorem he2901x38 : proved 2901 3100 e2901x38 := paired (lo:=2901) (hi:=3100) dat58_79_24_11 sav79_24_11_0_394 sav79_24_11_10_73 (by decide +kernel)
private def e2901x39 : Device := ⟨⟨78,106,33,33,15,21,91⟩,394,0⟩
private theorem he2901x39 : proved 2901 3100 e2901x39 := paired (lo:=2901) (hi:=3100) dat78_106_33_15 sav106_33_15_0_394 sav106_33_15_21_91 (by decide +kernel)
private def e2901x40 : Device := ⟨⟨115,158,45,45,20,25,351⟩,6499,20⟩
private theorem he2901x40 : proved 2901 3100 e2901x40 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_6499 sav158_45_20_25_351 (by decide +kernel)
private def e2901x41 : Device := ⟨⟨99,136,38,38,16,22,467⟩,250000,16⟩
private theorem he2901x41 : proved 2901 3100 e2901x41 := paired (lo:=2901) (hi:=3100) dat99_136_38_16 sav136_38_16_16_250000 sav136_38_16_22_467 (by decide +kernel)
private def e2901x42 : Device := ⟨⟨57,78,24,24,11,4,107⟩,107,2⟩
private theorem he2901x42 : proved 2901 3100 e2901x42 := paired (lo:=2901) (hi:=3100) dat57_78_24_11 sav78_24_11_2_107 sav78_24_11_4_107 (by decide +kernel)
private def e2901x43 : Device := ⟨⟨108,148,42,42,18,24,371⟩,250000,18⟩
private theorem he2901x43 : proved 2901 3100 e2901x43 := paired (lo:=2901) (hi:=3100) dat108_148_42_18 sav148_42_18_18_250000 sav148_42_18_24_371 (by decide +kernel)
private def e2901x44 : Device := ⟨⟨38,52,15,15,6,1,109⟩,155,1⟩
private theorem he2901x44 : proved 2901 3100 e2901x44 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_1_155 sav52_15_6_1_109 (by decide +kernel)
private def e2901x45 : Device := ⟨⟨42,57,17,17,7,2,99⟩,155,1⟩
private theorem he2901x45 : proved 2901 3100 e2901x45 := paired (lo:=2901) (hi:=3100) dat42_57_17_7 sav57_17_7_1_155 sav57_17_7_2_99 (by decide +kernel)
private def e2901x46 : Device := ⟨⟨47,64,19,19,8,3,88⟩,155,1⟩
private theorem he2901x46 : proved 2901 3100 e2901x46 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_1_155 sav64_19_8_3_88 (by decide +kernel)
private def e2901x47 : Device := ⟨⟨55,75,23,23,10,5,82⟩,155,1⟩
private theorem he2901x47 : proved 2901 3100 e2901x47 := paired (lo:=2901) (hi:=3100) dat55_75_23_10 sav75_23_10_1_155 sav75_23_10_5_82 (by decide +kernel)
private def e2901x48 : Device := ⟨⟨67,91,28,28,12,9,94⟩,233,2⟩
private theorem he2901x48 : proved 2901 3100 e2901x48 := paired (lo:=2901) (hi:=3100) dat67_91_28_12 sav91_28_12_2_233 sav91_28_12_9_94 (by decide +kernel)
private def e2901x49 : Device := ⟨⟨80,109,34,34,15,14,102⟩,233,2⟩
private theorem he2901x49 : proved 2901 3100 e2901x49 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_2_233 sav109_34_15_14_102 (by decide +kernel)
private def e2901x50 : Device := ⟨⟨113,155,44,44,19,25,344⟩,90293,19⟩
private theorem he2901x50 : proved 2901 3100 e2901x50 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_90293 sav155_44_19_25_344 (by decide +kernel)
private def e2901x51 : Device := ⟨⟨29,40,11,11,5,0,166⟩,145,0⟩
private theorem he2901x51 : proved 2901 3100 e2901x51 := paired (lo:=2901) (hi:=3100) dat29_40_11_5 sav40_11_5_0_145 sav40_11_5_0_166 (by decide +kernel)
private def e2901x52 : Device := ⟨⟨31,42,12,12,5,0,91⟩,145,0⟩
private theorem he2901x52 : proved 2901 3100 e2901x52 := paired (lo:=2901) (hi:=3100) dat31_42_12_5 sav42_12_5_0_145 sav42_12_5_0_91 (by decide +kernel)
private def e2901x53 : Device := ⟨⟨41,56,17,17,7,2,67⟩,145,0⟩
private theorem he2901x53 : proved 2901 3100 e2901x53 := paired (lo:=2901) (hi:=3100) dat41_56_17_7 sav56_17_7_0_145 sav56_17_7_2_67 (by decide +kernel)
private def e2901x54 : Device := ⟨⟨50,68,21,21,9,5,77⟩,145,0⟩
private theorem he2901x54 : proved 2901 3100 e2901x54 := paired (lo:=2901) (hi:=3100) dat50_68_21_9 sav68_21_9_0_145 sav68_21_9_5_77 (by decide +kernel)
private def e2901x55 : Device := ⟨⟨63,86,26,26,11,10,88⟩,291,1⟩
private theorem he2901x55 : proved 2901 3100 e2901x55 := paired (lo:=2901) (hi:=3100) dat63_86_26_11 sav86_26_11_1_291 sav86_26_11_10_88 (by decide +kernel)
private def e2901x56 : Device := ⟨⟨80,109,34,34,15,18,100⟩,291,1⟩
private theorem he2901x56 : proved 2901 3100 e2901x56 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_1_291 sav109_34_15_18_100 (by decide +kernel)
private def e2901x57 : Device := ⟨⟨113,155,44,44,19,25,347⟩,27447,19⟩
private theorem he2901x57 : proved 2901 3100 e2901x57 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_27447 sav155_44_19_25_347 (by decide +kernel)
private def e2901x58 : Device := ⟨⟨28,38,11,11,4,0,224⟩,267,0⟩
private theorem he2901x58 : proved 2901 3100 e2901x58 := paired (lo:=2901) (hi:=3100) dat28_38_11_4 sav38_11_4_0_267 sav38_11_4_0_224 (by decide +kernel)
private def e2901x59 : Device := ⟨⟨30,41,11,11,4,0,125⟩,267,0⟩
private theorem he2901x59 : proved 2901 3100 e2901x59 := paired (lo:=2901) (hi:=3100) dat30_41_11_4 sav41_11_4_0_267 sav41_11_4_0_125 (by decide +kernel)
private def e2901x60 : Device := ⟨⟨33,45,13,13,5,1,101⟩,267,0⟩
private theorem he2901x60 : proved 2901 3100 e2901x60 := paired (lo:=2901) (hi:=3100) dat33_45_13_5 sav45_13_5_0_267 sav45_13_5_1_101 (by decide +kernel)
private def e2901x61 : Device := ⟨⟨38,52,15,15,6,2,75⟩,267,0⟩
private theorem he2901x61 : proved 2901 3100 e2901x61 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_0_267 sav52_15_6_2_75 (by decide +kernel)
private def e2901x62 : Device := ⟨⟨47,64,19,19,8,5,73⟩,267,0⟩
private theorem he2901x62 : proved 2901 3100 e2901x62 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_267 sav64_19_8_5_73 (by decide +kernel)
private def e2901x63 : Device := ⟨⟨61,83,25,25,11,11,82⟩,267,0⟩
private theorem he2901x63 : proved 2901 3100 e2901x63 := paired (lo:=2901) (hi:=3100) dat61_83_25_11 sav83_25_11_0_267 sav83_25_11_11_82 (by decide +kernel)
private def e2901x64 : Device := ⟨⟨80,109,34,34,15,19,89⟩,535,1⟩
private theorem he2901x64 : proved 2901 3100 e2901x64 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_1_535 sav109_34_15_19_89 (by decide +kernel)
private def e2901x65 : Device := ⟨⟨29,40,10,10,4,0,256⟩,394,0⟩
private theorem he2901x65 : proved 2901 3100 e2901x65 := paired (lo:=2901) (hi:=3100) dat29_40_10_4 sav40_10_4_0_394 sav40_10_4_0_256 (by decide +kernel)
private def e2901x66 : Device := ⟨⟨30,41,11,11,4,0,109⟩,394,0⟩
private theorem he2901x66 : proved 2901 3100 e2901x66 := paired (lo:=2901) (hi:=3100) dat30_41_11_4 sav41_11_4_0_394 sav41_11_4_0_109 (by decide +kernel)
private def e2901x67 : Device := ⟨⟨33,45,13,13,5,1,90⟩,394,0⟩
private theorem he2901x67 : proved 2901 3100 e2901x67 := paired (lo:=2901) (hi:=3100) dat33_45_13_5 sav45_13_5_0_394 sav45_13_5_1_90 (by decide +kernel)
private def e2901x68 : Device := ⟨⟨38,52,15,15,6,2,69⟩,394,0⟩
private theorem he2901x68 : proved 2901 3100 e2901x68 := paired (lo:=2901) (hi:=3100) dat38_52_15_6 sav52_15_6_0_394 sav52_15_6_2_69 (by decide +kernel)
private def e2901x69 : Device := ⟨⟨47,64,19,19,8,5,67⟩,394,0⟩
private theorem he2901x69 : proved 2901 3100 e2901x69 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_394 sav64_19_8_5_67 (by decide +kernel)
private def e2901x70 : Device := ⟨⟨61,83,25,25,11,12,80⟩,394,0⟩
private theorem he2901x70 : proved 2901 3100 e2901x70 := paired (lo:=2901) (hi:=3100) dat61_83_25_11 sav83_25_11_0_394 sav83_25_11_12_80 (by decide +kernel)
private def e2901x71 : Device := ⟨⟨80,109,34,34,15,21,88⟩,394,0⟩
private theorem he2901x71 : proved 2901 3100 e2901x71 := paired (lo:=2901) (hi:=3100) dat80_109_34_15 sav109_34_15_0_394 sav109_34_15_21_88 (by decide +kernel)
private def e2901x72 : Device := ⟨⟨116,159,45,45,19,26,352⟩,6499,19⟩
private theorem he2901x72 : proved 2901 3100 e2901x72 := paired (lo:=2901) (hi:=3100) dat116_159_45_19 sav159_45_19_19_6499 sav159_45_19_26_352 (by decide +kernel)
private def e2901x73 : Device := ⟨⟨110,151,42,42,18,24,366⟩,250000,18⟩
private theorem he2901x73 : proved 2901 3100 e2901x73 := paired (lo:=2901) (hi:=3100) dat110_151_42_18 sav151_42_18_18_250000 sav151_42_18_24_366 (by decide +kernel)
private def e2901x74 : Device := ⟨⟨113,155,44,44,19,25,344⟩,86826,19⟩
private theorem he2901x74 : proved 2901 3100 e2901x74 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_86826 sav155_44_19_25_344 (by decide +kernel)
private def e2901x75 : Device := ⟨⟨39,53,16,16,7,2,78⟩,145,0⟩
private theorem he2901x75 : proved 2901 3100 e2901x75 := paired (lo:=2901) (hi:=3100) dat39_53_16_7 sav53_16_7_0_145 sav53_16_7_2_78 (by decide +kernel)
private def e2901x76 : Device := ⟨⟨47,64,19,19,8,4,78⟩,145,0⟩
private theorem he2901x76 : proved 2901 3100 e2901x76 := paired (lo:=2901) (hi:=3100) dat47_64_19_8 sav64_19_8_0_145 sav64_19_8_4_78 (by decide +kernel)
private def e2901x77 : Device := ⟨⟨60,82,25,25,11,9,86⟩,291,1⟩
private theorem he2901x77 : proved 2901 3100 e2901x77 := paired (lo:=2901) (hi:=3100) dat60_82_25_11 sav82_25_11_1_291 sav82_25_11_9_86 (by decide +kernel)
private def e2901x78 : Device := ⟨⟨79,108,33,33,15,17,97⟩,291,1⟩
private theorem he2901x78 : proved 2901 3100 e2901x78 := paired (lo:=2901) (hi:=3100) dat79_108_33_15 sav108_33_15_1_291 sav108_33_15_17_97 (by decide +kernel)
private def e2901x79 : Device := ⟨⟨113,155,44,44,19,25,347⟩,26842,19⟩
private theorem he2901x79 : proved 2901 3100 e2901x79 := paired (lo:=2901) (hi:=3100) dat113_155_44_19 sav155_44_19_19_26842 sav155_44_19_25_347 (by decide +kernel)
private def e2901x80 : Device := ⟨⟨116,159,45,45,19,26,343⟩,12263,19⟩
private theorem he2901x80 : proved 2901 3100 e2901x80 := paired (lo:=2901) (hi:=3100) dat116_159_45_19 sav159_45_19_19_12263 sav159_45_19_26_343 (by decide +kernel)
private def e2901x81 : Device := ⟨⟨118,162,46,46,20,26,341⟩,6420,20⟩
private theorem he2901x81 : proved 2901 3100 e2901x81 := paired (lo:=2901) (hi:=3100) dat118_162_46_20 sav162_46_20_20_6420 sav162_46_20_26_341 (by decide +kernel)
private def e2901x82 : Device := ⟨⟨102,140,39,39,17,22,427⟩,250000,17⟩
private theorem he2901x82 : proved 2901 3100 e2901x82 := paired (lo:=2901) (hi:=3100) dat102_140_39_17 sav140_39_17_17_250000 sav140_39_17_22_427 (by decide +kernel)
private def e2901x83 : Device := ⟨⟨111,152,43,43,19,24,354⟩,250000,19⟩
private theorem he2901x83 : proved 2901 3100 e2901x83 := paired (lo:=2901) (hi:=3100) dat111_152_43_19 sav152_43_19_19_250000 sav152_43_19_24_354 (by decide +kernel)
private def e2901x84 : Device := ⟨⟨81,110,35,35,16,14,99⟩,233,2⟩
private theorem he2901x84 : proved 2901 3100 e2901x84 := paired (lo:=2901) (hi:=3100) dat81_110_35_16 sav110_35_16_2_233 sav110_35_16_14_99 (by decide +kernel)
private def e2901x85 : Device := ⟨⟨115,158,45,45,20,25,334⟩,85714,20⟩
private theorem he2901x85 : proved 2901 3100 e2901x85 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_85714 sav158_45_20_25_334 (by decide +kernel)
private def e2901x86 : Device := ⟨⟨115,158,45,45,20,25,337⟩,26645,20⟩
private theorem he2901x86 : proved 2901 3100 e2901x86 := paired (lo:=2901) (hi:=3100) dat115_158_45_20 sav158_45_20_20_26645 sav158_45_20_25_337 (by decide +kernel)
private def e2901x87 : Device := ⟨⟨116,159,45,45,20,25,341⟩,12199,20⟩
private theorem he2901x87 : proved 2901 3100 e2901x87 := paired (lo:=2901) (hi:=3100) dat116_159_45_20 sav159_45_20_20_12199 sav159_45_20_25_341 (by decide +kernel)
private def e2901x88 : Device := ⟨⟨27,37,10,10,5,0,369⟩,394,0⟩
private theorem he2901x88 : proved 2901 3100 e2901x88 := paired (lo:=2901) (hi:=3100) dat27_37_10_5 sav37_10_5_0_394 sav37_10_5_0_369 (by decide +kernel)
private def e2901x89 : Device := ⟨⟨41,56,16,16,7,3,70⟩,394,0⟩
private theorem he2901x89 : proved 2901 3100 e2901x89 := paired (lo:=2901) (hi:=3100) dat41_56_16_7 sav56_16_7_0_394 sav56_16_7_3_70 (by decide +kernel)
private def e2901x90 : Device := ⟨⟨53,72,22,22,10,8,72⟩,394,0⟩
private theorem he2901x90 : proved 2901 3100 e2901x90 := paired (lo:=2901) (hi:=3100) dat53_72_22_10 sav72_22_10_0_394 sav72_22_10_8_72 (by decide +kernel)
private def e2901x91 : Device := ⟨⟨75,102,32,32,15,19,86⟩,394,0⟩
private theorem he2901x91 : proved 2901 3100 e2901x91 := paired (lo:=2901) (hi:=3100) dat75_102_32_15 sav102_32_15_0_394 sav102_32_15_19_86 (by decide +kernel)
private def e2901x92 : Device := ⟨⟨118,162,46,46,20,26,341⟩,6394,20⟩
private theorem he2901x92 : proved 2901 3100 e2901x92 := paired (lo:=2901) (hi:=3100) dat118_162_46_20 sav162_46_20_20_6394 sav162_46_20_26_341 (by decide +kernel)

private theorem band2901_8_2_35 : Slab 2901 3100 8 2 1 1 35 24130000000000000 :=
  slab_of (h:=((6554016,1754424,767592,1759464),50000)) (D:=28) (s:=e2901x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x0, (by simp)⟩) (by decide +kernel)

private theorem band2901_8_2_77 : Slab 2901 3100 8 2 1 36 77 24130000000000000 :=
  slab_of (h:=((5429250,1461897,648081,1465707),50000)) (D:=28) (s:=e2901x1) (ss:=[e2901x2, e2901x3, e2901x4, e2901x5, e2901x6, e2901x7, e2901x8])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x1, (List.forall_mem_cons.mpr ⟨he2901x2, (List.forall_mem_cons.mpr ⟨he2901x3, (List.forall_mem_cons.mpr ⟨he2901x4, (List.forall_mem_cons.mpr ⟨he2901x5, (List.forall_mem_cons.mpr ⟨he2901x6, (List.forall_mem_cons.mpr ⟨he2901x7, (List.forall_mem_cons.mpr ⟨he2901x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_145 : Slab 2901 3100 8 2 1 78 145 24130000000000000 :=
  slab_of (h:=((5216725,1425325,635450,1428875),50000)) (D:=28) (s:=e2901x9) (ss:=[e2901x10, e2901x11, e2901x12, e2901x13, e2901x14, e2901x15, e2901x16])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x9, (List.forall_mem_cons.mpr ⟨he2901x10, (List.forall_mem_cons.mpr ⟨he2901x11, (List.forall_mem_cons.mpr ⟨he2901x12, (List.forall_mem_cons.mpr ⟨he2901x13, (List.forall_mem_cons.mpr ⟨he2901x14, (List.forall_mem_cons.mpr ⟨he2901x15, (List.forall_mem_cons.mpr ⟨he2901x16, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_267 : Slab 2901 3100 8 2 1 146 267 24130000000000000 :=
  slab_of (h:=((5260810,1437370,640820,1440950),50000)) (D:=28) (s:=e2901x17) (ss:=[e2901x18, e2901x19, e2901x20, e2901x21, e2901x22, e2901x23, e2901x24])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x17, (List.forall_mem_cons.mpr ⟨he2901x18, (List.forall_mem_cons.mpr ⟨he2901x19, (List.forall_mem_cons.mpr ⟨he2901x20, (List.forall_mem_cons.mpr ⟨he2901x21, (List.forall_mem_cons.mpr ⟨he2901x22, (List.forall_mem_cons.mpr ⟨he2901x23, (List.forall_mem_cons.mpr ⟨he2901x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_394 : Slab 2901 3100 8 2 1 268 394 24130000000000000 :=
  slab_of (h:=((5266624,1444608,630080,1448128),50000)) (D:=28) (s:=e2901x25) (ss:=[e2901x26, e2901x27, e2901x28, e2901x29, e2901x30, e2901x31, e2901x32])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x25, (List.forall_mem_cons.mpr ⟨he2901x26, (List.forall_mem_cons.mpr ⟨he2901x27, (List.forall_mem_cons.mpr ⟨he2901x28, (List.forall_mem_cons.mpr ⟨he2901x29, (List.forall_mem_cons.mpr ⟨he2901x30, (List.forall_mem_cons.mpr ⟨he2901x31, (List.forall_mem_cons.mpr ⟨he2901x32, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_2_535 : Slab 2901 3100 8 2 1 395 535 24130000000000000 :=
  slab_of (h:=((5345379,1471743,659529,1475253),50000)) (D:=28) (s:=e2901x33) (ss:=[e2901x34, e2901x35, e2901x36, e2901x37, e2901x38, e2901x39, e2901x40])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x33, (List.forall_mem_cons.mpr ⟨he2901x34, (List.forall_mem_cons.mpr ⟨he2901x35, (List.forall_mem_cons.mpr ⟨he2901x36, (List.forall_mem_cons.mpr ⟨he2901x37, (List.forall_mem_cons.mpr ⟨he2901x38, (List.forall_mem_cons.mpr ⟨he2901x39, (List.forall_mem_cons.mpr ⟨he2901x40, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_8_2 : Slab 2901 3100 8 2 1 1 535 24130000000000000 :=
  (Slab.join band2901_8_2_35 (Slab.join band2901_8_2_77 (Slab.join band2901_8_2_145 (Slab.join band2901_8_2_267 (Slab.join band2901_8_2_394 band2901_8_2_535)))))

private theorem band2901_8_3_35 : Slab 2901 3100 8 3 1 1 35 33380000000000000 :=
  slab_of (h:=((6197557,1750316,711241,1754986),50000)) (D:=39) (s:=e2901x41) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x41, (by simp)⟩) (by decide +kernel)

private theorem band2901_8_3_77 : Slab 2901 3100 8 3 1 36 77 33380000000000000 :=
  slab_of (h:=((5319769,1522584,631071,1526294),50000)) (D:=39) (s:=e2901x1) (ss:=[e2901x2, e2901x3, e2901x42, e2901x5, e2901x6, e2901x7, e2901x43])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x1, (List.forall_mem_cons.mpr ⟨he2901x2, (List.forall_mem_cons.mpr ⟨he2901x3, (List.forall_mem_cons.mpr ⟨he2901x42, (List.forall_mem_cons.mpr ⟨he2901x5, (List.forall_mem_cons.mpr ⟨he2901x6, (List.forall_mem_cons.mpr ⟨he2901x7, (List.forall_mem_cons.mpr ⟨he2901x43, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_145 : Slab 2901 3100 8 3 1 78 145 33380000000000000 :=
  slab_of (h:=((5146928,1473008,615760,1476448),50000)) (D:=39) (s:=e2901x9) (ss:=[e2901x44, e2901x45, e2901x46, e2901x47, e2901x48, e2901x49, e2901x50])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x9, (List.forall_mem_cons.mpr ⟨he2901x44, (List.forall_mem_cons.mpr ⟨he2901x45, (List.forall_mem_cons.mpr ⟨he2901x46, (List.forall_mem_cons.mpr ⟨he2901x47, (List.forall_mem_cons.mpr ⟨he2901x48, (List.forall_mem_cons.mpr ⟨he2901x49, (List.forall_mem_cons.mpr ⟨he2901x50, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_267 : Slab 2901 3100 8 3 1 146 267 33380000000000000 :=
  slab_of (h:=((5191814,1485854,621130,1489324),50000)) (D:=39) (s:=e2901x51) (ss:=[e2901x52, e2901x19, e2901x53, e2901x54, e2901x55, e2901x56, e2901x57])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x51, (List.forall_mem_cons.mpr ⟨he2901x52, (List.forall_mem_cons.mpr ⟨he2901x19, (List.forall_mem_cons.mpr ⟨he2901x53, (List.forall_mem_cons.mpr ⟨he2901x54, (List.forall_mem_cons.mpr ⟨he2901x55, (List.forall_mem_cons.mpr ⟨he2901x56, (List.forall_mem_cons.mpr ⟨he2901x57, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_394 : Slab 2901 3100 8 3 1 268 394 33380000000000000 :=
  slab_of (h:=((5266624,1507264,630080,1510784),50000)) (D:=39) (s:=e2901x58) (ss:=[e2901x59, e2901x60, e2901x61, e2901x62, e2901x63, e2901x64, e2901x32])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x58, (List.forall_mem_cons.mpr ⟨he2901x59, (List.forall_mem_cons.mpr ⟨he2901x60, (List.forall_mem_cons.mpr ⟨he2901x61, (List.forall_mem_cons.mpr ⟨he2901x62, (List.forall_mem_cons.mpr ⟨he2901x63, (List.forall_mem_cons.mpr ⟨he2901x64, (List.forall_mem_cons.mpr ⟨he2901x32, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_8_3_535 : Slab 2901 3100 8 3 1 395 535 33380000000000000 :=
  slab_of (h:=((5391936,1538592,630080,1542112),50000)) (D:=39) (s:=e2901x65) (ss:=[e2901x66, e2901x67, e2901x68, e2901x69, e2901x70, e2901x71, e2901x72])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x65, (List.forall_mem_cons.mpr ⟨he2901x66, (List.forall_mem_cons.mpr ⟨he2901x67, (List.forall_mem_cons.mpr ⟨he2901x68, (List.forall_mem_cons.mpr ⟨he2901x69, (List.forall_mem_cons.mpr ⟨he2901x70, (List.forall_mem_cons.mpr ⟨he2901x71, (List.forall_mem_cons.mpr ⟨he2901x72, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_8_3 : Slab 2901 3100 8 3 1 1 535 33380000000000000 :=
  (Slab.join band2901_8_3_35 (Slab.join band2901_8_3_77 (Slab.join band2901_8_3_145 (Slab.join band2901_8_3_267 (Slab.join band2901_8_3_394 band2901_8_3_535)))))

private theorem band2901_11_3_35 : Slab 2901 3100 11 3 1 1 35 40130000000000000 :=
  slab_of (h:=((6446935,1750316,711241,1754986),50000)) (D:=57) (s:=e2901x41) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x41, (by simp)⟩) (by decide +kernel)

private theorem band2901_11_3_77 : Slab 2901 3100 11 3 1 36 77 40130000000000000 :=
  slab_of (h:=((5541240,1502064,622566,1505724),50000)) (D:=57) (s:=e2901x1) (ss:=[e2901x2, e2901x3, e2901x4, e2901x5, e2901x6, e2901x7, e2901x73])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x1, (List.forall_mem_cons.mpr ⟨he2901x2, (List.forall_mem_cons.mpr ⟨he2901x3, (List.forall_mem_cons.mpr ⟨he2901x4, (List.forall_mem_cons.mpr ⟨he2901x5, (List.forall_mem_cons.mpr ⟨he2901x6, (List.forall_mem_cons.mpr ⟨he2901x7, (List.forall_mem_cons.mpr ⟨he2901x73, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_145 : Slab 2901 3100 11 3 1 78 145 40130000000000000 :=
  slab_of (h:=((5330624,1473008,615760,1476448),50000)) (D:=57) (s:=e2901x9) (ss:=[e2901x44, e2901x45, e2901x46, e2901x47, e2901x48, e2901x49, e2901x74])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x9, (List.forall_mem_cons.mpr ⟨he2901x44, (List.forall_mem_cons.mpr ⟨he2901x45, (List.forall_mem_cons.mpr ⟨he2901x46, (List.forall_mem_cons.mpr ⟨he2901x47, (List.forall_mem_cons.mpr ⟨he2901x48, (List.forall_mem_cons.mpr ⟨he2901x49, (List.forall_mem_cons.mpr ⟨he2901x74, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_267 : Slab 2901 3100 11 3 1 146 267 40130000000000000 :=
  slab_of (h:=((5377112,1485854,621130,1489324),50000)) (D:=57) (s:=e2901x17) (ss:=[e2901x18, e2901x19, e2901x75, e2901x76, e2901x77, e2901x78, e2901x79])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x17, (List.forall_mem_cons.mpr ⟨he2901x18, (List.forall_mem_cons.mpr ⟨he2901x19, (List.forall_mem_cons.mpr ⟨he2901x75, (List.forall_mem_cons.mpr ⟨he2901x76, (List.forall_mem_cons.mpr ⟨he2901x77, (List.forall_mem_cons.mpr ⟨he2901x78, (List.forall_mem_cons.mpr ⟨he2901x79, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_394 : Slab 2901 3100 11 3 1 268 394 40130000000000000 :=
  slab_of (h:=((5437236,1499253,613970,1502683),50000)) (D:=57) (s:=e2901x58) (ss:=[e2901x59, e2901x60, e2901x61, e2901x62, e2901x63, e2901x64, e2901x80])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x58, (List.forall_mem_cons.mpr ⟨he2901x59, (List.forall_mem_cons.mpr ⟨he2901x60, (List.forall_mem_cons.mpr ⟨he2901x61, (List.forall_mem_cons.mpr ⟨he2901x62, (List.forall_mem_cons.mpr ⟨he2901x63, (List.forall_mem_cons.mpr ⟨he2901x64, (List.forall_mem_cons.mpr ⟨he2901x80, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_11_3_535 : Slab 2901 3100 11 3 1 395 535 40130000000000000 :=
  slab_of (h:=((5496579,1520860,640739,1524270),50000)) (D:=57) (s:=e2901x65) (ss:=[e2901x66, e2901x67, e2901x68, e2901x69, e2901x70, e2901x71, e2901x81])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x65, (List.forall_mem_cons.mpr ⟨he2901x66, (List.forall_mem_cons.mpr ⟨he2901x67, (List.forall_mem_cons.mpr ⟨he2901x68, (List.forall_mem_cons.mpr ⟨he2901x69, (List.forall_mem_cons.mpr ⟨he2901x70, (List.forall_mem_cons.mpr ⟨he2901x71, (List.forall_mem_cons.mpr ⟨he2901x81, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_11_3 : Slab 2901 3100 11 3 1 1 535 40130000000000000 :=
  (Slab.join band2901_11_3_35 (Slab.join band2901_11_3_77 (Slab.join band2901_11_3_145 (Slab.join band2901_11_3_267 (Slab.join band2901_11_3_394 band2901_11_3_535)))))

private theorem band2901_12_4_35 : Slab 2901 3100 12 4 2 1 35 60480000000000000 :=
  slab_of (h:=((6122753,1714405,764330,1718675),50000)) (D:=80) (s:=e2901x82) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x82, (by simp)⟩) (by decide +kernel)

private theorem band2901_12_4_77 : Slab 2901 3100 12 4 2 36 77 60480000000000000 :=
  slab_of (h:=((5454078,1547334,696672,1550874),50000)) (D:=80) (s:=e2901x1) (ss:=[e2901x2, e2901x3, e2901x42, e2901x5, e2901x6, e2901x7, e2901x83])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x1, (List.forall_mem_cons.mpr ⟨he2901x2, (List.forall_mem_cons.mpr ⟨he2901x3, (List.forall_mem_cons.mpr ⟨he2901x42, (List.forall_mem_cons.mpr ⟨he2901x5, (List.forall_mem_cons.mpr ⟨he2901x6, (List.forall_mem_cons.mpr ⟨he2901x7, (List.forall_mem_cons.mpr ⟨he2901x83, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_145 : Slab 2901 3100 12 4 2 78 145 60480000000000000 :=
  slab_of (h:=((5324294,1519366,687038,1522706),50000)) (D:=80) (s:=e2901x9) (ss:=[e2901x10, e2901x11, e2901x12, e2901x13, e2901x14, e2901x84, e2901x85])
    (a':=78) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x9, (List.forall_mem_cons.mpr ⟨he2901x10, (List.forall_mem_cons.mpr ⟨he2901x11, (List.forall_mem_cons.mpr ⟨he2901x12, (List.forall_mem_cons.mpr ⟨he2901x13, (List.forall_mem_cons.mpr ⟨he2901x14, (List.forall_mem_cons.mpr ⟨he2901x84, (List.forall_mem_cons.mpr ⟨he2901x85, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_267 : Slab 2901 3100 12 4 2 146 267 60480000000000000 :=
  slab_of (h:=((5372117,1533013,693209,1536383),50000)) (D:=80) (s:=e2901x17) (ss:=[e2901x18, e2901x19, e2901x20, e2901x21, e2901x22, e2901x23, e2901x86])
    (a':=146) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x17, (List.forall_mem_cons.mpr ⟨he2901x18, (List.forall_mem_cons.mpr ⟨he2901x19, (List.forall_mem_cons.mpr ⟨he2901x20, (List.forall_mem_cons.mpr ⟨he2901x21, (List.forall_mem_cons.mpr ⟨he2901x22, (List.forall_mem_cons.mpr ⟨he2901x23, (List.forall_mem_cons.mpr ⟨he2901x86, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_394 : Slab 2901 3100 12 4 2 268 394 60480000000000000 :=
  slab_of (h:=((5466230,1551209,701437,1554619),50000)) (D:=80) (s:=e2901x25) (ss:=[e2901x26, e2901x27, e2901x28, e2901x29, e2901x30, e2901x31, e2901x87])
    (a':=268) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x25, (List.forall_mem_cons.mpr ⟨he2901x26, (List.forall_mem_cons.mpr ⟨he2901x27, (List.forall_mem_cons.mpr ⟨he2901x28, (List.forall_mem_cons.mpr ⟨he2901x29, (List.forall_mem_cons.mpr ⟨he2901x30, (List.forall_mem_cons.mpr ⟨he2901x31, (List.forall_mem_cons.mpr ⟨he2901x87, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2901_12_4_535 : Slab 2901 3100 12 4 2 395 535 60480000000000000 :=
  slab_of (h:=((5557277,1581558,701437,1584968),50000)) (D:=80) (s:=e2901x88) (ss:=[e2901x33, e2901x34, e2901x35, e2901x89, e2901x90, e2901x91, e2901x92])
    (a':=395) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2901x88, (List.forall_mem_cons.mpr ⟨he2901x33, (List.forall_mem_cons.mpr ⟨he2901x34, (List.forall_mem_cons.mpr ⟨he2901x35, (List.forall_mem_cons.mpr ⟨he2901x89, (List.forall_mem_cons.mpr ⟨he2901x90, (List.forall_mem_cons.mpr ⟨he2901x91, (List.forall_mem_cons.mpr ⟨he2901x92, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2901_12_4 : Slab 2901 3100 12 4 2 1 535 60480000000000000 :=
  (Slab.join band2901_12_4_35 (Slab.join band2901_12_4_77 (Slab.join band2901_12_4_145 (Slab.join band2901_12_4_267 (Slab.join band2901_12_4_394 band2901_12_4_535)))))

end Koala7049.Lift
