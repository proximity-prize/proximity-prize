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
import ProximityPrize.SubmissionLower.Main7049G14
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
private def e2341x0 : Device := ⟨⟨111,152,44,44,20,24,561⟩,250000,20⟩
private theorem he2341x0 : proved 2341 2600 e2341x0 := paired (lo:=2341) (hi:=2600) dat111_152_44_20 sav152_44_20_20_250000 sav152_44_20_24_561 (by decide +kernel)
private def e2341x1 : Device := ⟨⟨52,71,21,21,10,1,123⟩,107,2⟩
private theorem he2341x1 : proved 2341 2600 e2341x1 := paired (lo:=2341) (hi:=2600) dat52_71_21_10 sav71_21_10_2_107 sav71_21_10_1_123 (by decide +kernel)
private def e2341x2 : Device := ⟨⟨55,75,23,23,11,2,130⟩,107,2⟩
private theorem he2341x2 : proved 2341 2600 e2341x2 := paired (lo:=2341) (hi:=2600) dat55_75_23_11 sav75_23_11_2_107 sav75_23_11_2_130 (by decide +kernel)
private def e2341x3 : Device := ⟨⟨59,80,25,25,12,3,134⟩,107,2⟩
private theorem he2341x3 : proved 2341 2600 e2341x3 := paired (lo:=2341) (hi:=2600) dat59_80_25_12 sav80_25_12_2_107 sav80_25_12_3_134 (by decide +kernel)
private def e2341x4 : Device := ⟨⟨64,87,27,27,13,4,132⟩,107,2⟩
private theorem he2341x4 : proved 2341 2600 e2341x4 := paired (lo:=2341) (hi:=2600) dat64_87_27_13 sav87_27_13_2_107 sav87_27_13_4_132 (by decide +kernel)
private def e2341x5 : Device := ⟨⟨69,94,29,29,14,5,132⟩,107,2⟩
private theorem he2341x5 : proved 2341 2600 e2341x5 := paired (lo:=2341) (hi:=2600) dat69_94_29_14 sav94_29_14_2_107 sav94_29_14_5_132 (by decide +kernel)
private def e2341x6 : Device := ⟨⟨75,102,32,32,15,6,127⟩,107,2⟩
private theorem he2341x6 : proved 2341 2600 e2341x6 := paired (lo:=2341) (hi:=2600) dat75_102_32_15 sav102_32_15_2_107 sav102_32_15_6_127 (by decide +kernel)
private def e2341x7 : Device := ⟨⟨81,110,36,36,17,8,140⟩,107,2⟩
private theorem he2341x7 : proved 2341 2600 e2341x7 := paired (lo:=2341) (hi:=2600) dat81_110_36_17 sav110_36_17_2_107 sav110_36_17_8_140 (by decide +kernel)
private def e2341x8 : Device := ⟨⟨119,163,47,47,21,26,448⟩,250000,21⟩
private theorem he2341x8 : proved 2341 2600 e2341x8 := paired (lo:=2341) (hi:=2600) dat119_163_47_21 sav163_47_21_21_250000 sav163_47_21_26_448 (by decide +kernel)
private def e2341x9 : Device := ⟨⟨41,56,17,17,8,0,102⟩,147,1⟩
private theorem he2341x9 : proved 2341 2600 e2341x9 := paired (lo:=2341) (hi:=2600) dat41_56_17_8 sav56_17_8_1_147 sav56_17_8_0_102 (by decide +kernel)
private def e2341x10 : Device := ⟨⟨44,60,18,18,8,1,129⟩,147,1⟩
private theorem he2341x10 : proved 2341 2600 e2341x10 := paired (lo:=2341) (hi:=2600) dat44_60_18_8 sav60_18_8_1_147 sav60_18_8_1_129 (by decide +kernel)
private def e2341x11 : Device := ⟨⟨49,67,20,20,9,2,114⟩,147,1⟩
private theorem he2341x11 : proved 2341 2600 e2341x11 := paired (lo:=2341) (hi:=2600) dat49_67_20_9 sav67_20_9_1_147 sav67_20_9_2_114 (by decide +kernel)
private def e2341x12 : Device := ⟨⟨53,72,22,22,10,3,108⟩,147,1⟩
private theorem he2341x12 : proved 2341 2600 e2341x12 := paired (lo:=2341) (hi:=2600) dat53_72_22_10 sav72_22_10_1_147 sav72_22_10_3_108 (by decide +kernel)
private def e2341x13 : Device := ⟨⟨60,82,25,25,11,5,110⟩,147,1⟩
private theorem he2341x13 : proved 2341 2600 e2341x13 := paired (lo:=2341) (hi:=2600) dat60_82_25_11 sav82_25_11_1_147 sav82_25_11_5_110 (by decide +kernel)
private def e2341x14 : Device := ⟨⟨69,94,29,29,13,8,112⟩,221,2⟩
private theorem he2341x14 : proved 2341 2600 e2341x14 := paired (lo:=2341) (hi:=2600) dat69_94_29_13 sav94_29_13_2_221 sav94_29_13_8_112 (by decide +kernel)
private def e2341x15 : Device := ⟨⟨81,110,35,35,16,12,112⟩,221,2⟩
private theorem he2341x15 : proved 2341 2600 e2341x15 := paired (lo:=2341) (hi:=2600) dat81_110_35_16 sav110_35_16_2_221 sav110_35_16_12_112 (by decide +kernel)
private def e2341x16 : Device := ⟨⟨124,170,49,49,22,27,408⟩,95246,22⟩
private theorem he2341x16 : proved 2341 2600 e2341x16 := paired (lo:=2341) (hi:=2600) dat124_170_49_22 sav170_49_22_22_95246 sav170_49_22_27_408 (by decide +kernel)
private def e2341x17 : Device := ⟨⟨36,49,14,14,7,0,172⟩,143,0⟩
private theorem he2341x17 : proved 2341 2600 e2341x17 := paired (lo:=2341) (hi:=2600) dat36_49_14_7 sav49_14_7_0_143 sav49_14_7_0_172 (by decide +kernel)
private def e2341x18 : Device := ⟨⟨38,52,15,15,7,0,100⟩,143,0⟩
private theorem he2341x18 : proved 2341 2600 e2341x18 := paired (lo:=2341) (hi:=2600) dat38_52_15_7 sav52_15_7_0_143 sav52_15_7_0_100 (by decide +kernel)
private def e2341x19 : Device := ⟨⟨41,56,17,17,8,1,104⟩,143,0⟩
private theorem he2341x19 : proved 2341 2600 e2341x19 := paired (lo:=2341) (hi:=2600) dat41_56_17_8 sav56_17_8_0_143 sav56_17_8_1_104 (by decide +kernel)
private def e2341x20 : Device := ⟨⟨46,63,19,19,9,2,93⟩,143,0⟩
private theorem he2341x20 : proved 2341 2600 e2341x20 := paired (lo:=2341) (hi:=2600) dat46_63_19_9 sav63_19_9_0_143 sav63_19_9_2_93 (by decide +kernel)
private def e2341x21 : Device := ⟨⟨53,72,22,22,10,4,96⟩,143,0⟩
private theorem he2341x21 : proved 2341 2600 e2341x21 := paired (lo:=2341) (hi:=2600) dat53_72_22_10 sav72_22_10_0_143 sav72_22_10_4_96 (by decide +kernel)
private def e2341x22 : Device := ⟨⟨64,87,27,27,12,8,97⟩,287,1⟩
private theorem he2341x22 : proved 2341 2600 e2341x22 := paired (lo:=2341) (hi:=2600) dat64_87_27_12 sav87_27_12_1_287 sav87_27_12_8_97 (by decide +kernel)
private def e2341x23 : Device := ⟨⟨81,110,35,35,16,16,109⟩,287,1⟩
private theorem he2341x23 : proved 2341 2600 e2341x23 := paired (lo:=2341) (hi:=2600) dat81_110_35_16 sav110_35_16_1_287 sav110_35_16_16_109 (by decide +kernel)
private def e2341x24 : Device := ⟨⟨127,174,51,51,23,28,385⟩,35356,23⟩
private theorem he2341x24 : proved 2341 2600 e2341x24 := paired (lo:=2341) (hi:=2600) dat127_174_51_23 sav174_51_23_23_35356 sav174_51_23_28_385 (by decide +kernel)
private def e2341x25 : Device := ⟨⟨35,48,13,13,6,0,228⟩,237,0⟩
private theorem he2341x25 : proved 2341 2600 e2341x25 := paired (lo:=2341) (hi:=2600) dat35_48_13_6 sav48_13_6_0_237 sav48_13_6_0_228 (by decide +kernel)
private def e2341x26 : Device := ⟨⟨36,49,14,14,6,0,118⟩,237,0⟩
private theorem he2341x26 : proved 2341 2600 e2341x26 := paired (lo:=2341) (hi:=2600) dat36_49_14_6 sav49_14_6_0_237 sav49_14_6_0_118 (by decide +kernel)
private def e2341x27 : Device := ⟨⟨39,53,16,16,7,1,112⟩,237,0⟩
private theorem he2341x27 : proved 2341 2600 e2341x27 := paired (lo:=2341) (hi:=2600) dat39_53_16_7 sav53_16_7_0_237 sav53_16_7_1_112 (by decide +kernel)
private def e2341x28 : Device := ⟨⟨44,60,18,18,8,2,89⟩,237,0⟩
private theorem he2341x28 : proved 2341 2600 e2341x28 := paired (lo:=2341) (hi:=2600) dat44_60_18_8 sav60_18_8_0_237 sav60_18_8_2_89 (by decide +kernel)
private def e2341x29 : Device := ⟨⟨52,71,22,22,10,5,92⟩,237,0⟩
private theorem he2341x29 : proved 2341 2600 e2341x29 := paired (lo:=2341) (hi:=2600) dat52_71_22_10 sav71_22_10_0_237 sav71_22_10_5_92 (by decide +kernel)
private def e2341x30 : Device := ⟨⟨64,87,27,27,12,9,90⟩,237,0⟩
private theorem he2341x30 : proved 2341 2600 e2341x30 := paired (lo:=2341) (hi:=2600) dat64_87_27_12 sav87_27_12_0_237 sav87_27_12_9_90 (by decide +kernel)
private def e2341x31 : Device := ⟨⟨81,110,35,35,16,17,99⟩,475,1⟩
private theorem he2341x31 : proved 2341 2600 e2341x31 := paired (lo:=2341) (hi:=2600) dat81_110_35_16 sav110_35_16_1_475 sav110_35_16_17_99 (by decide +kernel)
private def e2341x32 : Device := ⟨⟨128,175,51,51,23,28,391⟩,13210,23⟩
private theorem he2341x32 : proved 2341 2600 e2341x32 := paired (lo:=2341) (hi:=2600) dat128_175_51_23 sav175_51_23_23_13210 sav175_51_23_28_391 (by decide +kernel)
private def e2341x33 : Device := ⟨⟨114,156,45,45,20,25,512⟩,250000,20⟩
private theorem he2341x33 : proved 2341 2600 e2341x33 := paired (lo:=2341) (hi:=2600) dat114_156_45_20 sav156_45_20_20_250000 sav156_45_20_25_512 (by decide +kernel)
private def e2341x34 : Device := ⟨⟨60,82,25,25,12,3,129⟩,107,2⟩
private theorem he2341x34 : proved 2341 2600 e2341x34 := paired (lo:=2341) (hi:=2600) dat60_82_25_12 sav82_25_12_2_107 sav82_25_12_3_129 (by decide +kernel)
private def e2341x35 : Device := ⟨⟨124,170,49,49,22,27,408⟩,92720,22⟩
private theorem he2341x35 : proved 2341 2600 e2341x35 := paired (lo:=2341) (hi:=2600) dat124_170_49_22 sav170_49_22_22_92720 sav170_49_22_27_408 (by decide +kernel)
private def e2341x36 : Device := ⟨⟨65,89,27,27,12,8,95⟩,287,1⟩
private theorem he2341x36 : proved 2341 2600 e2341x36 := paired (lo:=2341) (hi:=2600) dat65_89_27_12 sav89_27_12_1_287 sav89_27_12_8_95 (by decide +kernel)
private def e2341x37 : Device := ⟨⟨127,174,51,51,23,28,385⟩,34769,23⟩
private theorem he2341x37 : proved 2341 2600 e2341x37 := paired (lo:=2341) (hi:=2600) dat127_174_51_23 sav174_51_23_23_34769 sav174_51_23_28_385 (by decide +kernel)
private def e2341x38 : Device := ⟨⟨53,72,22,22,10,5,90⟩,237,0⟩
private theorem he2341x38 : proved 2341 2600 e2341x38 := paired (lo:=2341) (hi:=2600) dat53_72_22_10 sav72_22_10_0_237 sav72_22_10_5_90 (by decide +kernel)
private def e2341x39 : Device := ⟨⟨128,175,51,51,23,28,391⟩,13068,23⟩
private theorem he2341x39 : proved 2341 2600 e2341x39 := paired (lo:=2341) (hi:=2600) dat128_175_51_23 sav175_51_23_23_13068 sav175_51_23_28_391 (by decide +kernel)
private def e2341x40 : Device := ⟨⟨116,159,46,46,20,26,480⟩,250000,20⟩
private theorem he2341x40 : proved 2341 2600 e2341x40 := paired (lo:=2341) (hi:=2600) dat116_159_46_20 sav159_46_20_20_250000 sav159_46_20_26_480 (by decide +kernel)
private def e2341x41 : Device := ⟨⟨52,71,21,21,9,1,126⟩,107,2⟩
private theorem he2341x41 : proved 2341 2600 e2341x41 := paired (lo:=2341) (hi:=2600) dat52_71_21_9 sav71_21_9_2_107 sav71_21_9_1_126 (by decide +kernel)
private def e2341x42 : Device := ⟨⟨55,75,23,23,10,2,132⟩,107,2⟩
private theorem he2341x42 : proved 2341 2600 e2341x42 := paired (lo:=2341) (hi:=2600) dat55_75_23_10 sav75_23_10_2_107 sav75_23_10_2_132 (by decide +kernel)
private def e2341x43 : Device := ⟨⟨59,80,25,25,11,3,136⟩,107,2⟩
private theorem he2341x43 : proved 2341 2600 e2341x43 := paired (lo:=2341) (hi:=2600) dat59_80_25_11 sav80_25_11_2_107 sav80_25_11_3_136 (by decide +kernel)
private def e2341x44 : Device := ⟨⟨63,86,27,27,12,4,135⟩,107,2⟩
private theorem he2341x44 : proved 2341 2600 e2341x44 := paired (lo:=2341) (hi:=2600) dat63_86_27_12 sav86_27_12_2_107 sav86_27_12_4_135 (by decide +kernel)
private def e2341x45 : Device := ⟨⟨67,91,29,29,13,4,114⟩,107,2⟩
private theorem he2341x45 : proved 2341 2600 e2341x45 := paired (lo:=2341) (hi:=2600) dat67_91_29_13 sav91_29_13_2_107 sav91_29_13_4_114 (by decide +kernel)
private def e2341x46 : Device := ⟨⟨72,98,31,31,14,5,117⟩,107,2⟩
private theorem he2341x46 : proved 2341 2600 e2341x46 := paired (lo:=2341) (hi:=2600) dat72_98_31_14 sav98_31_14_2_107 sav98_31_14_5_117 (by decide +kernel)
private def e2341x47 : Device := ⟨⟨81,110,35,35,16,7,126⟩,107,2⟩
private theorem he2341x47 : proved 2341 2600 e2341x47 := paired (lo:=2341) (hi:=2600) dat81_110_35_16 sav110_35_16_2_107 sav110_35_16_7_126 (by decide +kernel)
private def e2341x48 : Device := ⟨⟨121,166,48,48,21,27,427⟩,250000,21⟩
private theorem he2341x48 : proved 2341 2600 e2341x48 := paired (lo:=2341) (hi:=2600) dat121_166_48_21 sav166_48_21_21_250000 sav166_48_21_27_427 (by decide +kernel)
private def e2341x49 : Device := ⟨⟨127,174,51,51,22,29,385⟩,91495,22⟩
private theorem he2341x49 : proved 2341 2600 e2341x49 := paired (lo:=2341) (hi:=2600) dat127_174_51_22 sav174_51_22_22_91495 sav174_51_22_29_385 (by decide +kernel)
private def e2341x50 : Device := ⟨⟨36,49,14,14,6,0,175⟩,143,0⟩
private theorem he2341x50 : proved 2341 2600 e2341x50 := paired (lo:=2341) (hi:=2600) dat36_49_14_6 sav49_14_6_0_143 sav49_14_6_0_175 (by decide +kernel)
private def e2341x51 : Device := ⟨⟨38,52,15,15,6,0,109⟩,143,0⟩
private theorem he2341x51 : proved 2341 2600 e2341x51 := paired (lo:=2341) (hi:=2600) dat38_52_15_6 sav52_15_6_0_143 sav52_15_6_0_109 (by decide +kernel)
private def e2341x52 : Device := ⟨⟨41,56,17,17,7,1,111⟩,143,0⟩
private theorem he2341x52 : proved 2341 2600 e2341x52 := paired (lo:=2341) (hi:=2600) dat41_56_17_7 sav56_17_7_0_143 sav56_17_7_1_111 (by decide +kernel)
private def e2341x53 : Device := ⟨⟨47,64,19,19,8,2,94⟩,143,0⟩
private theorem he2341x53 : proved 2341 2600 e2341x53 := paired (lo:=2341) (hi:=2600) dat47_64_19_8 sav64_19_8_0_143 sav64_19_8_2_94 (by decide +kernel)
private def e2341x54 : Device := ⟨⟨55,75,23,23,10,5,103⟩,287,1⟩
private theorem he2341x54 : proved 2341 2600 e2341x54 := paired (lo:=2341) (hi:=2600) dat55_75_23_10 sav75_23_10_1_287 sav75_23_10_5_103 (by decide +kernel)
private def e2341x55 : Device := ⟨⟨127,174,51,51,22,29,388⟩,34481,22⟩
private theorem he2341x55 : proved 2341 2600 e2341x55 := paired (lo:=2341) (hi:=2600) dat127_174_51_22 sav174_51_22_22_34481 sav174_51_22_29_388 (by decide +kernel)
private def e2341x56 : Device := ⟨⟨51,70,21,21,9,4,86⟩,237,0⟩
private theorem he2341x56 : proved 2341 2600 e2341x56 := paired (lo:=2341) (hi:=2600) dat51_70_21_9 sav70_21_9_0_237 sav70_21_9_4_86 (by decide +kernel)
private def e2341x57 : Device := ⟨⟨129,177,52,52,23,29,382⟩,12998,23⟩
private theorem he2341x57 : proved 2341 2600 e2341x57 := paired (lo:=2341) (hi:=2600) dat129_177_52_23 sav177_52_23_23_12998 sav177_52_23_29_382 (by decide +kernel)

private theorem band2341_6_2_35 : Slab 2341 2600 6 2 1 1 35 24870000000000000 :=
  slab_of (h:=((8044179,2302344,1054119,2307954),50000)) (D:=20) (s:=e2341x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x0, (by simp)⟩) (by decide +kernel)

private theorem band2341_6_2_73 : Slab 2341 2600 6 2 1 36 73 24870000000000000 :=
  slab_of (h:=((6862464,1958208,881664,1962688),50000)) (D:=20) (s:=e2341x1) (ss:=[e2341x2, e2341x3, e2341x4, e2341x5, e2341x6, e2341x7, e2341x8])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x1, (List.forall_mem_cons.mpr ⟨he2341x2, (List.forall_mem_cons.mpr ⟨he2341x3, (List.forall_mem_cons.mpr ⟨he2341x4, (List.forall_mem_cons.mpr ⟨he2341x5, (List.forall_mem_cons.mpr ⟨he2341x6, (List.forall_mem_cons.mpr ⟨he2341x7, (List.forall_mem_cons.mpr ⟨he2341x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_6_2_143 : Slab 2341 2600 6 2 1 74 143 24870000000000000 :=
  slab_of (h:=((6503928,1855992,839256,1860072),50000)) (D:=20) (s:=e2341x9) (ss:=[e2341x10, e2341x11, e2341x12, e2341x13, e2341x14, e2341x15, e2341x16])
    (a':=74) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x9, (List.forall_mem_cons.mpr ⟨he2341x10, (List.forall_mem_cons.mpr ⟨he2341x11, (List.forall_mem_cons.mpr ⟨he2341x12, (List.forall_mem_cons.mpr ⟨he2341x13, (List.forall_mem_cons.mpr ⟨he2341x14, (List.forall_mem_cons.mpr ⟨he2341x15, (List.forall_mem_cons.mpr ⟨he2341x16, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_6_2_237 : Slab 2341 2600 6 2 1 144 237 24870000000000000 :=
  slab_of (h:=((6274345,1819895,826210,1823745),50000)) (D:=20) (s:=e2341x17) (ss:=[e2341x18, e2341x19, e2341x20, e2341x21, e2341x22, e2341x23, e2341x24])
    (a':=144) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x17, (List.forall_mem_cons.mpr ⟨he2341x18, (List.forall_mem_cons.mpr ⟨he2341x19, (List.forall_mem_cons.mpr ⟨he2341x20, (List.forall_mem_cons.mpr ⟨he2341x21, (List.forall_mem_cons.mpr ⟨he2341x22, (List.forall_mem_cons.mpr ⟨he2341x23, (List.forall_mem_cons.mpr ⟨he2341x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_6_2_385 : Slab 2341 2600 6 2 1 238 385 24870000000000000 :=
  slab_of (h:=((6406926,1848257,839086,1852167),50000)) (D:=20) (s:=e2341x25) (ss:=[e2341x26, e2341x27, e2341x28, e2341x29, e2341x30, e2341x31, e2341x32])
    (a':=238) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x25, (List.forall_mem_cons.mpr ⟨he2341x26, (List.forall_mem_cons.mpr ⟨he2341x27, (List.forall_mem_cons.mpr ⟨he2341x28, (List.forall_mem_cons.mpr ⟨he2341x29, (List.forall_mem_cons.mpr ⟨he2341x30, (List.forall_mem_cons.mpr ⟨he2341x31, (List.forall_mem_cons.mpr ⟨he2341x32, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2341_6_2 : Slab 2341 2600 6 2 1 1 385 24870000000000000 :=
  (Slab.join band2341_6_2_35 (Slab.join band2341_6_2_73 (Slab.join band2341_6_2_143 (Slab.join band2341_6_2_237 band2341_6_2_385))))

private theorem band2341_8_2_35 : Slab 2341 2600 8 2 1 1 35 29130000000000000 :=
  slab_of (h:=((7706112,2146816,962048,2151936),50000)) (D:=28) (s:=e2341x33) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x33, (by simp)⟩) (by decide +kernel)

private theorem band2341_8_2_73 : Slab 2341 2600 8 2 1 36 73 29130000000000000 :=
  slab_of (h:=((7021952,1958208,881664,1962688),50000)) (D:=28) (s:=e2341x1) (ss:=[e2341x2, e2341x34, e2341x4, e2341x5, e2341x6, e2341x7, e2341x8])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x1, (List.forall_mem_cons.mpr ⟨he2341x2, (List.forall_mem_cons.mpr ⟨he2341x34, (List.forall_mem_cons.mpr ⟨he2341x4, (List.forall_mem_cons.mpr ⟨he2341x5, (List.forall_mem_cons.mpr ⟨he2341x6, (List.forall_mem_cons.mpr ⟨he2341x7, (List.forall_mem_cons.mpr ⟨he2341x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_8_2_143 : Slab 2341 2600 8 2 1 74 143 29130000000000000 :=
  slab_of (h:=((6649176,1855992,839256,1860072),50000)) (D:=28) (s:=e2341x9) (ss:=[e2341x10, e2341x11, e2341x12, e2341x13, e2341x14, e2341x15, e2341x35])
    (a':=74) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x9, (List.forall_mem_cons.mpr ⟨he2341x10, (List.forall_mem_cons.mpr ⟨he2341x11, (List.forall_mem_cons.mpr ⟨he2341x12, (List.forall_mem_cons.mpr ⟨he2341x13, (List.forall_mem_cons.mpr ⟨he2341x14, (List.forall_mem_cons.mpr ⟨he2341x15, (List.forall_mem_cons.mpr ⟨he2341x35, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_8_2_237 : Slab 2341 2600 8 2 1 144 237 29130000000000000 :=
  slab_of (h:=((6411405,1819895,826210,1823745),50000)) (D:=28) (s:=e2341x17) (ss:=[e2341x18, e2341x19, e2341x20, e2341x21, e2341x36, e2341x23, e2341x37])
    (a':=144) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x17, (List.forall_mem_cons.mpr ⟨he2341x18, (List.forall_mem_cons.mpr ⟨he2341x19, (List.forall_mem_cons.mpr ⟨he2341x20, (List.forall_mem_cons.mpr ⟨he2341x21, (List.forall_mem_cons.mpr ⟨he2341x36, (List.forall_mem_cons.mpr ⟨he2341x23, (List.forall_mem_cons.mpr ⟨he2341x37, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_8_2_385 : Slab 2341 2600 8 2 1 238 385 29130000000000000 :=
  slab_of (h:=((6546122,1848257,839086,1852167),50000)) (D:=28) (s:=e2341x25) (ss:=[e2341x26, e2341x27, e2341x28, e2341x38, e2341x30, e2341x31, e2341x39])
    (a':=238) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x25, (List.forall_mem_cons.mpr ⟨he2341x26, (List.forall_mem_cons.mpr ⟨he2341x27, (List.forall_mem_cons.mpr ⟨he2341x28, (List.forall_mem_cons.mpr ⟨he2341x38, (List.forall_mem_cons.mpr ⟨he2341x30, (List.forall_mem_cons.mpr ⟨he2341x31, (List.forall_mem_cons.mpr ⟨he2341x39, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2341_8_2 : Slab 2341 2600 8 2 1 1 385 29130000000000000 :=
  (Slab.join band2341_8_2_35 (Slab.join band2341_8_2_73 (Slab.join band2341_8_2_143 (Slab.join band2341_8_2_237 band2341_8_2_385))))

private theorem band2341_9_3_35 : Slab 2341 2600 9 3 1 1 35 43020000000000000 :=
  slab_of (h:=((7438080,2140800,901920,2145600),50000)) (D:=45) (s:=e2341x40) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x40, (by simp)⟩) (by decide +kernel)

private theorem band2341_9_3_73 : Slab 2341 2600 9 3 1 36 73 43020000000000000 :=
  slab_of (h:=((6882813,1980426,840336,1984696),50000)) (D:=45) (s:=e2341x41) (ss:=[e2341x42, e2341x43, e2341x44, e2341x45, e2341x46, e2341x47, e2341x48])
    (a':=36) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x41, (List.forall_mem_cons.mpr ⟨he2341x42, (List.forall_mem_cons.mpr ⟨he2341x43, (List.forall_mem_cons.mpr ⟨he2341x44, (List.forall_mem_cons.mpr ⟨he2341x45, (List.forall_mem_cons.mpr ⟨he2341x46, (List.forall_mem_cons.mpr ⟨he2341x47, (List.forall_mem_cons.mpr ⟨he2341x48, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_9_3_143 : Slab 2341 2600 9 3 1 74 143 43020000000000000 :=
  slab_of (h:=((6479935,1888425,791945,1892275),50000)) (D:=45) (s:=e2341x9) (ss:=[e2341x10, e2341x11, e2341x12, e2341x13, e2341x14, e2341x15, e2341x49])
    (a':=74) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x9, (List.forall_mem_cons.mpr ⟨he2341x10, (List.forall_mem_cons.mpr ⟨he2341x11, (List.forall_mem_cons.mpr ⟨he2341x12, (List.forall_mem_cons.mpr ⟨he2341x13, (List.forall_mem_cons.mpr ⟨he2341x14, (List.forall_mem_cons.mpr ⟨he2341x15, (List.forall_mem_cons.mpr ⟨he2341x49, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_9_3_237 : Slab 2341 2600 9 3 1 144 237 43020000000000000 :=
  slab_of (h:=((6530428,1903140,798116,1907020),50000)) (D:=45) (s:=e2341x50) (ss:=[e2341x51, e2341x52, e2341x53, e2341x54, e2341x36, e2341x23, e2341x55])
    (a':=144) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x50, (List.forall_mem_cons.mpr ⟨he2341x51, (List.forall_mem_cons.mpr ⟨he2341x52, (List.forall_mem_cons.mpr ⟨he2341x53, (List.forall_mem_cons.mpr ⟨he2341x54, (List.forall_mem_cons.mpr ⟨he2341x36, (List.forall_mem_cons.mpr ⟨he2341x23, (List.forall_mem_cons.mpr ⟨he2341x55, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2341_9_3_385 : Slab 2341 2600 9 3 1 238 385 43020000000000000 :=
  slab_of (h:=((6531436,1907708,819772,1911528),50000)) (D:=45) (s:=e2341x25) (ss:=[e2341x26, e2341x27, e2341x28, e2341x56, e2341x30, e2341x31, e2341x57])
    (a':=238) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2341x25, (List.forall_mem_cons.mpr ⟨he2341x26, (List.forall_mem_cons.mpr ⟨he2341x27, (List.forall_mem_cons.mpr ⟨he2341x28, (List.forall_mem_cons.mpr ⟨he2341x56, (List.forall_mem_cons.mpr ⟨he2341x30, (List.forall_mem_cons.mpr ⟨he2341x31, (List.forall_mem_cons.mpr ⟨he2341x57, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2341_9_3 : Slab 2341 2600 9 3 1 1 385 43020000000000000 :=
  (Slab.join band2341_9_3_35 (Slab.join band2341_9_3_73 (Slab.join band2341_9_3_143 (Slab.join band2341_9_3_237 band2341_9_3_385))))

end Koala7049.Lift
