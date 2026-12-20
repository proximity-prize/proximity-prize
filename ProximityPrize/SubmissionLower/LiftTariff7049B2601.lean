import ProximityPrize.SubmissionLower.Slab7049
import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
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
private def e2601x0 : Device := ⟨⟨105,144,41,41,18,23,516⟩,250000,18⟩
private theorem he2601x0 : proved 2601 2750 e2601x0 := paired (lo:=2601) (hi:=2750) dat105_144_41_18 sav144_41_18_18_250000 sav144_41_18_23_516 (by decide +kernel)
private def e2601x1 : Device := ⟨⟨47,64,19,19,9,1,107⟩,122,2⟩
private theorem he2601x1 : proved 2601 2750 e2601x1 := paired (lo:=2601) (hi:=2750) dat47_64_19_9 sav64_19_9_2_122 sav64_19_9_1_107 (by decide +kernel)
private def e2601x2 : Device := ⟨⟨50,68,21,21,10,2,114⟩,122,2⟩
private theorem he2601x2 : proved 2601 2750 e2601x2 := paired (lo:=2601) (hi:=2750) dat50_68_21_10 sav68_21_10_2_122 sav68_21_10_2_114 (by decide +kernel)
private def e2601x3 : Device := ⟨⟨55,75,23,23,11,3,110⟩,122,2⟩
private theorem he2601x3 : proved 2601 2750 e2601x3 := paired (lo:=2601) (hi:=2750) dat55_75_23_11 sav75_23_11_2_122 sav75_23_11_3_110 (by decide +kernel)
private def e2601x4 : Device := ⟨⟨60,82,25,25,12,4,108⟩,122,2⟩
private theorem he2601x4 : proved 2601 2750 e2601x4 := paired (lo:=2601) (hi:=2750) dat60_82_25_12 sav82_25_12_2_122 sav82_25_12_4_108 (by decide +kernel)
private def e2601x5 : Device := ⟨⟨66,90,28,28,13,6,118⟩,122,2⟩
private theorem he2601x5 : proved 2601 2750 e2601x5 := paired (lo:=2601) (hi:=2750) dat66_90_28_13 sav90_28_13_2_122 sav90_28_13_6_118 (by decide +kernel)
private def e2601x6 : Device := ⟨⟨72,98,31,31,14,7,113⟩,122,2⟩
private theorem he2601x6 : proved 2601 2750 e2601x6 := paired (lo:=2601) (hi:=2750) dat72_98_31_14 sav98_31_14_2_122 sav98_31_14_7_113 (by decide +kernel)
private def e2601x7 : Device := ⟨⟨81,110,35,35,16,9,118⟩,122,2⟩
private theorem he2601x7 : proved 2601 2750 e2601x7 := paired (lo:=2601) (hi:=2750) dat81_110_35_16 sav110_35_16_2_122 sav110_35_16_9_118 (by decide +kernel)
private def e2601x8 : Device := ⟨⟨115,158,45,45,20,25,399⟩,250000,20⟩
private theorem he2601x8 : proved 2601 2750 e2601x8 := paired (lo:=2601) (hi:=2750) dat115_158_45_20 sav158_45_20_20_250000 sav158_45_20_25_399 (by decide +kernel)
private def e2601x9 : Device := ⟨⟨37,50,15,15,7,0,100⟩,80,0⟩
private theorem he2601x9 : proved 2601 2750 e2601x9 := paired (lo:=2601) (hi:=2750) dat37_50_15_7 sav50_15_7_0_80 sav50_15_7_0_100 (by decide +kernel)
private def e2601x10 : Device := ⟨⟨41,56,16,16,7,1,123⟩,161,1⟩
private theorem he2601x10 : proved 2601 2750 e2601x10 := paired (lo:=2601) (hi:=2750) dat41_56_16_7 sav56_16_7_1_161 sav56_16_7_1_123 (by decide +kernel)
private def e2601x11 : Device := ⟨⟨44,60,18,18,8,2,114⟩,161,1⟩
private theorem he2601x11 : proved 2601 2750 e2601x11 := paired (lo:=2601) (hi:=2750) dat44_60_18_8 sav60_18_8_1_161 sav60_18_8_2_114 (by decide +kernel)
private def e2601x12 : Device := ⟨⟨49,67,20,20,9,3,99⟩,161,1⟩
private theorem he2601x12 : proved 2601 2750 e2601x12 := paired (lo:=2601) (hi:=2750) dat49_67_20_9 sav67_20_9_1_161 sav67_20_9_3_99 (by decide +kernel)
private def e2601x13 : Device := ⟨⟨57,78,24,24,11,5,91⟩,161,1⟩
private theorem he2601x13 : proved 2601 2750 e2601x13 := paired (lo:=2601) (hi:=2750) dat57_78_24_11 sav78_24_11_1_161 sav78_24_11_5_91 (by decide +kernel)
private def e2601x14 : Device := ⟨⟨69,94,29,29,13,9,100⟩,242,2⟩
private theorem he2601x14 : proved 2601 2750 e2601x14 := paired (lo:=2601) (hi:=2750) dat69_94_29_13 sav94_29_13_2_242 sav94_29_13_9_100 (by decide +kernel)
private def e2601x15 : Device := ⟨⟨81,110,35,35,16,14,109⟩,242,2⟩
private theorem he2601x15 : proved 2601 2750 e2601x15 := paired (lo:=2601) (hi:=2750) dat81_110_35_16 sav110_35_16_2_242 sav110_35_16_14_109 (by decide +kernel)
private def e2601x16 : Device := ⟨⟨119,163,47,47,21,26,372⟩,86826,21⟩
private theorem he2601x16 : proved 2601 2750 e2601x16 := paired (lo:=2601) (hi:=2750) dat119_163_47_21 sav163_47_21_21_86826 sav163_47_21_26_372 (by decide +kernel)
private def e2601x17 : Device := ⟨⟨33,45,13,13,6,0,117⟩,148,0⟩
private theorem he2601x17 : proved 2601 2750 e2601x17 := paired (lo:=2601) (hi:=2750) dat33_45_13_6 sav45_13_6_0_148 sav45_13_6_0_117 (by decide +kernel)
private def e2601x18 : Device := ⟨⟨35,48,14,14,6,0,79⟩,148,0⟩
private theorem he2601x18 : proved 2601 2750 e2601x18 := paired (lo:=2601) (hi:=2750) dat35_48_14_6 sav48_14_6_0_148 sav48_14_6_0_79 (by decide +kernel)
private def e2601x19 : Device := ⟨⟨39,53,16,16,7,1,81⟩,148,0⟩
private theorem he2601x19 : proved 2601 2750 e2601x19 := paired (lo:=2601) (hi:=2750) dat39_53_16_7 sav53_16_7_0_148 sav53_16_7_1_81 (by decide +kernel)
private def e2601x20 : Device := ⟨⟨44,60,18,18,8,2,75⟩,148,0⟩
private theorem he2601x20 : proved 2601 2750 e2601x20 := paired (lo:=2601) (hi:=2750) dat44_60_18_8 sav60_18_8_0_148 sav60_18_8_2_75 (by decide +kernel)
private def e2601x21 : Device := ⟨⟨52,71,22,22,10,5,87⟩,148,0⟩
private theorem he2601x21 : proved 2601 2750 e2601x21 := paired (lo:=2601) (hi:=2750) dat52_71_22_10 sav71_22_10_0_148 sav71_22_10_5_87 (by decide +kernel)
private def e2601x22 : Device := ⟨⟨65,89,27,27,12,9,87⟩,297,1⟩
private theorem he2601x22 : proved 2601 2750 e2601x22 := paired (lo:=2601) (hi:=2750) dat65_89_27_12 sav89_27_12_1_297 sav89_27_12_9_87 (by decide +kernel)
private def e2601x23 : Device := ⟨⟨81,110,35,35,16,17,101⟩,297,1⟩
private theorem he2601x23 : proved 2601 2750 e2601x23 := paired (lo:=2601) (hi:=2750) dat81_110_35_16 sav110_35_16_1_297 sav110_35_16_17_101 (by decide +kernel)
private def e2601x24 : Device := ⟨⟨122,167,48,48,21,27,362⟩,30077,21⟩
private theorem he2601x24 : proved 2601 2750 e2601x24 := paired (lo:=2601) (hi:=2750) dat122_167_48_21 sav167_48_21_21_30077 sav167_48_21_27_362 (by decide +kernel)
private def e2601x25 : Device := ⟨⟨31,42,12,12,6,0,196⟩,255,0⟩
private theorem he2601x25 : proved 2601 2750 e2601x25 := paired (lo:=2601) (hi:=2750) dat31_42_12_6 sav42_12_6_0_255 sav42_12_6_0_196 (by decide +kernel)
private def e2601x26 : Device := ⟨⟨33,45,13,13,6,0,88⟩,255,0⟩
private theorem he2601x26 : proved 2601 2750 e2601x26 := paired (lo:=2601) (hi:=2750) dat33_45_13_6 sav45_13_6_0_255 sav45_13_6_0_88 (by decide +kernel)
private def e2601x27 : Device := ⟨⟨36,49,14,14,6,1,113⟩,255,0⟩
private theorem he2601x27 : proved 2601 2750 e2601x27 := paired (lo:=2601) (hi:=2750) dat36_49_14_6 sav49_14_6_0_255 sav49_14_6_1_113 (by decide +kernel)
private def e2601x28 : Device := ⟨⟨41,56,16,16,7,2,87⟩,255,0⟩
private theorem he2601x28 : proved 2601 2750 e2601x28 := paired (lo:=2601) (hi:=2750) dat41_56_16_7 sav56_16_7_0_255 sav56_16_7_2_87 (by decide +kernel)
private def e2601x29 : Device := ⟨⟨49,67,20,20,9,5,85⟩,255,0⟩
private theorem he2601x29 : proved 2601 2750 e2601x29 := paired (lo:=2601) (hi:=2750) dat49_67_20_9 sav67_20_9_0_255 sav67_20_9_5_85 (by decide +kernel)
private def e2601x30 : Device := ⟨⟨63,86,26,26,12,11,92⟩,255,0⟩
private theorem he2601x30 : proved 2601 2750 e2601x30 := paired (lo:=2601) (hi:=2750) dat63_86_26_12 sav86_26_12_0_255 sav86_26_12_11_92 (by decide +kernel)
private def e2601x31 : Device := ⟨⟨81,110,35,35,16,18,92⟩,511,1⟩
private theorem he2601x31 : proved 2601 2750 e2601x31 := paired (lo:=2601) (hi:=2750) dat81_110_35_16 sav110_35_16_1_511 sav110_35_16_18_92 (by decide +kernel)
private def e2601x32 : Device := ⟨⟨122,167,48,48,21,27,371⟩,10481,21⟩
private theorem he2601x32 : proved 2601 2750 e2601x32 := paired (lo:=2601) (hi:=2750) dat122_167_48_21 sav167_48_21_21_10481 sav167_48_21_27_371 (by decide +kernel)
private def e2601x33 : Device := ⟨⟨108,148,42,42,18,24,477⟩,250000,18⟩
private theorem he2601x33 : proved 2601 2750 e2601x33 := paired (lo:=2601) (hi:=2750) dat108_148_42_18 sav148_42_18_18_250000 sav148_42_18_24_477 (by decide +kernel)
private def e2601x34 : Device := ⟨⟨47,64,19,19,8,1,111⟩,122,2⟩
private theorem he2601x34 : proved 2601 2750 e2601x34 := paired (lo:=2601) (hi:=2750) dat47_64_19_8 sav64_19_8_2_122 sav64_19_8_1_111 (by decide +kernel)
private def e2601x35 : Device := ⟨⟨50,68,21,21,9,2,117⟩,122,2⟩
private theorem he2601x35 : proved 2601 2750 e2601x35 := paired (lo:=2601) (hi:=2750) dat50_68_21_9 sav68_21_9_2_122 sav68_21_9_2_117 (by decide +kernel)
private def e2601x36 : Device := ⟨⟨55,75,23,23,10,3,111⟩,122,2⟩
private theorem he2601x36 : proved 2601 2750 e2601x36 := paired (lo:=2601) (hi:=2750) dat55_75_23_10 sav75_23_10_2_122 sav75_23_10_3_111 (by decide +kernel)
private def e2601x37 : Device := ⟨⟨60,82,25,25,11,4,109⟩,122,2⟩
private theorem he2601x37 : proved 2601 2750 e2601x37 := paired (lo:=2601) (hi:=2750) dat60_82_25_11 sav82_25_11_2_122 sav82_25_11_4_109 (by decide +kernel)
private def e2601x38 : Device := ⟨⟨64,87,27,27,12,5,110⟩,122,2⟩
private theorem he2601x38 : proved 2601 2750 e2601x38 := paired (lo:=2601) (hi:=2750) dat64_87_27_12 sav87_27_12_2_122 sav87_27_12_5_110 (by decide +kernel)
private def e2601x39 : Device := ⟨⟨118,162,46,46,20,26,382⟩,250000,20⟩
private theorem he2601x39 : proved 2601 2750 e2601x39 := paired (lo:=2601) (hi:=2750) dat118_162_46_20 sav162_46_20_20_250000 sav162_46_20_26_382 (by decide +kernel)
private def e2601x40 : Device := ⟨⟨38,52,15,15,6,0,100⟩,80,0⟩
private theorem he2601x40 : proved 2601 2750 e2601x40 := paired (lo:=2601) (hi:=2750) dat38_52_15_6 sav52_15_6_0_80 sav52_15_6_0_100 (by decide +kernel)
private def e2601x41 : Device := ⟨⟨41,56,17,17,7,1,106⟩,161,1⟩
private theorem he2601x41 : proved 2601 2750 e2601x41 := paired (lo:=2601) (hi:=2750) dat41_56_17_7 sav56_17_7_1_161 sav56_17_7_1_106 (by decide +kernel)
private def e2601x42 : Device := ⟨⟨46,63,19,19,8,2,94⟩,161,1⟩
private theorem he2601x42 : proved 2601 2750 e2601x42 := paired (lo:=2601) (hi:=2750) dat46_63_19_8 sav63_19_8_1_161 sav63_19_8_2_94 (by decide +kernel)
private def e2601x43 : Device := ⟨⟨52,71,21,21,9,3,86⟩,161,1⟩
private theorem he2601x43 : proved 2601 2750 e2601x43 := paired (lo:=2601) (hi:=2750) dat52_71_21_9 sav71_21_9_1_161 sav71_21_9_3_86 (by decide +kernel)
private def e2601x44 : Device := ⟨⟨60,82,25,25,11,6,96⟩,161,1⟩
private theorem he2601x44 : proved 2601 2750 e2601x44 := paired (lo:=2601) (hi:=2750) dat60_82_25_11 sav82_25_11_1_161 sav82_25_11_6_96 (by decide +kernel)
private def e2601x45 : Device := ⟨⟨119,163,47,47,20,27,375⟩,85714,20⟩
private theorem he2601x45 : proved 2601 2750 e2601x45 := paired (lo:=2601) (hi:=2750) dat119_163_47_20 sav163_47_20_20_85714 sav163_47_20_27_375 (by decide +kernel)
private def e2601x46 : Device := ⟨⟨33,45,13,13,5,0,141⟩,148,0⟩
private theorem he2601x46 : proved 2601 2750 e2601x46 := paired (lo:=2601) (hi:=2750) dat33_45_13_5 sav45_13_5_0_148 sav45_13_5_0_141 (by decide +kernel)
private def e2601x47 : Device := ⟨⟨36,49,14,14,5,0,96⟩,148,0⟩
private theorem he2601x47 : proved 2601 2750 e2601x47 := paired (lo:=2601) (hi:=2750) dat36_49_14_5 sav49_14_5_0_148 sav49_14_5_0_96 (by decide +kernel)
private def e2601x48 : Device := ⟨⟨39,53,16,16,6,1,95⟩,148,0⟩
private theorem he2601x48 : proved 2601 2750 e2601x48 := paired (lo:=2601) (hi:=2750) dat39_53_16_6 sav53_16_6_0_148 sav53_16_6_1_95 (by decide +kernel)
private def e2601x49 : Device := ⟨⟨44,60,18,18,7,2,82⟩,148,0⟩
private theorem he2601x49 : proved 2601 2750 e2601x49 := paired (lo:=2601) (hi:=2750) dat44_60_18_7 sav60_18_7_0_148 sav60_18_7_2_82 (by decide +kernel)
private def e2601x50 : Device := ⟨⟨53,72,22,22,9,5,89⟩,148,0⟩
private theorem he2601x50 : proved 2601 2750 e2601x50 := paired (lo:=2601) (hi:=2750) dat53_72_22_9 sav72_22_9_0_148 sav72_22_9_5_89 (by decide +kernel)
private def e2601x51 : Device := ⟨⟨66,90,27,27,11,10,98⟩,297,1⟩
private theorem he2601x51 : proved 2601 2750 e2601x51 := paired (lo:=2601) (hi:=2750) dat66_90_27_11 sav90_27_11_1_297 sav90_27_11_10_98 (by decide +kernel)
private def e2601x52 : Device := ⟨⟨81,110,35,35,15,16,97⟩,297,1⟩
private theorem he2601x52 : proved 2601 2750 e2601x52 := paired (lo:=2601) (hi:=2750) dat81_110_35_15 sav110_35_15_1_297 sav110_35_15_16_97 (by decide +kernel)
private def e2601x53 : Device := ⟨⟨124,170,49,49,21,28,354⟩,29844,21⟩
private theorem he2601x53 : proved 2601 2750 e2601x53 := paired (lo:=2601) (hi:=2750) dat124_170_49_21 sav170_49_21_21_29844 sav170_49_21_28_354 (by decide +kernel)
private def e2601x54 : Device := ⟨⟨31,42,12,12,5,0,206⟩,255,0⟩
private theorem he2601x54 : proved 2601 2750 e2601x54 := paired (lo:=2601) (hi:=2750) dat31_42_12_5 sav42_12_5_0_255 sav42_12_5_0_206 (by decide +kernel)
private def e2601x55 : Device := ⟨⟨33,45,13,13,5,0,101⟩,255,0⟩
private theorem he2601x55 : proved 2601 2750 e2601x55 := paired (lo:=2601) (hi:=2750) dat33_45_13_5 sav45_13_5_0_255 sav45_13_5_0_101 (by decide +kernel)
private def e2601x56 : Device := ⟨⟨37,50,15,15,6,1,93⟩,255,0⟩
private theorem he2601x56 : proved 2601 2750 e2601x56 := paired (lo:=2601) (hi:=2750) dat37_50_15_6 sav50_15_6_0_255 sav50_15_6_1_93 (by decide +kernel)
private def e2601x57 : Device := ⟨⟨42,57,17,17,7,2,75⟩,255,0⟩
private theorem he2601x57 : proved 2601 2750 e2601x57 := paired (lo:=2601) (hi:=2750) dat42_57_17_7 sav57_17_7_0_255 sav57_17_7_2_75 (by decide +kernel)
private def e2601x58 : Device := ⟨⟨50,68,21,21,9,5,78⟩,255,0⟩
private theorem he2601x58 : proved 2601 2750 e2601x58 := paired (lo:=2601) (hi:=2750) dat50_68_21_9 sav68_21_9_0_255 sav68_21_9_5_78 (by decide +kernel)
private def e2601x59 : Device := ⟨⟨64,87,27,27,12,11,88⟩,255,0⟩
private theorem he2601x59 : proved 2601 2750 e2601x59 := paired (lo:=2601) (hi:=2750) dat64_87_27_12 sav87_27_12_0_255 sav87_27_12_11_88 (by decide +kernel)
private def e2601x60 : Device := ⟨⟨124,170,49,49,21,28,362⟩,10430,21⟩
private theorem he2601x60 : proved 2601 2750 e2601x60 := paired (lo:=2601) (hi:=2750) dat124_170_49_21 sav170_49_21_21_10430 sav170_49_21_28_362 (by decide +kernel)

private theorem band2601_8_2_40 : Slab 2601 2750 8 2 1 1 40 26070000000000000 :=
  slab_of (h:=((7215228,1979892,877716,1985052),50000)) (D:=28) (s:=e2601x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x0, (by simp)⟩) (by decide +kernel)

private theorem band2601_8_2_80 : Slab 2601 2750 8 2 1 41 80 26070000000000000 :=
  slab_of (h:=((6076371,1673007,749721,1676997),50000)) (D:=28) (s:=e2601x1) (ss:=[e2601x2, e2601x3, e2601x4, e2601x5, e2601x6, e2601x7, e2601x8])
    (a':=41) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x1, (List.forall_mem_cons.mpr ⟨he2601x2, (List.forall_mem_cons.mpr ⟨he2601x3, (List.forall_mem_cons.mpr ⟨he2601x4, (List.forall_mem_cons.mpr ⟨he2601x5, (List.forall_mem_cons.mpr ⟨he2601x6, (List.forall_mem_cons.mpr ⟨he2601x7, (List.forall_mem_cons.mpr ⟨he2601x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2601_8_2_148 : Slab 2601 2750 8 2 1 81 148 26070000000000000 :=
  slab_of (h:=((5830728,1626012,732096,1629732),50000)) (D:=28) (s:=e2601x9) (ss:=[e2601x10, e2601x11, e2601x12, e2601x13, e2601x14, e2601x15, e2601x16])
    (a':=81) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x9, (List.forall_mem_cons.mpr ⟨he2601x10, (List.forall_mem_cons.mpr ⟨he2601x11, (List.forall_mem_cons.mpr ⟨he2601x12, (List.forall_mem_cons.mpr ⟨he2601x13, (List.forall_mem_cons.mpr ⟨he2601x14, (List.forall_mem_cons.mpr ⟨he2601x15, (List.forall_mem_cons.mpr ⟨he2601x16, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2601_8_2_255 : Slab 2601 2750 8 2 1 149 255 26070000000000000 :=
  slab_of (h:=((5802860,1614520,712416,1618140),50000)) (D:=28) (s:=e2601x17) (ss:=[e2601x18, e2601x19, e2601x20, e2601x21, e2601x22, e2601x23, e2601x24])
    (a':=149) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x17, (List.forall_mem_cons.mpr ⟨he2601x18, (List.forall_mem_cons.mpr ⟨he2601x19, (List.forall_mem_cons.mpr ⟨he2601x20, (List.forall_mem_cons.mpr ⟨he2601x21, (List.forall_mem_cons.mpr ⟨he2601x22, (List.forall_mem_cons.mpr ⟨he2601x23, (List.forall_mem_cons.mpr ⟨he2601x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2601_8_2_428 : Slab 2601 2750 8 2 1 256 428 26070000000000000 :=
  slab_of (h:=((5947130,1654660,730128,1658370),50000)) (D:=28) (s:=e2601x25) (ss:=[e2601x26, e2601x27, e2601x28, e2601x29, e2601x30, e2601x31, e2601x32])
    (a':=256) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x25, (List.forall_mem_cons.mpr ⟨he2601x26, (List.forall_mem_cons.mpr ⟨he2601x27, (List.forall_mem_cons.mpr ⟨he2601x28, (List.forall_mem_cons.mpr ⟨he2601x29, (List.forall_mem_cons.mpr ⟨he2601x30, (List.forall_mem_cons.mpr ⟨he2601x31, (List.forall_mem_cons.mpr ⟨he2601x32, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2601_8_2 : Slab 2601 2750 8 2 1 1 428 26070000000000000 :=
  (Slab.join band2601_8_2_40 (Slab.join band2601_8_2_80 (Slab.join band2601_8_2_148 (Slab.join band2601_8_2_255 band2601_8_2_428))))

private theorem band2601_9_3_40 : Slab 2601 2750 9 3 1 1 40 38370000000000000 :=
  slab_of (h:=((6924609,1957608,811377,1962378),50000)) (D:=45) (s:=e2601x33) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x33, (by simp)⟩) (by decide +kernel)

private theorem band2601_9_3_80 : Slab 2601 2750 9 3 1 41 80 38370000000000000 :=
  slab_of (h:=((6021466,1703720,717778,1707540),50000)) (D:=45) (s:=e2601x34) (ss:=[e2601x35, e2601x36, e2601x37, e2601x38, e2601x6, e2601x7, e2601x39])
    (a':=41) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x34, (List.forall_mem_cons.mpr ⟨he2601x35, (List.forall_mem_cons.mpr ⟨he2601x36, (List.forall_mem_cons.mpr ⟨he2601x37, (List.forall_mem_cons.mpr ⟨he2601x38, (List.forall_mem_cons.mpr ⟨he2601x6, (List.forall_mem_cons.mpr ⟨he2601x7, (List.forall_mem_cons.mpr ⟨he2601x39, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2601_9_3_148 : Slab 2601 2750 9 3 1 81 148 38370000000000000 :=
  slab_of (h:=((5944500,1705875,704625,1709625),50000)) (D:=45) (s:=e2601x40) (ss:=[e2601x41, e2601x42, e2601x43, e2601x44, e2601x14, e2601x15, e2601x45])
    (a':=81) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x40, (List.forall_mem_cons.mpr ⟨he2601x41, (List.forall_mem_cons.mpr ⟨he2601x42, (List.forall_mem_cons.mpr ⟨he2601x43, (List.forall_mem_cons.mpr ⟨he2601x44, (List.forall_mem_cons.mpr ⟨he2601x14, (List.forall_mem_cons.mpr ⟨he2601x15, (List.forall_mem_cons.mpr ⟨he2601x45, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2601_9_3_255 : Slab 2601 2750 9 3 1 149 255 38370000000000000 :=
  slab_of (h:=((5832150,1673358,696672,1676898),50000)) (D:=45) (s:=e2601x46) (ss:=[e2601x47, e2601x48, e2601x49, e2601x50, e2601x51, e2601x52, e2601x53])
    (a':=149) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x46, (List.forall_mem_cons.mpr ⟨he2601x47, (List.forall_mem_cons.mpr ⟨he2601x48, (List.forall_mem_cons.mpr ⟨he2601x49, (List.forall_mem_cons.mpr ⟨he2601x50, (List.forall_mem_cons.mpr ⟨he2601x51, (List.forall_mem_cons.mpr ⟨he2601x52, (List.forall_mem_cons.mpr ⟨he2601x53, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2601_9_3_428 : Slab 2601 2750 9 3 1 256 428 38370000000000000 :=
  slab_of (h:=((5963950,1711174,712416,1714794),50000)) (D:=45) (s:=e2601x54) (ss:=[e2601x55, e2601x56, e2601x57, e2601x58, e2601x59, e2601x31, e2601x60])
    (a':=256) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2601x54, (List.forall_mem_cons.mpr ⟨he2601x55, (List.forall_mem_cons.mpr ⟨he2601x56, (List.forall_mem_cons.mpr ⟨he2601x57, (List.forall_mem_cons.mpr ⟨he2601x58, (List.forall_mem_cons.mpr ⟨he2601x59, (List.forall_mem_cons.mpr ⟨he2601x31, (List.forall_mem_cons.mpr ⟨he2601x60, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2601_9_3 : Slab 2601 2750 9 3 1 1 428 38370000000000000 :=
  (Slab.join band2601_9_3_40 (Slab.join band2601_9_3_80 (Slab.join band2601_9_3_148 (Slab.join band2601_9_3_255 band2601_9_3_428))))

end Koala7049.Lift
