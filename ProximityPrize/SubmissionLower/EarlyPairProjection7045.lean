import ProximityPrize.SubmissionLower.EarlyPairDevices7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem earlyPair7045_1 : rangeTest 1761 2030 7 1 100 32000000000000000 ⟨4191626376471767,73427443560024672,891226171402928⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_1, 1, 9, by omega, by omega, earlyPairDevice7045_1_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_2, 10, 10, by omega, by omega, earlyPairDevice7045_2_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_3, 11, 11, by omega, by omega, earlyPairDevice7045_3_ok, by decide +kernel⟩
  by_cases hstop12 : b ≤ 12
  · exact ⟨earlyPairDevice7045_4, 12, 12, by omega, by omega, earlyPairDevice7045_4_ok, by decide +kernel⟩
  by_cases hstop13 : b ≤ 13
  · exact ⟨earlyPairDevice7045_5, 13, 13, by omega, by omega, earlyPairDevice7045_5_ok, by decide +kernel⟩
  by_cases hstop14 : b ≤ 14
  · exact ⟨earlyPairDevice7045_6, 14, 14, by omega, by omega, earlyPairDevice7045_6_ok, by decide +kernel⟩
  by_cases hstop15 : b ≤ 15
  · exact ⟨earlyPairDevice7045_7, 15, 15, by omega, by omega, earlyPairDevice7045_7_ok, by decide +kernel⟩
  by_cases hstop16 : b ≤ 16
  · exact ⟨earlyPairDevice7045_8, 16, 16, by omega, by omega, earlyPairDevice7045_8_ok, by decide +kernel⟩
  by_cases hstop17 : b ≤ 17
  · exact ⟨earlyPairDevice7045_9, 17, 17, by omega, by omega, earlyPairDevice7045_9_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_10, 18, 18, by omega, by omega, earlyPairDevice7045_10_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_11, 19, 19, by omega, by omega, earlyPairDevice7045_11_ok, by decide +kernel⟩
  by_cases hstop20 : b ≤ 20
  · exact ⟨earlyPairDevice7045_12, 20, 20, by omega, by omega, earlyPairDevice7045_12_ok, by decide +kernel⟩
  by_cases hstop21 : b ≤ 21
  · exact ⟨earlyPairDevice7045_13, 21, 21, by omega, by omega, earlyPairDevice7045_13_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_14, 22, 22, by omega, by omega, earlyPairDevice7045_14_ok, by decide +kernel⟩
  by_cases hstop23 : b ≤ 23
  · exact ⟨earlyPairDevice7045_15, 23, 23, by omega, by omega, earlyPairDevice7045_15_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_16, 24, 24, by omega, by omega, earlyPairDevice7045_16_ok, by decide +kernel⟩
  by_cases hstop25 : b ≤ 25
  · exact ⟨earlyPairDevice7045_17, 25, 25, by omega, by omega, earlyPairDevice7045_17_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_18, 26, 26, by omega, by omega, earlyPairDevice7045_18_ok, by decide +kernel⟩
  by_cases hstop27 : b ≤ 27
  · exact ⟨earlyPairDevice7045_19, 27, 27, by omega, by omega, earlyPairDevice7045_19_ok, by decide +kernel⟩
  by_cases hstop28 : b ≤ 28
  · exact ⟨earlyPairDevice7045_20, 28, 28, by omega, by omega, earlyPairDevice7045_20_ok, by decide +kernel⟩
  by_cases hstop29 : b ≤ 29
  · exact ⟨earlyPairDevice7045_21, 29, 29, by omega, by omega, earlyPairDevice7045_21_ok, by decide +kernel⟩
  by_cases hstop31 : b ≤ 31
  · exact ⟨earlyPairDevice7045_22, 30, 31, by omega, by omega, earlyPairDevice7045_22_ok, by decide +kernel⟩
  by_cases hstop32 : b ≤ 32
  · exact ⟨earlyPairDevice7045_23, 32, 32, by omega, by omega, earlyPairDevice7045_23_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_24, 33, 33, by omega, by omega, earlyPairDevice7045_24_ok, by decide +kernel⟩
  by_cases hstop35 : b ≤ 35
  · exact ⟨earlyPairDevice7045_25, 34, 35, by omega, by omega, earlyPairDevice7045_25_ok, by decide +kernel⟩
  by_cases hstop37 : b ≤ 37
  · exact ⟨earlyPairDevice7045_26, 36, 37, by omega, by omega, earlyPairDevice7045_26_ok, by decide +kernel⟩
  by_cases hstop41 : b ≤ 41
  · exact ⟨earlyPairDevice7045_27, 38, 41, by omega, by omega, earlyPairDevice7045_27_ok, by decide +kernel⟩
  by_cases hstop44 : b ≤ 44
  · exact ⟨earlyPairDevice7045_28, 42, 44, by omega, by omega, earlyPairDevice7045_28_ok, by decide +kernel⟩
  by_cases hstop46 : b ≤ 46
  · exact ⟨earlyPairDevice7045_29, 45, 46, by omega, by omega, earlyPairDevice7045_29_ok, by decide +kernel⟩
  by_cases hstop49 : b ≤ 49
  · exact ⟨earlyPairDevice7045_30, 47, 49, by omega, by omega, earlyPairDevice7045_30_ok, by decide +kernel⟩
  by_cases hstop55 : b ≤ 55
  · exact ⟨earlyPairDevice7045_31, 50, 55, by omega, by omega, earlyPairDevice7045_31_ok, by decide +kernel⟩
  by_cases hstop60 : b ≤ 60
  · exact ⟨earlyPairDevice7045_32, 56, 60, by omega, by omega, earlyPairDevice7045_32_ok, by decide +kernel⟩
  by_cases hstop63 : b ≤ 63
  · exact ⟨earlyPairDevice7045_33, 61, 63, by omega, by omega, earlyPairDevice7045_33_ok, by decide +kernel⟩
  by_cases hstop67 : b ≤ 67
  · exact ⟨earlyPairDevice7045_34, 64, 67, by omega, by omega, earlyPairDevice7045_34_ok, by decide +kernel⟩
  by_cases hstop70 : b ≤ 70
  · exact ⟨earlyPairDevice7045_35, 68, 70, by omega, by omega, earlyPairDevice7045_35_ok, by decide +kernel⟩
  by_cases hstop71 : b ≤ 71
  · exact ⟨earlyPairDevice7045_36, 71, 71, by omega, by omega, earlyPairDevice7045_36_ok, by decide +kernel⟩
  by_cases hstop75 : b ≤ 75
  · exact ⟨earlyPairDevice7045_37, 72, 75, by omega, by omega, earlyPairDevice7045_37_ok, by decide +kernel⟩
  by_cases hstop77 : b ≤ 77
  · exact ⟨earlyPairDevice7045_38, 76, 77, by omega, by omega, earlyPairDevice7045_38_ok, by decide +kernel⟩
  by_cases hstop82 : b ≤ 82
  · exact ⟨earlyPairDevice7045_39, 78, 82, by omega, by omega, earlyPairDevice7045_39_ok, by decide +kernel⟩
  by_cases hstop83 : b ≤ 83
  · exact ⟨earlyPairDevice7045_40, 83, 83, by omega, by omega, earlyPairDevice7045_40_ok, by decide +kernel⟩
  by_cases hstop96 : b ≤ 96
  · exact ⟨earlyPairDevice7045_41, 84, 96, by omega, by omega, earlyPairDevice7045_41_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_42, 97, 100, by omega, by omega, earlyPairDevice7045_42_ok, by decide +kernel⟩

private theorem earlyPair7045_101 : rangeTest 1761 2030 7 101 240 32000000000000000 ⟨1141212398824724,77598420847052096,526415718243132⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop2 : b ≤ 2
  · exact ⟨earlyPairDevice7045_43, 1, 2, by omega, by omega, earlyPairDevice7045_43_ok, by decide +kernel⟩
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_44, 3, 3, by omega, by omega, earlyPairDevice7045_44_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_45, 4, 4, by omega, by omega, earlyPairDevice7045_45_ok, by decide +kernel⟩
  by_cases hstop5 : b ≤ 5
  · exact ⟨earlyPairDevice7045_46, 5, 5, by omega, by omega, earlyPairDevice7045_46_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_47, 6, 6, by omega, by omega, earlyPairDevice7045_47_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_48, 7, 8, by omega, by omega, earlyPairDevice7045_48_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_49, 9, 9, by omega, by omega, earlyPairDevice7045_49_ok, by decide +kernel⟩
  by_cases hstop12 : b ≤ 12
  · exact ⟨earlyPairDevice7045_50, 10, 12, by omega, by omega, earlyPairDevice7045_50_ok, by decide +kernel⟩
  by_cases hstop13 : b ≤ 13
  · exact ⟨earlyPairDevice7045_51, 13, 13, by omega, by omega, earlyPairDevice7045_51_ok, by decide +kernel⟩
  by_cases hstop14 : b ≤ 14
  · exact ⟨earlyPairDevice7045_52, 14, 14, by omega, by omega, earlyPairDevice7045_52_ok, by decide +kernel⟩
  by_cases hstop15 : b ≤ 15
  · exact ⟨earlyPairDevice7045_53, 15, 15, by omega, by omega, earlyPairDevice7045_53_ok, by decide +kernel⟩
  by_cases hstop16 : b ≤ 16
  · exact ⟨earlyPairDevice7045_54, 16, 16, by omega, by omega, earlyPairDevice7045_54_ok, by decide +kernel⟩
  by_cases hstop17 : b ≤ 17
  · exact ⟨earlyPairDevice7045_55, 17, 17, by omega, by omega, earlyPairDevice7045_55_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_56, 18, 18, by omega, by omega, earlyPairDevice7045_56_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_57, 19, 19, by omega, by omega, earlyPairDevice7045_57_ok, by decide +kernel⟩
  by_cases hstop21 : b ≤ 21
  · exact ⟨earlyPairDevice7045_58, 20, 21, by omega, by omega, earlyPairDevice7045_58_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_59, 22, 22, by omega, by omega, earlyPairDevice7045_59_ok, by decide +kernel⟩
  by_cases hstop23 : b ≤ 23
  · exact ⟨earlyPairDevice7045_60, 23, 23, by omega, by omega, earlyPairDevice7045_60_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_61, 24, 24, by omega, by omega, earlyPairDevice7045_61_ok, by decide +kernel⟩
  by_cases hstop25 : b ≤ 25
  · exact ⟨earlyPairDevice7045_62, 25, 25, by omega, by omega, earlyPairDevice7045_62_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_63, 26, 26, by omega, by omega, earlyPairDevice7045_63_ok, by decide +kernel⟩
  by_cases hstop28 : b ≤ 28
  · exact ⟨earlyPairDevice7045_64, 27, 28, by omega, by omega, earlyPairDevice7045_64_ok, by decide +kernel⟩
  by_cases hstop29 : b ≤ 29
  · exact ⟨earlyPairDevice7045_65, 29, 29, by omega, by omega, earlyPairDevice7045_65_ok, by decide +kernel⟩
  by_cases hstop31 : b ≤ 31
  · exact ⟨earlyPairDevice7045_66, 30, 31, by omega, by omega, earlyPairDevice7045_66_ok, by decide +kernel⟩
  by_cases hstop34 : b ≤ 34
  · exact ⟨earlyPairDevice7045_67, 32, 34, by omega, by omega, earlyPairDevice7045_67_ok, by decide +kernel⟩
  by_cases hstop37 : b ≤ 37
  · exact ⟨earlyPairDevice7045_68, 35, 37, by omega, by omega, earlyPairDevice7045_68_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_69, 38, 38, by omega, by omega, earlyPairDevice7045_69_ok, by decide +kernel⟩
  by_cases hstop44 : b ≤ 44
  · exact ⟨earlyPairDevice7045_70, 39, 44, by omega, by omega, earlyPairDevice7045_70_ok, by decide +kernel⟩
  by_cases hstop51 : b ≤ 51
  · exact ⟨earlyPairDevice7045_71, 45, 51, by omega, by omega, earlyPairDevice7045_71_ok, by decide +kernel⟩
  by_cases hstop60 : b ≤ 60
  · exact ⟨earlyPairDevice7045_72, 52, 60, by omega, by omega, earlyPairDevice7045_72_ok, by decide +kernel⟩
  by_cases hstop69 : b ≤ 69
  · exact ⟨earlyPairDevice7045_73, 61, 69, by omega, by omega, earlyPairDevice7045_73_ok, by decide +kernel⟩
  by_cases hstop84 : b ≤ 84
  · exact ⟨earlyPairDevice7045_74, 70, 84, by omega, by omega, earlyPairDevice7045_74_ok, by decide +kernel⟩
  by_cases hstop100 : b ≤ 100
  · exact ⟨earlyPairDevice7045_75, 85, 100, by omega, by omega, earlyPairDevice7045_75_ok, by decide +kernel⟩
  by_cases hstop111 : b ≤ 111
  · exact ⟨earlyPairDevice7045_76, 101, 111, by omega, by omega, earlyPairDevice7045_76_ok, by decide +kernel⟩
  by_cases hstop115 : b ≤ 115
  · exact ⟨earlyPairDevice7045_77, 112, 115, by omega, by omega, earlyPairDevice7045_77_ok, by decide +kernel⟩
  by_cases hstop121 : b ≤ 121
  · exact ⟨earlyPairDevice7045_78, 116, 121, by omega, by omega, earlyPairDevice7045_78_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_79, 122, 137, by omega, by omega, earlyPairDevice7045_79_ok, by decide +kernel⟩
  by_cases hstop169 : b ≤ 169
  · exact ⟨earlyPairDevice7045_80, 138, 169, by omega, by omega, earlyPairDevice7045_80_ok, by decide +kernel⟩
  by_cases hstop201 : b ≤ 201
  · exact ⟨earlyPairDevice7045_81, 170, 201, by omega, by omega, earlyPairDevice7045_81_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_82, 202, 240, by omega, by omega, earlyPairDevice7045_82_ok, by decide +kernel⟩

private theorem earlyPair7045_241 : rangeTest 1761 2030 7 241 265 32000000000000000 ⟨1941874126805992,38217297052437454,585179628189767⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_83, 1, 3, by omega, by omega, earlyPairDevice7045_83_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_84, 4, 4, by omega, by omega, earlyPairDevice7045_84_ok, by decide +kernel⟩
  by_cases hstop5 : b ≤ 5
  · exact ⟨earlyPairDevice7045_85, 5, 5, by omega, by omega, earlyPairDevice7045_85_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_86, 6, 6, by omega, by omega, earlyPairDevice7045_86_ok, by decide +kernel⟩
  by_cases hstop7 : b ≤ 7
  · exact ⟨earlyPairDevice7045_87, 7, 7, by omega, by omega, earlyPairDevice7045_87_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_88, 8, 8, by omega, by omega, earlyPairDevice7045_88_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_89, 9, 9, by omega, by omega, earlyPairDevice7045_89_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_90, 10, 10, by omega, by omega, earlyPairDevice7045_90_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_91, 11, 11, by omega, by omega, earlyPairDevice7045_91_ok, by decide +kernel⟩
  by_cases hstop12 : b ≤ 12
  · exact ⟨earlyPairDevice7045_92, 12, 12, by omega, by omega, earlyPairDevice7045_92_ok, by decide +kernel⟩
  by_cases hstop16 : b ≤ 16
  · exact ⟨earlyPairDevice7045_93, 13, 16, by omega, by omega, earlyPairDevice7045_93_ok, by decide +kernel⟩
  by_cases hstop17 : b ≤ 17
  · exact ⟨earlyPairDevice7045_94, 17, 17, by omega, by omega, earlyPairDevice7045_94_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_95, 18, 18, by omega, by omega, earlyPairDevice7045_95_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_96, 19, 19, by omega, by omega, earlyPairDevice7045_96_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_97, 20, 22, by omega, by omega, earlyPairDevice7045_97_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_98, 23, 24, by omega, by omega, earlyPairDevice7045_98_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_99, 25, 26, by omega, by omega, earlyPairDevice7045_99_ok, by decide +kernel⟩
  by_cases hstop30 : b ≤ 30
  · exact ⟨earlyPairDevice7045_100, 27, 30, by omega, by omega, earlyPairDevice7045_100_ok, by decide +kernel⟩
  by_cases hstop32 : b ≤ 32
  · exact ⟨earlyPairDevice7045_101, 31, 32, by omega, by omega, earlyPairDevice7045_101_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_102, 33, 33, by omega, by omega, earlyPairDevice7045_102_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_103, 34, 38, by omega, by omega, earlyPairDevice7045_103_ok, by decide +kernel⟩
  by_cases hstop46 : b ≤ 46
  · exact ⟨earlyPairDevice7045_104, 39, 46, by omega, by omega, earlyPairDevice7045_104_ok, by decide +kernel⟩
  by_cases hstop52 : b ≤ 52
  · exact ⟨earlyPairDevice7045_105, 47, 52, by omega, by omega, earlyPairDevice7045_105_ok, by decide +kernel⟩
  by_cases hstop59 : b ≤ 59
  · exact ⟨earlyPairDevice7045_106, 53, 59, by omega, by omega, earlyPairDevice7045_106_ok, by decide +kernel⟩
  by_cases hstop65 : b ≤ 65
  · exact ⟨earlyPairDevice7045_107, 60, 65, by omega, by omega, earlyPairDevice7045_107_ok, by decide +kernel⟩
  by_cases hstop83 : b ≤ 83
  · exact ⟨earlyPairDevice7045_108, 66, 83, by omega, by omega, earlyPairDevice7045_108_ok, by decide +kernel⟩
  by_cases hstop95 : b ≤ 95
  · exact ⟨earlyPairDevice7045_109, 84, 95, by omega, by omega, earlyPairDevice7045_109_ok, by decide +kernel⟩
  by_cases hstop125 : b ≤ 125
  · exact ⟨earlyPairDevice7045_110, 96, 125, by omega, by omega, earlyPairDevice7045_110_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_111, 126, 137, by omega, by omega, earlyPairDevice7045_111_ok, by decide +kernel⟩
  by_cases hstop154 : b ≤ 154
  · exact ⟨earlyPairDevice7045_112, 138, 154, by omega, by omega, earlyPairDevice7045_112_ok, by decide +kernel⟩
  by_cases hstop180 : b ≤ 180
  · exact ⟨earlyPairDevice7045_113, 155, 180, by omega, by omega, earlyPairDevice7045_113_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_114, 181, 265, by omega, by omega, earlyPairDevice7045_114_ok, by decide +kernel⟩

private theorem earlyPair7045_266 : rangeTest 1761 2030 7 266 290 32000000000000000 ⟨1988002673968771,37605233195307361,589310542861061⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_83, 1, 3, by omega, by omega, earlyPairDevice7045_83_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_84, 4, 4, by omega, by omega, earlyPairDevice7045_84_ok, by decide +kernel⟩
  by_cases hstop5 : b ≤ 5
  · exact ⟨earlyPairDevice7045_85, 5, 5, by omega, by omega, earlyPairDevice7045_85_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_86, 6, 6, by omega, by omega, earlyPairDevice7045_86_ok, by decide +kernel⟩
  by_cases hstop7 : b ≤ 7
  · exact ⟨earlyPairDevice7045_87, 7, 7, by omega, by omega, earlyPairDevice7045_87_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_88, 8, 8, by omega, by omega, earlyPairDevice7045_88_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_89, 9, 9, by omega, by omega, earlyPairDevice7045_89_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_90, 10, 10, by omega, by omega, earlyPairDevice7045_90_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_91, 11, 11, by omega, by omega, earlyPairDevice7045_91_ok, by decide +kernel⟩
  by_cases hstop12 : b ≤ 12
  · exact ⟨earlyPairDevice7045_92, 12, 12, by omega, by omega, earlyPairDevice7045_92_ok, by decide +kernel⟩
  by_cases hstop16 : b ≤ 16
  · exact ⟨earlyPairDevice7045_93, 13, 16, by omega, by omega, earlyPairDevice7045_93_ok, by decide +kernel⟩
  by_cases hstop17 : b ≤ 17
  · exact ⟨earlyPairDevice7045_94, 17, 17, by omega, by omega, earlyPairDevice7045_94_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_95, 18, 18, by omega, by omega, earlyPairDevice7045_95_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_96, 19, 19, by omega, by omega, earlyPairDevice7045_96_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_97, 20, 22, by omega, by omega, earlyPairDevice7045_97_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_98, 23, 24, by omega, by omega, earlyPairDevice7045_98_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_99, 25, 26, by omega, by omega, earlyPairDevice7045_99_ok, by decide +kernel⟩
  by_cases hstop30 : b ≤ 30
  · exact ⟨earlyPairDevice7045_100, 27, 30, by omega, by omega, earlyPairDevice7045_100_ok, by decide +kernel⟩
  by_cases hstop32 : b ≤ 32
  · exact ⟨earlyPairDevice7045_101, 31, 32, by omega, by omega, earlyPairDevice7045_101_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_102, 33, 33, by omega, by omega, earlyPairDevice7045_102_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_103, 34, 38, by omega, by omega, earlyPairDevice7045_103_ok, by decide +kernel⟩
  by_cases hstop46 : b ≤ 46
  · exact ⟨earlyPairDevice7045_104, 39, 46, by omega, by omega, earlyPairDevice7045_104_ok, by decide +kernel⟩
  by_cases hstop52 : b ≤ 52
  · exact ⟨earlyPairDevice7045_105, 47, 52, by omega, by omega, earlyPairDevice7045_105_ok, by decide +kernel⟩
  by_cases hstop59 : b ≤ 59
  · exact ⟨earlyPairDevice7045_106, 53, 59, by omega, by omega, earlyPairDevice7045_106_ok, by decide +kernel⟩
  by_cases hstop65 : b ≤ 65
  · exact ⟨earlyPairDevice7045_107, 60, 65, by omega, by omega, earlyPairDevice7045_107_ok, by decide +kernel⟩
  by_cases hstop83 : b ≤ 83
  · exact ⟨earlyPairDevice7045_108, 66, 83, by omega, by omega, earlyPairDevice7045_108_ok, by decide +kernel⟩
  by_cases hstop95 : b ≤ 95
  · exact ⟨earlyPairDevice7045_109, 84, 95, by omega, by omega, earlyPairDevice7045_109_ok, by decide +kernel⟩
  by_cases hstop125 : b ≤ 125
  · exact ⟨earlyPairDevice7045_110, 96, 125, by omega, by omega, earlyPairDevice7045_110_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_111, 126, 137, by omega, by omega, earlyPairDevice7045_111_ok, by decide +kernel⟩
  by_cases hstop154 : b ≤ 154
  · exact ⟨earlyPairDevice7045_112, 138, 154, by omega, by omega, earlyPairDevice7045_112_ok, by decide +kernel⟩
  by_cases hstop180 : b ≤ 180
  · exact ⟨earlyPairDevice7045_113, 155, 180, by omega, by omega, earlyPairDevice7045_113_ok, by decide +kernel⟩
  by_cases hstop269 : b ≤ 269
  · exact ⟨earlyPairDevice7045_114, 181, 269, by omega, by omega, earlyPairDevice7045_114_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_115, 270, 290, by omega, by omega, earlyPairDevice7045_115_ok, by decide +kernel⟩

private theorem earlyPair7045_291 : rangeTest 1761 2030 7 291 315 32000000000000000 ⟨681527766161603,46051579145294930,562768271328792⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_116, 1, 3, by omega, by omega, earlyPairDevice7045_116_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_84, 4, 4, by omega, by omega, earlyPairDevice7045_84_ok, by decide +kernel⟩
  by_cases hstop5 : b ≤ 5
  · exact ⟨earlyPairDevice7045_85, 5, 5, by omega, by omega, earlyPairDevice7045_85_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_86, 6, 6, by omega, by omega, earlyPairDevice7045_86_ok, by decide +kernel⟩
  by_cases hstop7 : b ≤ 7
  · exact ⟨earlyPairDevice7045_87, 7, 7, by omega, by omega, earlyPairDevice7045_87_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_117, 8, 8, by omega, by omega, earlyPairDevice7045_117_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_89, 9, 9, by omega, by omega, earlyPairDevice7045_89_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_90, 10, 10, by omega, by omega, earlyPairDevice7045_90_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_91, 11, 11, by omega, by omega, earlyPairDevice7045_91_ok, by decide +kernel⟩
  by_cases hstop12 : b ≤ 12
  · exact ⟨earlyPairDevice7045_92, 12, 12, by omega, by omega, earlyPairDevice7045_92_ok, by decide +kernel⟩
  by_cases hstop13 : b ≤ 13
  · exact ⟨earlyPairDevice7045_93, 13, 13, by omega, by omega, earlyPairDevice7045_93_ok, by decide +kernel⟩
  by_cases hstop14 : b ≤ 14
  · exact ⟨earlyPairDevice7045_118, 14, 14, by omega, by omega, earlyPairDevice7045_118_ok, by decide +kernel⟩
  by_cases hstop17 : b ≤ 17
  · exact ⟨earlyPairDevice7045_119, 15, 17, by omega, by omega, earlyPairDevice7045_119_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_95, 18, 18, by omega, by omega, earlyPairDevice7045_95_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_96, 19, 19, by omega, by omega, earlyPairDevice7045_96_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_97, 20, 22, by omega, by omega, earlyPairDevice7045_97_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_98, 23, 24, by omega, by omega, earlyPairDevice7045_98_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_99, 25, 26, by omega, by omega, earlyPairDevice7045_99_ok, by decide +kernel⟩
  by_cases hstop30 : b ≤ 30
  · exact ⟨earlyPairDevice7045_100, 27, 30, by omega, by omega, earlyPairDevice7045_100_ok, by decide +kernel⟩
  by_cases hstop32 : b ≤ 32
  · exact ⟨earlyPairDevice7045_101, 31, 32, by omega, by omega, earlyPairDevice7045_101_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_102, 33, 33, by omega, by omega, earlyPairDevice7045_102_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_103, 34, 38, by omega, by omega, earlyPairDevice7045_103_ok, by decide +kernel⟩
  by_cases hstop46 : b ≤ 46
  · exact ⟨earlyPairDevice7045_104, 39, 46, by omega, by omega, earlyPairDevice7045_104_ok, by decide +kernel⟩
  by_cases hstop52 : b ≤ 52
  · exact ⟨earlyPairDevice7045_105, 47, 52, by omega, by omega, earlyPairDevice7045_105_ok, by decide +kernel⟩
  by_cases hstop59 : b ≤ 59
  · exact ⟨earlyPairDevice7045_106, 53, 59, by omega, by omega, earlyPairDevice7045_106_ok, by decide +kernel⟩
  by_cases hstop65 : b ≤ 65
  · exact ⟨earlyPairDevice7045_107, 60, 65, by omega, by omega, earlyPairDevice7045_107_ok, by decide +kernel⟩
  by_cases hstop83 : b ≤ 83
  · exact ⟨earlyPairDevice7045_108, 66, 83, by omega, by omega, earlyPairDevice7045_108_ok, by decide +kernel⟩
  by_cases hstop95 : b ≤ 95
  · exact ⟨earlyPairDevice7045_109, 84, 95, by omega, by omega, earlyPairDevice7045_109_ok, by decide +kernel⟩
  by_cases hstop125 : b ≤ 125
  · exact ⟨earlyPairDevice7045_110, 96, 125, by omega, by omega, earlyPairDevice7045_110_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_111, 126, 137, by omega, by omega, earlyPairDevice7045_111_ok, by decide +kernel⟩
  by_cases hstop145 : b ≤ 145
  · exact ⟨earlyPairDevice7045_112, 138, 145, by omega, by omega, earlyPairDevice7045_112_ok, by decide +kernel⟩
  by_cases hstop154 : b ≤ 154
  · exact ⟨earlyPairDevice7045_120, 146, 154, by omega, by omega, earlyPairDevice7045_120_ok, by decide +kernel⟩
  by_cases hstop180 : b ≤ 180
  · exact ⟨earlyPairDevice7045_113, 155, 180, by omega, by omega, earlyPairDevice7045_113_ok, by decide +kernel⟩
  by_cases hstop269 : b ≤ 269
  · exact ⟨earlyPairDevice7045_114, 181, 269, by omega, by omega, earlyPairDevice7045_114_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_115, 270, 315, by omega, by omega, earlyPairDevice7045_115_ok, by decide +kernel⟩

private theorem earlyPair7045_316 : rangeTest 1761 2030 7 316 340 32000000000000000 ⟨809446165096678,43440545668442157,571999182399118⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_121, 1, 3, by omega, by omega, earlyPairDevice7045_121_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_122, 4, 4, by omega, by omega, earlyPairDevice7045_122_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_123, 5, 6, by omega, by omega, earlyPairDevice7045_123_ok, by decide +kernel⟩
  by_cases hstop7 : b ≤ 7
  · exact ⟨earlyPairDevice7045_87, 7, 7, by omega, by omega, earlyPairDevice7045_87_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_124, 8, 8, by omega, by omega, earlyPairDevice7045_124_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_89, 9, 9, by omega, by omega, earlyPairDevice7045_89_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_90, 10, 10, by omega, by omega, earlyPairDevice7045_90_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_91, 11, 11, by omega, by omega, earlyPairDevice7045_91_ok, by decide +kernel⟩
  by_cases hstop12 : b ≤ 12
  · exact ⟨earlyPairDevice7045_125, 12, 12, by omega, by omega, earlyPairDevice7045_125_ok, by decide +kernel⟩
  by_cases hstop13 : b ≤ 13
  · exact ⟨earlyPairDevice7045_126, 13, 13, by omega, by omega, earlyPairDevice7045_126_ok, by decide +kernel⟩
  by_cases hstop14 : b ≤ 14
  · exact ⟨earlyPairDevice7045_118, 14, 14, by omega, by omega, earlyPairDevice7045_118_ok, by decide +kernel⟩
  by_cases hstop17 : b ≤ 17
  · exact ⟨earlyPairDevice7045_119, 15, 17, by omega, by omega, earlyPairDevice7045_119_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_95, 18, 18, by omega, by omega, earlyPairDevice7045_95_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_96, 19, 19, by omega, by omega, earlyPairDevice7045_96_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_97, 20, 22, by omega, by omega, earlyPairDevice7045_97_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_98, 23, 24, by omega, by omega, earlyPairDevice7045_98_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_99, 25, 26, by omega, by omega, earlyPairDevice7045_99_ok, by decide +kernel⟩
  by_cases hstop30 : b ≤ 30
  · exact ⟨earlyPairDevice7045_100, 27, 30, by omega, by omega, earlyPairDevice7045_100_ok, by decide +kernel⟩
  by_cases hstop32 : b ≤ 32
  · exact ⟨earlyPairDevice7045_101, 31, 32, by omega, by omega, earlyPairDevice7045_101_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_102, 33, 33, by omega, by omega, earlyPairDevice7045_102_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_103, 34, 38, by omega, by omega, earlyPairDevice7045_103_ok, by decide +kernel⟩
  by_cases hstop46 : b ≤ 46
  · exact ⟨earlyPairDevice7045_104, 39, 46, by omega, by omega, earlyPairDevice7045_104_ok, by decide +kernel⟩
  by_cases hstop52 : b ≤ 52
  · exact ⟨earlyPairDevice7045_105, 47, 52, by omega, by omega, earlyPairDevice7045_105_ok, by decide +kernel⟩
  by_cases hstop59 : b ≤ 59
  · exact ⟨earlyPairDevice7045_106, 53, 59, by omega, by omega, earlyPairDevice7045_106_ok, by decide +kernel⟩
  by_cases hstop65 : b ≤ 65
  · exact ⟨earlyPairDevice7045_107, 60, 65, by omega, by omega, earlyPairDevice7045_107_ok, by decide +kernel⟩
  by_cases hstop83 : b ≤ 83
  · exact ⟨earlyPairDevice7045_108, 66, 83, by omega, by omega, earlyPairDevice7045_108_ok, by decide +kernel⟩
  by_cases hstop95 : b ≤ 95
  · exact ⟨earlyPairDevice7045_109, 84, 95, by omega, by omega, earlyPairDevice7045_109_ok, by decide +kernel⟩
  by_cases hstop125 : b ≤ 125
  · exact ⟨earlyPairDevice7045_110, 96, 125, by omega, by omega, earlyPairDevice7045_110_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_111, 126, 137, by omega, by omega, earlyPairDevice7045_111_ok, by decide +kernel⟩
  by_cases hstop145 : b ≤ 145
  · exact ⟨earlyPairDevice7045_112, 138, 145, by omega, by omega, earlyPairDevice7045_112_ok, by decide +kernel⟩
  by_cases hstop154 : b ≤ 154
  · exact ⟨earlyPairDevice7045_120, 146, 154, by omega, by omega, earlyPairDevice7045_120_ok, by decide +kernel⟩
  by_cases hstop180 : b ≤ 180
  · exact ⟨earlyPairDevice7045_113, 155, 180, by omega, by omega, earlyPairDevice7045_113_ok, by decide +kernel⟩
  by_cases hstop269 : b ≤ 269
  · exact ⟨earlyPairDevice7045_114, 181, 269, by omega, by omega, earlyPairDevice7045_114_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_115, 270, 340, by omega, by omega, earlyPairDevice7045_115_ok, by decide +kernel⟩

private theorem earlyPair7045_341 : rangeTest 1761 2030 7 341 365 32000000000000000 ⟨826536463156640,43245609630032570,562919903609145⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop1 : b ≤ 1
  · exact ⟨earlyPairDevice7045_116, 1, 1, by omega, by omega, earlyPairDevice7045_116_ok, by decide +kernel⟩
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_121, 2, 3, by omega, by omega, earlyPairDevice7045_121_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_122, 4, 4, by omega, by omega, earlyPairDevice7045_122_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_123, 5, 6, by omega, by omega, earlyPairDevice7045_123_ok, by decide +kernel⟩
  by_cases hstop7 : b ≤ 7
  · exact ⟨earlyPairDevice7045_87, 7, 7, by omega, by omega, earlyPairDevice7045_87_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_124, 8, 8, by omega, by omega, earlyPairDevice7045_124_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_127, 9, 9, by omega, by omega, earlyPairDevice7045_127_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_128, 10, 10, by omega, by omega, earlyPairDevice7045_128_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_129, 11, 11, by omega, by omega, earlyPairDevice7045_129_ok, by decide +kernel⟩
  by_cases hstop13 : b ≤ 13
  · exact ⟨earlyPairDevice7045_130, 12, 13, by omega, by omega, earlyPairDevice7045_130_ok, by decide +kernel⟩
  by_cases hstop14 : b ≤ 14
  · exact ⟨earlyPairDevice7045_118, 14, 14, by omega, by omega, earlyPairDevice7045_118_ok, by decide +kernel⟩
  by_cases hstop16 : b ≤ 16
  · exact ⟨earlyPairDevice7045_119, 15, 16, by omega, by omega, earlyPairDevice7045_119_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_131, 17, 18, by omega, by omega, earlyPairDevice7045_131_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_132, 19, 19, by omega, by omega, earlyPairDevice7045_132_ok, by decide +kernel⟩
  by_cases hstop20 : b ≤ 20
  · exact ⟨earlyPairDevice7045_133, 20, 20, by omega, by omega, earlyPairDevice7045_133_ok, by decide +kernel⟩
  by_cases hstop21 : b ≤ 21
  · exact ⟨earlyPairDevice7045_134, 21, 21, by omega, by omega, earlyPairDevice7045_134_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_135, 22, 22, by omega, by omega, earlyPairDevice7045_135_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_136, 23, 24, by omega, by omega, earlyPairDevice7045_136_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_137, 25, 26, by omega, by omega, earlyPairDevice7045_137_ok, by decide +kernel⟩
  by_cases hstop28 : b ≤ 28
  · exact ⟨earlyPairDevice7045_138, 27, 28, by omega, by omega, earlyPairDevice7045_138_ok, by decide +kernel⟩
  by_cases hstop31 : b ≤ 31
  · exact ⟨earlyPairDevice7045_139, 29, 31, by omega, by omega, earlyPairDevice7045_139_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_140, 32, 33, by omega, by omega, earlyPairDevice7045_140_ok, by decide +kernel⟩
  by_cases hstop34 : b ≤ 34
  · exact ⟨earlyPairDevice7045_141, 34, 34, by omega, by omega, earlyPairDevice7045_141_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_142, 35, 38, by omega, by omega, earlyPairDevice7045_142_ok, by decide +kernel⟩
  by_cases hstop39 : b ≤ 39
  · exact ⟨earlyPairDevice7045_143, 39, 39, by omega, by omega, earlyPairDevice7045_143_ok, by decide +kernel⟩
  by_cases hstop44 : b ≤ 44
  · exact ⟨earlyPairDevice7045_144, 40, 44, by omega, by omega, earlyPairDevice7045_144_ok, by decide +kernel⟩
  by_cases hstop47 : b ≤ 47
  · exact ⟨earlyPairDevice7045_145, 45, 47, by omega, by omega, earlyPairDevice7045_145_ok, by decide +kernel⟩
  by_cases hstop55 : b ≤ 55
  · exact ⟨earlyPairDevice7045_146, 48, 55, by omega, by omega, earlyPairDevice7045_146_ok, by decide +kernel⟩
  by_cases hstop56 : b ≤ 56
  · exact ⟨earlyPairDevice7045_147, 56, 56, by omega, by omega, earlyPairDevice7045_147_ok, by decide +kernel⟩
  by_cases hstop76 : b ≤ 76
  · exact ⟨earlyPairDevice7045_148, 57, 76, by omega, by omega, earlyPairDevice7045_148_ok, by decide +kernel⟩
  by_cases hstop77 : b ≤ 77
  · exact ⟨earlyPairDevice7045_149, 77, 77, by omega, by omega, earlyPairDevice7045_149_ok, by decide +kernel⟩
  by_cases hstop80 : b ≤ 80
  · exact ⟨earlyPairDevice7045_150, 78, 80, by omega, by omega, earlyPairDevice7045_150_ok, by decide +kernel⟩
  by_cases hstop92 : b ≤ 92
  · exact ⟨earlyPairDevice7045_151, 81, 92, by omega, by omega, earlyPairDevice7045_151_ok, by decide +kernel⟩
  by_cases hstop109 : b ≤ 109
  · exact ⟨earlyPairDevice7045_152, 93, 109, by omega, by omega, earlyPairDevice7045_152_ok, by decide +kernel⟩
  by_cases hstop111 : b ≤ 111
  · exact ⟨earlyPairDevice7045_153, 110, 111, by omega, by omega, earlyPairDevice7045_153_ok, by decide +kernel⟩
  by_cases hstop119 : b ≤ 119
  · exact ⟨earlyPairDevice7045_154, 112, 119, by omega, by omega, earlyPairDevice7045_154_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_155, 120, 137, by omega, by omega, earlyPairDevice7045_155_ok, by decide +kernel⟩
  by_cases hstop145 : b ≤ 145
  · exact ⟨earlyPairDevice7045_112, 138, 145, by omega, by omega, earlyPairDevice7045_112_ok, by decide +kernel⟩
  by_cases hstop148 : b ≤ 148
  · exact ⟨earlyPairDevice7045_120, 146, 148, by omega, by omega, earlyPairDevice7045_120_ok, by decide +kernel⟩
  by_cases hstop257 : b ≤ 257
  · exact ⟨earlyPairDevice7045_156, 149, 257, by omega, by omega, earlyPairDevice7045_156_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_157, 258, 365, by omega, by omega, earlyPairDevice7045_157_ok, by decide +kernel⟩

private theorem earlyPair7045_366 : rangeTest 1761 2030 7 366 390 32000000000000000 ⟨1050728322473849,40299340234753658,573511644994210⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop1 : b ≤ 1
  · exact ⟨earlyPairDevice7045_116, 1, 1, by omega, by omega, earlyPairDevice7045_116_ok, by decide +kernel⟩
  by_cases hstop3 : b ≤ 3
  · exact ⟨earlyPairDevice7045_121, 2, 3, by omega, by omega, earlyPairDevice7045_121_ok, by decide +kernel⟩
  by_cases hstop4 : b ≤ 4
  · exact ⟨earlyPairDevice7045_122, 4, 4, by omega, by omega, earlyPairDevice7045_122_ok, by decide +kernel⟩
  by_cases hstop6 : b ≤ 6
  · exact ⟨earlyPairDevice7045_123, 5, 6, by omega, by omega, earlyPairDevice7045_123_ok, by decide +kernel⟩
  by_cases hstop7 : b ≤ 7
  · exact ⟨earlyPairDevice7045_87, 7, 7, by omega, by omega, earlyPairDevice7045_87_ok, by decide +kernel⟩
  by_cases hstop8 : b ≤ 8
  · exact ⟨earlyPairDevice7045_124, 8, 8, by omega, by omega, earlyPairDevice7045_124_ok, by decide +kernel⟩
  by_cases hstop9 : b ≤ 9
  · exact ⟨earlyPairDevice7045_127, 9, 9, by omega, by omega, earlyPairDevice7045_127_ok, by decide +kernel⟩
  by_cases hstop10 : b ≤ 10
  · exact ⟨earlyPairDevice7045_128, 10, 10, by omega, by omega, earlyPairDevice7045_128_ok, by decide +kernel⟩
  by_cases hstop11 : b ≤ 11
  · exact ⟨earlyPairDevice7045_129, 11, 11, by omega, by omega, earlyPairDevice7045_129_ok, by decide +kernel⟩
  by_cases hstop13 : b ≤ 13
  · exact ⟨earlyPairDevice7045_130, 12, 13, by omega, by omega, earlyPairDevice7045_130_ok, by decide +kernel⟩
  by_cases hstop14 : b ≤ 14
  · exact ⟨earlyPairDevice7045_118, 14, 14, by omega, by omega, earlyPairDevice7045_118_ok, by decide +kernel⟩
  by_cases hstop16 : b ≤ 16
  · exact ⟨earlyPairDevice7045_119, 15, 16, by omega, by omega, earlyPairDevice7045_119_ok, by decide +kernel⟩
  by_cases hstop18 : b ≤ 18
  · exact ⟨earlyPairDevice7045_131, 17, 18, by omega, by omega, earlyPairDevice7045_131_ok, by decide +kernel⟩
  by_cases hstop19 : b ≤ 19
  · exact ⟨earlyPairDevice7045_132, 19, 19, by omega, by omega, earlyPairDevice7045_132_ok, by decide +kernel⟩
  by_cases hstop20 : b ≤ 20
  · exact ⟨earlyPairDevice7045_133, 20, 20, by omega, by omega, earlyPairDevice7045_133_ok, by decide +kernel⟩
  by_cases hstop21 : b ≤ 21
  · exact ⟨earlyPairDevice7045_134, 21, 21, by omega, by omega, earlyPairDevice7045_134_ok, by decide +kernel⟩
  by_cases hstop22 : b ≤ 22
  · exact ⟨earlyPairDevice7045_135, 22, 22, by omega, by omega, earlyPairDevice7045_135_ok, by decide +kernel⟩
  by_cases hstop24 : b ≤ 24
  · exact ⟨earlyPairDevice7045_136, 23, 24, by omega, by omega, earlyPairDevice7045_136_ok, by decide +kernel⟩
  by_cases hstop26 : b ≤ 26
  · exact ⟨earlyPairDevice7045_137, 25, 26, by omega, by omega, earlyPairDevice7045_137_ok, by decide +kernel⟩
  by_cases hstop28 : b ≤ 28
  · exact ⟨earlyPairDevice7045_138, 27, 28, by omega, by omega, earlyPairDevice7045_138_ok, by decide +kernel⟩
  by_cases hstop31 : b ≤ 31
  · exact ⟨earlyPairDevice7045_139, 29, 31, by omega, by omega, earlyPairDevice7045_139_ok, by decide +kernel⟩
  by_cases hstop33 : b ≤ 33
  · exact ⟨earlyPairDevice7045_140, 32, 33, by omega, by omega, earlyPairDevice7045_140_ok, by decide +kernel⟩
  by_cases hstop34 : b ≤ 34
  · exact ⟨earlyPairDevice7045_141, 34, 34, by omega, by omega, earlyPairDevice7045_141_ok, by decide +kernel⟩
  by_cases hstop38 : b ≤ 38
  · exact ⟨earlyPairDevice7045_142, 35, 38, by omega, by omega, earlyPairDevice7045_142_ok, by decide +kernel⟩
  by_cases hstop39 : b ≤ 39
  · exact ⟨earlyPairDevice7045_143, 39, 39, by omega, by omega, earlyPairDevice7045_143_ok, by decide +kernel⟩
  by_cases hstop44 : b ≤ 44
  · exact ⟨earlyPairDevice7045_144, 40, 44, by omega, by omega, earlyPairDevice7045_144_ok, by decide +kernel⟩
  by_cases hstop47 : b ≤ 47
  · exact ⟨earlyPairDevice7045_145, 45, 47, by omega, by omega, earlyPairDevice7045_145_ok, by decide +kernel⟩
  by_cases hstop55 : b ≤ 55
  · exact ⟨earlyPairDevice7045_146, 48, 55, by omega, by omega, earlyPairDevice7045_146_ok, by decide +kernel⟩
  by_cases hstop56 : b ≤ 56
  · exact ⟨earlyPairDevice7045_147, 56, 56, by omega, by omega, earlyPairDevice7045_147_ok, by decide +kernel⟩
  by_cases hstop76 : b ≤ 76
  · exact ⟨earlyPairDevice7045_148, 57, 76, by omega, by omega, earlyPairDevice7045_148_ok, by decide +kernel⟩
  by_cases hstop77 : b ≤ 77
  · exact ⟨earlyPairDevice7045_149, 77, 77, by omega, by omega, earlyPairDevice7045_149_ok, by decide +kernel⟩
  by_cases hstop80 : b ≤ 80
  · exact ⟨earlyPairDevice7045_150, 78, 80, by omega, by omega, earlyPairDevice7045_150_ok, by decide +kernel⟩
  by_cases hstop92 : b ≤ 92
  · exact ⟨earlyPairDevice7045_151, 81, 92, by omega, by omega, earlyPairDevice7045_151_ok, by decide +kernel⟩
  by_cases hstop109 : b ≤ 109
  · exact ⟨earlyPairDevice7045_152, 93, 109, by omega, by omega, earlyPairDevice7045_152_ok, by decide +kernel⟩
  by_cases hstop111 : b ≤ 111
  · exact ⟨earlyPairDevice7045_153, 110, 111, by omega, by omega, earlyPairDevice7045_153_ok, by decide +kernel⟩
  by_cases hstop119 : b ≤ 119
  · exact ⟨earlyPairDevice7045_154, 112, 119, by omega, by omega, earlyPairDevice7045_154_ok, by decide +kernel⟩
  by_cases hstop137 : b ≤ 137
  · exact ⟨earlyPairDevice7045_155, 120, 137, by omega, by omega, earlyPairDevice7045_155_ok, by decide +kernel⟩
  by_cases hstop145 : b ≤ 145
  · exact ⟨earlyPairDevice7045_112, 138, 145, by omega, by omega, earlyPairDevice7045_112_ok, by decide +kernel⟩
  by_cases hstop148 : b ≤ 148
  · exact ⟨earlyPairDevice7045_120, 146, 148, by omega, by omega, earlyPairDevice7045_120_ok, by decide +kernel⟩
  by_cases hstop257 : b ≤ 257
  · exact ⟨earlyPairDevice7045_156, 149, 257, by omega, by omega, earlyPairDevice7045_156_ok, by decide +kernel⟩
  exact ⟨earlyPairDevice7045_157, 258, 390, by omega, by omega, earlyPairDevice7045_157_ok, by decide +kernel⟩

theorem projected1761_7_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 1761 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2030)
    (hp : Pencil p 7 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 390)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 32000000000000000 := by
  by_cases hstop100 : a ≤ 100
  · exact range_count hlo hhi hl hh earlyPair7045_1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hstop240 : a ≤ 240
  · exact range_count hlo hhi hl hh earlyPair7045_101 hp ha hpos (by omega) (by omega) hs hz
  by_cases hstop265 : a ≤ 265
  · exact range_count hlo hhi hl hh earlyPair7045_241 hp ha hpos (by omega) (by omega) hs hz
  by_cases hstop290 : a ≤ 290
  · exact range_count hlo hhi hl hh earlyPair7045_266 hp ha hpos (by omega) (by omega) hs hz
  by_cases hstop315 : a ≤ 315
  · exact range_count hlo hhi hl hh earlyPair7045_291 hp ha hpos (by omega) (by omega) hs hz
  by_cases hstop340 : a ≤ 340
  · exact range_count hlo hhi hl hh earlyPair7045_316 hp ha hpos (by omega) (by omega) hs hz
  by_cases hstop365 : a ≤ 365
  · exact range_count hlo hhi hl hh earlyPair7045_341 hp ha hpos (by omega) (by omega) hs hz
  exact range_count hlo hhi hl hh earlyPair7045_366 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected1761_7_7045

end Koala7039.Projection
