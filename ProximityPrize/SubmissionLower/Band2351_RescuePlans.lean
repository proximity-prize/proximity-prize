import ProximityPrize.SubmissionLower.Band2351_RescuePlansE1
import ProximityPrize.SubmissionLower.Band2351_RescuePlansE2
import ProximityPrize.SubmissionLower.Band2351_RescuePlansE3
import ProximityPrize.SubmissionLower.Band2351_RescuePlansN1
import ProximityPrize.SubmissionLower.Band2351_RescuePlansN2
import ProximityPrize.SubmissionLower.Band2351_RescuePlansN3
import ProximityPrize.SubmissionLower.Band2351_RescuePlansN4

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescuePlans
open B2351
open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open Koala6976.Band2351.RescueSpecsCore (NormalSpec EarlySpec early_card_of_spec normal_piece_of_spec)
open Koala6976.Band2351.NormalMerge (NormalPiece)
open B2351.Lower6960.Far6969RescueGeometry (Model Family word)
open scoped Classical

abbrev numEarly : ℕ := 5331
def earlyBatch (b : ℕ) : List EarlyEntry :=
  match b with
  | 0 => RescuePlansE1.eBatch_0
  | 1 => RescuePlansE1.eBatch_1
  | 2 => RescuePlansE1.eBatch_2
  | 3 => RescuePlansE1.eBatch_3
  | 4 => RescuePlansE1.eBatch_4
  | 5 => RescuePlansE1.eBatch_5
  | 6 => RescuePlansE1.eBatch_6
  | 7 => RescuePlansE1.eBatch_7
  | 8 => RescuePlansE1.eBatch_8
  | 9 => RescuePlansE1.eBatch_9
  | 10 => RescuePlansE1.eBatch_10
  | 11 => RescuePlansE1.eBatch_11
  | 12 => RescuePlansE1.eBatch_12
  | 13 => RescuePlansE1.eBatch_13
  | 14 => RescuePlansE1.eBatch_14
  | 15 => RescuePlansE1.eBatch_15
  | 16 => RescuePlansE1.eBatch_16
  | 17 => RescuePlansE1.eBatch_17
  | 18 => RescuePlansE1.eBatch_18
  | 19 => RescuePlansE1.eBatch_19
  | 20 => RescuePlansE1.eBatch_20
  | 21 => RescuePlansE1.eBatch_21
  | 22 => RescuePlansE1.eBatch_22
  | 23 => RescuePlansE1.eBatch_23
  | 24 => RescuePlansE1.eBatch_24
  | 25 => RescuePlansE1.eBatch_25
  | 26 => RescuePlansE1.eBatch_26
  | 27 => RescuePlansE1.eBatch_27
  | 28 => RescuePlansE1.eBatch_28
  | 29 => RescuePlansE1.eBatch_29
  | 30 => RescuePlansE1.eBatch_30
  | 31 => RescuePlansE1.eBatch_31
  | 32 => RescuePlansE1.eBatch_32
  | 33 => RescuePlansE1.eBatch_33
  | 34 => RescuePlansE1.eBatch_34
  | 35 => RescuePlansE1.eBatch_35
  | 36 => RescuePlansE1.eBatch_36
  | 37 => RescuePlansE1.eBatch_37
  | 38 => RescuePlansE1.eBatch_38
  | 39 => RescuePlansE1.eBatch_39
  | 40 => RescuePlansE1.eBatch_40
  | 41 => RescuePlansE1.eBatch_41
  | 42 => RescuePlansE1.eBatch_42
  | 43 => RescuePlansE1.eBatch_43
  | 44 => RescuePlansE1.eBatch_44
  | 45 => RescuePlansE1.eBatch_45
  | 46 => RescuePlansE1.eBatch_46
  | 47 => RescuePlansE1.eBatch_47
  | 48 => RescuePlansE1.eBatch_48
  | 49 => RescuePlansE1.eBatch_49
  | 50 => RescuePlansE1.eBatch_50
  | 51 => RescuePlansE1.eBatch_51
  | 52 => RescuePlansE1.eBatch_52
  | 53 => RescuePlansE1.eBatch_53
  | 54 => RescuePlansE1.eBatch_54
  | 55 => RescuePlansE1.eBatch_55
  | 56 => RescuePlansE1.eBatch_56
  | 57 => RescuePlansE1.eBatch_57
  | 58 => RescuePlansE1.eBatch_58
  | 59 => RescuePlansE1.eBatch_59
  | 60 => RescuePlansE2.eBatch_60
  | 61 => RescuePlansE2.eBatch_61
  | 62 => RescuePlansE2.eBatch_62
  | 63 => RescuePlansE2.eBatch_63
  | 64 => RescuePlansE2.eBatch_64
  | 65 => RescuePlansE2.eBatch_65
  | 66 => RescuePlansE2.eBatch_66
  | 67 => RescuePlansE2.eBatch_67
  | 68 => RescuePlansE2.eBatch_68
  | 69 => RescuePlansE2.eBatch_69
  | 70 => RescuePlansE2.eBatch_70
  | 71 => RescuePlansE2.eBatch_71
  | 72 => RescuePlansE2.eBatch_72
  | 73 => RescuePlansE2.eBatch_73
  | 74 => RescuePlansE2.eBatch_74
  | 75 => RescuePlansE2.eBatch_75
  | 76 => RescuePlansE2.eBatch_76
  | 77 => RescuePlansE2.eBatch_77
  | 78 => RescuePlansE2.eBatch_78
  | 79 => RescuePlansE2.eBatch_79
  | 80 => RescuePlansE2.eBatch_80
  | 81 => RescuePlansE2.eBatch_81
  | 82 => RescuePlansE2.eBatch_82
  | 83 => RescuePlansE2.eBatch_83
  | 84 => RescuePlansE2.eBatch_84
  | 85 => RescuePlansE2.eBatch_85
  | 86 => RescuePlansE2.eBatch_86
  | 87 => RescuePlansE2.eBatch_87
  | 88 => RescuePlansE2.eBatch_88
  | 89 => RescuePlansE2.eBatch_89
  | 90 => RescuePlansE2.eBatch_90
  | 91 => RescuePlansE2.eBatch_91
  | 92 => RescuePlansE2.eBatch_92
  | 93 => RescuePlansE2.eBatch_93
  | 94 => RescuePlansE2.eBatch_94
  | 95 => RescuePlansE2.eBatch_95
  | 96 => RescuePlansE2.eBatch_96
  | 97 => RescuePlansE2.eBatch_97
  | 98 => RescuePlansE2.eBatch_98
  | 99 => RescuePlansE2.eBatch_99
  | 100 => RescuePlansE2.eBatch_100
  | 101 => RescuePlansE2.eBatch_101
  | 102 => RescuePlansE2.eBatch_102
  | 103 => RescuePlansE2.eBatch_103
  | 104 => RescuePlansE2.eBatch_104
  | 105 => RescuePlansE2.eBatch_105
  | 106 => RescuePlansE2.eBatch_106
  | 107 => RescuePlansE2.eBatch_107
  | 108 => RescuePlansE2.eBatch_108
  | 109 => RescuePlansE2.eBatch_109
  | 110 => RescuePlansE2.eBatch_110
  | 111 => RescuePlansE2.eBatch_111
  | 112 => RescuePlansE2.eBatch_112
  | 113 => RescuePlansE2.eBatch_113
  | 114 => RescuePlansE2.eBatch_114
  | 115 => RescuePlansE2.eBatch_115
  | 116 => RescuePlansE2.eBatch_116
  | 117 => RescuePlansE2.eBatch_117
  | 118 => RescuePlansE2.eBatch_118
  | 119 => RescuePlansE2.eBatch_119
  | 120 => RescuePlansE3.eBatch_120
  | 121 => RescuePlansE3.eBatch_121
  | 122 => RescuePlansE3.eBatch_122
  | 123 => RescuePlansE3.eBatch_123
  | 124 => RescuePlansE3.eBatch_124
  | 125 => RescuePlansE3.eBatch_125
  | 126 => RescuePlansE3.eBatch_126
  | 127 => RescuePlansE3.eBatch_127
  | 128 => RescuePlansE3.eBatch_128
  | 129 => RescuePlansE3.eBatch_129
  | 130 => RescuePlansE3.eBatch_130
  | 131 => RescuePlansE3.eBatch_131
  | 132 => RescuePlansE3.eBatch_132
  | 133 => RescuePlansE3.eBatch_133
  | 134 => RescuePlansE3.eBatch_134
  | 135 => RescuePlansE3.eBatch_135
  | 136 => RescuePlansE3.eBatch_136
  | 137 => RescuePlansE3.eBatch_137
  | 138 => RescuePlansE3.eBatch_138
  | 139 => RescuePlansE3.eBatch_139
  | 140 => RescuePlansE3.eBatch_140
  | 141 => RescuePlansE3.eBatch_141
  | 142 => RescuePlansE3.eBatch_142
  | 143 => RescuePlansE3.eBatch_143
  | 144 => RescuePlansE3.eBatch_144
  | 145 => RescuePlansE3.eBatch_145
  | 146 => RescuePlansE3.eBatch_146
  | 147 => RescuePlansE3.eBatch_147
  | 148 => RescuePlansE3.eBatch_148
  | 149 => RescuePlansE3.eBatch_149
  | 150 => RescuePlansE3.eBatch_150
  | 151 => RescuePlansE3.eBatch_151
  | 152 => RescuePlansE3.eBatch_152
  | 153 => RescuePlansE3.eBatch_153
  | 154 => RescuePlansE3.eBatch_154
  | 155 => RescuePlansE3.eBatch_155
  | 156 => RescuePlansE3.eBatch_156
  | 157 => RescuePlansE3.eBatch_157
  | 158 => RescuePlansE3.eBatch_158
  | 159 => RescuePlansE3.eBatch_159
  | 160 => RescuePlansE3.eBatch_160
  | 161 => RescuePlansE3.eBatch_161
  | 162 => RescuePlansE3.eBatch_162
  | 163 => RescuePlansE3.eBatch_163
  | 164 => RescuePlansE3.eBatch_164
  | 165 => RescuePlansE3.eBatch_165
  | 166 => RescuePlansE3.eBatch_166
  | _ => []

def earlyAt (idx : ℕ) : EarlyEntry := (earlyBatch (idx / 32)).getD (idx % 32) dummyEarly

theorem earlyAt_ok (idx : ℕ) (h : idx < 5331) : (earlyAt idx).ok = true := by
  have hb : idx / 32 < 167 := by omega
  unfold earlyAt
  set b := idx / 32; set r := idx % 32
  have hr : r < (earlyBatch b).length := by
    have hlen : (earlyBatch b).length = if b < 166 then 32 else 19 := by
      interval_cases b <;> rfl
    rw [hlen]; split_ifs <;> omega
  have hmem : (earlyBatch b).getD r dummyEarly ∈ earlyBatch b := by simp [List.getD, hr]
  have hall : (earlyBatch b).all EarlyEntry.ok = true := by
    interval_cases b
    · exact RescuePlansE1.eBatch_0_ok
    · exact RescuePlansE1.eBatch_1_ok
    · exact RescuePlansE1.eBatch_2_ok
    · exact RescuePlansE1.eBatch_3_ok
    · exact RescuePlansE1.eBatch_4_ok
    · exact RescuePlansE1.eBatch_5_ok
    · exact RescuePlansE1.eBatch_6_ok
    · exact RescuePlansE1.eBatch_7_ok
    · exact RescuePlansE1.eBatch_8_ok
    · exact RescuePlansE1.eBatch_9_ok
    · exact RescuePlansE1.eBatch_10_ok
    · exact RescuePlansE1.eBatch_11_ok
    · exact RescuePlansE1.eBatch_12_ok
    · exact RescuePlansE1.eBatch_13_ok
    · exact RescuePlansE1.eBatch_14_ok
    · exact RescuePlansE1.eBatch_15_ok
    · exact RescuePlansE1.eBatch_16_ok
    · exact RescuePlansE1.eBatch_17_ok
    · exact RescuePlansE1.eBatch_18_ok
    · exact RescuePlansE1.eBatch_19_ok
    · exact RescuePlansE1.eBatch_20_ok
    · exact RescuePlansE1.eBatch_21_ok
    · exact RescuePlansE1.eBatch_22_ok
    · exact RescuePlansE1.eBatch_23_ok
    · exact RescuePlansE1.eBatch_24_ok
    · exact RescuePlansE1.eBatch_25_ok
    · exact RescuePlansE1.eBatch_26_ok
    · exact RescuePlansE1.eBatch_27_ok
    · exact RescuePlansE1.eBatch_28_ok
    · exact RescuePlansE1.eBatch_29_ok
    · exact RescuePlansE1.eBatch_30_ok
    · exact RescuePlansE1.eBatch_31_ok
    · exact RescuePlansE1.eBatch_32_ok
    · exact RescuePlansE1.eBatch_33_ok
    · exact RescuePlansE1.eBatch_34_ok
    · exact RescuePlansE1.eBatch_35_ok
    · exact RescuePlansE1.eBatch_36_ok
    · exact RescuePlansE1.eBatch_37_ok
    · exact RescuePlansE1.eBatch_38_ok
    · exact RescuePlansE1.eBatch_39_ok
    · exact RescuePlansE1.eBatch_40_ok
    · exact RescuePlansE1.eBatch_41_ok
    · exact RescuePlansE1.eBatch_42_ok
    · exact RescuePlansE1.eBatch_43_ok
    · exact RescuePlansE1.eBatch_44_ok
    · exact RescuePlansE1.eBatch_45_ok
    · exact RescuePlansE1.eBatch_46_ok
    · exact RescuePlansE1.eBatch_47_ok
    · exact RescuePlansE1.eBatch_48_ok
    · exact RescuePlansE1.eBatch_49_ok
    · exact RescuePlansE1.eBatch_50_ok
    · exact RescuePlansE1.eBatch_51_ok
    · exact RescuePlansE1.eBatch_52_ok
    · exact RescuePlansE1.eBatch_53_ok
    · exact RescuePlansE1.eBatch_54_ok
    · exact RescuePlansE1.eBatch_55_ok
    · exact RescuePlansE1.eBatch_56_ok
    · exact RescuePlansE1.eBatch_57_ok
    · exact RescuePlansE1.eBatch_58_ok
    · exact RescuePlansE1.eBatch_59_ok
    · exact RescuePlansE2.eBatch_60_ok
    · exact RescuePlansE2.eBatch_61_ok
    · exact RescuePlansE2.eBatch_62_ok
    · exact RescuePlansE2.eBatch_63_ok
    · exact RescuePlansE2.eBatch_64_ok
    · exact RescuePlansE2.eBatch_65_ok
    · exact RescuePlansE2.eBatch_66_ok
    · exact RescuePlansE2.eBatch_67_ok
    · exact RescuePlansE2.eBatch_68_ok
    · exact RescuePlansE2.eBatch_69_ok
    · exact RescuePlansE2.eBatch_70_ok
    · exact RescuePlansE2.eBatch_71_ok
    · exact RescuePlansE2.eBatch_72_ok
    · exact RescuePlansE2.eBatch_73_ok
    · exact RescuePlansE2.eBatch_74_ok
    · exact RescuePlansE2.eBatch_75_ok
    · exact RescuePlansE2.eBatch_76_ok
    · exact RescuePlansE2.eBatch_77_ok
    · exact RescuePlansE2.eBatch_78_ok
    · exact RescuePlansE2.eBatch_79_ok
    · exact RescuePlansE2.eBatch_80_ok
    · exact RescuePlansE2.eBatch_81_ok
    · exact RescuePlansE2.eBatch_82_ok
    · exact RescuePlansE2.eBatch_83_ok
    · exact RescuePlansE2.eBatch_84_ok
    · exact RescuePlansE2.eBatch_85_ok
    · exact RescuePlansE2.eBatch_86_ok
    · exact RescuePlansE2.eBatch_87_ok
    · exact RescuePlansE2.eBatch_88_ok
    · exact RescuePlansE2.eBatch_89_ok
    · exact RescuePlansE2.eBatch_90_ok
    · exact RescuePlansE2.eBatch_91_ok
    · exact RescuePlansE2.eBatch_92_ok
    · exact RescuePlansE2.eBatch_93_ok
    · exact RescuePlansE2.eBatch_94_ok
    · exact RescuePlansE2.eBatch_95_ok
    · exact RescuePlansE2.eBatch_96_ok
    · exact RescuePlansE2.eBatch_97_ok
    · exact RescuePlansE2.eBatch_98_ok
    · exact RescuePlansE2.eBatch_99_ok
    · exact RescuePlansE2.eBatch_100_ok
    · exact RescuePlansE2.eBatch_101_ok
    · exact RescuePlansE2.eBatch_102_ok
    · exact RescuePlansE2.eBatch_103_ok
    · exact RescuePlansE2.eBatch_104_ok
    · exact RescuePlansE2.eBatch_105_ok
    · exact RescuePlansE2.eBatch_106_ok
    · exact RescuePlansE2.eBatch_107_ok
    · exact RescuePlansE2.eBatch_108_ok
    · exact RescuePlansE2.eBatch_109_ok
    · exact RescuePlansE2.eBatch_110_ok
    · exact RescuePlansE2.eBatch_111_ok
    · exact RescuePlansE2.eBatch_112_ok
    · exact RescuePlansE2.eBatch_113_ok
    · exact RescuePlansE2.eBatch_114_ok
    · exact RescuePlansE2.eBatch_115_ok
    · exact RescuePlansE2.eBatch_116_ok
    · exact RescuePlansE2.eBatch_117_ok
    · exact RescuePlansE2.eBatch_118_ok
    · exact RescuePlansE2.eBatch_119_ok
    · exact RescuePlansE3.eBatch_120_ok
    · exact RescuePlansE3.eBatch_121_ok
    · exact RescuePlansE3.eBatch_122_ok
    · exact RescuePlansE3.eBatch_123_ok
    · exact RescuePlansE3.eBatch_124_ok
    · exact RescuePlansE3.eBatch_125_ok
    · exact RescuePlansE3.eBatch_126_ok
    · exact RescuePlansE3.eBatch_127_ok
    · exact RescuePlansE3.eBatch_128_ok
    · exact RescuePlansE3.eBatch_129_ok
    · exact RescuePlansE3.eBatch_130_ok
    · exact RescuePlansE3.eBatch_131_ok
    · exact RescuePlansE3.eBatch_132_ok
    · exact RescuePlansE3.eBatch_133_ok
    · exact RescuePlansE3.eBatch_134_ok
    · exact RescuePlansE3.eBatch_135_ok
    · exact RescuePlansE3.eBatch_136_ok
    · exact RescuePlansE3.eBatch_137_ok
    · exact RescuePlansE3.eBatch_138_ok
    · exact RescuePlansE3.eBatch_139_ok
    · exact RescuePlansE3.eBatch_140_ok
    · exact RescuePlansE3.eBatch_141_ok
    · exact RescuePlansE3.eBatch_142_ok
    · exact RescuePlansE3.eBatch_143_ok
    · exact RescuePlansE3.eBatch_144_ok
    · exact RescuePlansE3.eBatch_145_ok
    · exact RescuePlansE3.eBatch_146_ok
    · exact RescuePlansE3.eBatch_147_ok
    · exact RescuePlansE3.eBatch_148_ok
    · exact RescuePlansE3.eBatch_149_ok
    · exact RescuePlansE3.eBatch_150_ok
    · exact RescuePlansE3.eBatch_151_ok
    · exact RescuePlansE3.eBatch_152_ok
    · exact RescuePlansE3.eBatch_153_ok
    · exact RescuePlansE3.eBatch_154_ok
    · exact RescuePlansE3.eBatch_155_ok
    · exact RescuePlansE3.eBatch_156_ok
    · exact RescuePlansE3.eBatch_157_ok
    · exact RescuePlansE3.eBatch_158_ok
    · exact RescuePlansE3.eBatch_159_ok
    · exact RescuePlansE3.eBatch_160_ok
    · exact RescuePlansE3.eBatch_161_ok
    · exact RescuePlansE3.eBatch_162_ok
    · exact RescuePlansE3.eBatch_163_ok
    · exact RescuePlansE3.eBatch_164_ok
    · exact RescuePlansE3.eBatch_165_ok
    · exact RescuePlansE3.eBatch_166_ok
  exact List.all_eq_true.mp hall _ hmem

abbrev numNorm : ℕ := 8799
def normBatch (b : ℕ) : List NormalEntry :=
  match b with
  | 0 => RescuePlansN1.nBatch_0
  | 1 => RescuePlansN1.nBatch_1
  | 2 => RescuePlansN1.nBatch_2
  | 3 => RescuePlansN1.nBatch_3
  | 4 => RescuePlansN1.nBatch_4
  | 5 => RescuePlansN1.nBatch_5
  | 6 => RescuePlansN1.nBatch_6
  | 7 => RescuePlansN1.nBatch_7
  | 8 => RescuePlansN1.nBatch_8
  | 9 => RescuePlansN1.nBatch_9
  | 10 => RescuePlansN1.nBatch_10
  | 11 => RescuePlansN1.nBatch_11
  | 12 => RescuePlansN1.nBatch_12
  | 13 => RescuePlansN1.nBatch_13
  | 14 => RescuePlansN1.nBatch_14
  | 15 => RescuePlansN1.nBatch_15
  | 16 => RescuePlansN1.nBatch_16
  | 17 => RescuePlansN1.nBatch_17
  | 18 => RescuePlansN1.nBatch_18
  | 19 => RescuePlansN1.nBatch_19
  | 20 => RescuePlansN1.nBatch_20
  | 21 => RescuePlansN1.nBatch_21
  | 22 => RescuePlansN1.nBatch_22
  | 23 => RescuePlansN1.nBatch_23
  | 24 => RescuePlansN1.nBatch_24
  | 25 => RescuePlansN1.nBatch_25
  | 26 => RescuePlansN1.nBatch_26
  | 27 => RescuePlansN1.nBatch_27
  | 28 => RescuePlansN1.nBatch_28
  | 29 => RescuePlansN1.nBatch_29
  | 30 => RescuePlansN1.nBatch_30
  | 31 => RescuePlansN1.nBatch_31
  | 32 => RescuePlansN1.nBatch_32
  | 33 => RescuePlansN1.nBatch_33
  | 34 => RescuePlansN1.nBatch_34
  | 35 => RescuePlansN1.nBatch_35
  | 36 => RescuePlansN1.nBatch_36
  | 37 => RescuePlansN1.nBatch_37
  | 38 => RescuePlansN1.nBatch_38
  | 39 => RescuePlansN1.nBatch_39
  | 40 => RescuePlansN1.nBatch_40
  | 41 => RescuePlansN1.nBatch_41
  | 42 => RescuePlansN1.nBatch_42
  | 43 => RescuePlansN1.nBatch_43
  | 44 => RescuePlansN1.nBatch_44
  | 45 => RescuePlansN1.nBatch_45
  | 46 => RescuePlansN1.nBatch_46
  | 47 => RescuePlansN1.nBatch_47
  | 48 => RescuePlansN1.nBatch_48
  | 49 => RescuePlansN1.nBatch_49
  | 50 => RescuePlansN1.nBatch_50
  | 51 => RescuePlansN1.nBatch_51
  | 52 => RescuePlansN1.nBatch_52
  | 53 => RescuePlansN1.nBatch_53
  | 54 => RescuePlansN1.nBatch_54
  | 55 => RescuePlansN1.nBatch_55
  | 56 => RescuePlansN1.nBatch_56
  | 57 => RescuePlansN1.nBatch_57
  | 58 => RescuePlansN1.nBatch_58
  | 59 => RescuePlansN1.nBatch_59
  | 60 => RescuePlansN1.nBatch_60
  | 61 => RescuePlansN1.nBatch_61
  | 62 => RescuePlansN1.nBatch_62
  | 63 => RescuePlansN1.nBatch_63
  | 64 => RescuePlansN1.nBatch_64
  | 65 => RescuePlansN1.nBatch_65
  | 66 => RescuePlansN1.nBatch_66
  | 67 => RescuePlansN1.nBatch_67
  | 68 => RescuePlansN2.nBatch_68
  | 69 => RescuePlansN2.nBatch_69
  | 70 => RescuePlansN2.nBatch_70
  | 71 => RescuePlansN2.nBatch_71
  | 72 => RescuePlansN2.nBatch_72
  | 73 => RescuePlansN2.nBatch_73
  | 74 => RescuePlansN2.nBatch_74
  | 75 => RescuePlansN2.nBatch_75
  | 76 => RescuePlansN2.nBatch_76
  | 77 => RescuePlansN2.nBatch_77
  | 78 => RescuePlansN2.nBatch_78
  | 79 => RescuePlansN2.nBatch_79
  | 80 => RescuePlansN2.nBatch_80
  | 81 => RescuePlansN2.nBatch_81
  | 82 => RescuePlansN2.nBatch_82
  | 83 => RescuePlansN2.nBatch_83
  | 84 => RescuePlansN2.nBatch_84
  | 85 => RescuePlansN2.nBatch_85
  | 86 => RescuePlansN2.nBatch_86
  | 87 => RescuePlansN2.nBatch_87
  | 88 => RescuePlansN2.nBatch_88
  | 89 => RescuePlansN2.nBatch_89
  | 90 => RescuePlansN2.nBatch_90
  | 91 => RescuePlansN2.nBatch_91
  | 92 => RescuePlansN2.nBatch_92
  | 93 => RescuePlansN2.nBatch_93
  | 94 => RescuePlansN2.nBatch_94
  | 95 => RescuePlansN2.nBatch_95
  | 96 => RescuePlansN2.nBatch_96
  | 97 => RescuePlansN2.nBatch_97
  | 98 => RescuePlansN2.nBatch_98
  | 99 => RescuePlansN2.nBatch_99
  | 100 => RescuePlansN2.nBatch_100
  | 101 => RescuePlansN2.nBatch_101
  | 102 => RescuePlansN2.nBatch_102
  | 103 => RescuePlansN2.nBatch_103
  | 104 => RescuePlansN2.nBatch_104
  | 105 => RescuePlansN2.nBatch_105
  | 106 => RescuePlansN2.nBatch_106
  | 107 => RescuePlansN2.nBatch_107
  | 108 => RescuePlansN2.nBatch_108
  | 109 => RescuePlansN2.nBatch_109
  | 110 => RescuePlansN2.nBatch_110
  | 111 => RescuePlansN2.nBatch_111
  | 112 => RescuePlansN2.nBatch_112
  | 113 => RescuePlansN2.nBatch_113
  | 114 => RescuePlansN2.nBatch_114
  | 115 => RescuePlansN2.nBatch_115
  | 116 => RescuePlansN2.nBatch_116
  | 117 => RescuePlansN2.nBatch_117
  | 118 => RescuePlansN2.nBatch_118
  | 119 => RescuePlansN2.nBatch_119
  | 120 => RescuePlansN2.nBatch_120
  | 121 => RescuePlansN2.nBatch_121
  | 122 => RescuePlansN2.nBatch_122
  | 123 => RescuePlansN2.nBatch_123
  | 124 => RescuePlansN2.nBatch_124
  | 125 => RescuePlansN2.nBatch_125
  | 126 => RescuePlansN2.nBatch_126
  | 127 => RescuePlansN2.nBatch_127
  | 128 => RescuePlansN2.nBatch_128
  | 129 => RescuePlansN2.nBatch_129
  | 130 => RescuePlansN2.nBatch_130
  | 131 => RescuePlansN2.nBatch_131
  | 132 => RescuePlansN2.nBatch_132
  | 133 => RescuePlansN2.nBatch_133
  | 134 => RescuePlansN2.nBatch_134
  | 135 => RescuePlansN2.nBatch_135
  | 136 => RescuePlansN3.nBatch_136
  | 137 => RescuePlansN3.nBatch_137
  | 138 => RescuePlansN3.nBatch_138
  | 139 => RescuePlansN3.nBatch_139
  | 140 => RescuePlansN3.nBatch_140
  | 141 => RescuePlansN3.nBatch_141
  | 142 => RescuePlansN3.nBatch_142
  | 143 => RescuePlansN3.nBatch_143
  | 144 => RescuePlansN3.nBatch_144
  | 145 => RescuePlansN3.nBatch_145
  | 146 => RescuePlansN3.nBatch_146
  | 147 => RescuePlansN3.nBatch_147
  | 148 => RescuePlansN3.nBatch_148
  | 149 => RescuePlansN3.nBatch_149
  | 150 => RescuePlansN3.nBatch_150
  | 151 => RescuePlansN3.nBatch_151
  | 152 => RescuePlansN3.nBatch_152
  | 153 => RescuePlansN3.nBatch_153
  | 154 => RescuePlansN3.nBatch_154
  | 155 => RescuePlansN3.nBatch_155
  | 156 => RescuePlansN3.nBatch_156
  | 157 => RescuePlansN3.nBatch_157
  | 158 => RescuePlansN3.nBatch_158
  | 159 => RescuePlansN3.nBatch_159
  | 160 => RescuePlansN3.nBatch_160
  | 161 => RescuePlansN3.nBatch_161
  | 162 => RescuePlansN3.nBatch_162
  | 163 => RescuePlansN3.nBatch_163
  | 164 => RescuePlansN3.nBatch_164
  | 165 => RescuePlansN3.nBatch_165
  | 166 => RescuePlansN3.nBatch_166
  | 167 => RescuePlansN3.nBatch_167
  | 168 => RescuePlansN3.nBatch_168
  | 169 => RescuePlansN3.nBatch_169
  | 170 => RescuePlansN3.nBatch_170
  | 171 => RescuePlansN3.nBatch_171
  | 172 => RescuePlansN3.nBatch_172
  | 173 => RescuePlansN3.nBatch_173
  | 174 => RescuePlansN3.nBatch_174
  | 175 => RescuePlansN3.nBatch_175
  | 176 => RescuePlansN3.nBatch_176
  | 177 => RescuePlansN3.nBatch_177
  | 178 => RescuePlansN3.nBatch_178
  | 179 => RescuePlansN3.nBatch_179
  | 180 => RescuePlansN3.nBatch_180
  | 181 => RescuePlansN3.nBatch_181
  | 182 => RescuePlansN3.nBatch_182
  | 183 => RescuePlansN3.nBatch_183
  | 184 => RescuePlansN3.nBatch_184
  | 185 => RescuePlansN3.nBatch_185
  | 186 => RescuePlansN3.nBatch_186
  | 187 => RescuePlansN3.nBatch_187
  | 188 => RescuePlansN3.nBatch_188
  | 189 => RescuePlansN3.nBatch_189
  | 190 => RescuePlansN3.nBatch_190
  | 191 => RescuePlansN3.nBatch_191
  | 192 => RescuePlansN3.nBatch_192
  | 193 => RescuePlansN3.nBatch_193
  | 194 => RescuePlansN3.nBatch_194
  | 195 => RescuePlansN3.nBatch_195
  | 196 => RescuePlansN3.nBatch_196
  | 197 => RescuePlansN3.nBatch_197
  | 198 => RescuePlansN3.nBatch_198
  | 199 => RescuePlansN3.nBatch_199
  | 200 => RescuePlansN3.nBatch_200
  | 201 => RescuePlansN3.nBatch_201
  | 202 => RescuePlansN3.nBatch_202
  | 203 => RescuePlansN3.nBatch_203
  | 204 => RescuePlansN4.nBatch_204
  | 205 => RescuePlansN4.nBatch_205
  | 206 => RescuePlansN4.nBatch_206
  | 207 => RescuePlansN4.nBatch_207
  | 208 => RescuePlansN4.nBatch_208
  | 209 => RescuePlansN4.nBatch_209
  | 210 => RescuePlansN4.nBatch_210
  | 211 => RescuePlansN4.nBatch_211
  | 212 => RescuePlansN4.nBatch_212
  | 213 => RescuePlansN4.nBatch_213
  | 214 => RescuePlansN4.nBatch_214
  | 215 => RescuePlansN4.nBatch_215
  | 216 => RescuePlansN4.nBatch_216
  | 217 => RescuePlansN4.nBatch_217
  | 218 => RescuePlansN4.nBatch_218
  | 219 => RescuePlansN4.nBatch_219
  | 220 => RescuePlansN4.nBatch_220
  | 221 => RescuePlansN4.nBatch_221
  | 222 => RescuePlansN4.nBatch_222
  | 223 => RescuePlansN4.nBatch_223
  | 224 => RescuePlansN4.nBatch_224
  | 225 => RescuePlansN4.nBatch_225
  | 226 => RescuePlansN4.nBatch_226
  | 227 => RescuePlansN4.nBatch_227
  | 228 => RescuePlansN4.nBatch_228
  | 229 => RescuePlansN4.nBatch_229
  | 230 => RescuePlansN4.nBatch_230
  | 231 => RescuePlansN4.nBatch_231
  | 232 => RescuePlansN4.nBatch_232
  | 233 => RescuePlansN4.nBatch_233
  | 234 => RescuePlansN4.nBatch_234
  | 235 => RescuePlansN4.nBatch_235
  | 236 => RescuePlansN4.nBatch_236
  | 237 => RescuePlansN4.nBatch_237
  | 238 => RescuePlansN4.nBatch_238
  | 239 => RescuePlansN4.nBatch_239
  | 240 => RescuePlansN4.nBatch_240
  | 241 => RescuePlansN4.nBatch_241
  | 242 => RescuePlansN4.nBatch_242
  | 243 => RescuePlansN4.nBatch_243
  | 244 => RescuePlansN4.nBatch_244
  | 245 => RescuePlansN4.nBatch_245
  | 246 => RescuePlansN4.nBatch_246
  | 247 => RescuePlansN4.nBatch_247
  | 248 => RescuePlansN4.nBatch_248
  | 249 => RescuePlansN4.nBatch_249
  | 250 => RescuePlansN4.nBatch_250
  | 251 => RescuePlansN4.nBatch_251
  | 252 => RescuePlansN4.nBatch_252
  | 253 => RescuePlansN4.nBatch_253
  | 254 => RescuePlansN4.nBatch_254
  | 255 => RescuePlansN4.nBatch_255
  | 256 => RescuePlansN4.nBatch_256
  | 257 => RescuePlansN4.nBatch_257
  | 258 => RescuePlansN4.nBatch_258
  | 259 => RescuePlansN4.nBatch_259
  | 260 => RescuePlansN4.nBatch_260
  | 261 => RescuePlansN4.nBatch_261
  | 262 => RescuePlansN4.nBatch_262
  | 263 => RescuePlansN4.nBatch_263
  | 264 => RescuePlansN4.nBatch_264
  | 265 => RescuePlansN4.nBatch_265
  | 266 => RescuePlansN4.nBatch_266
  | 267 => RescuePlansN4.nBatch_267
  | 268 => RescuePlansN4.nBatch_268
  | 269 => RescuePlansN4.nBatch_269
  | 270 => RescuePlansN4.nBatch_270
  | 271 => RescuePlansN4.nBatch_271
  | 272 => RescuePlansN4.nBatch_272
  | 273 => RescuePlansN4.nBatch_273
  | 274 => RescuePlansN4.nBatch_274
  | _ => []

def normAt (idx : ℕ) : NormalEntry := (normBatch (idx / 32)).getD (idx % 32) dummyNorm

theorem normAt_ok (idx : ℕ) (h : idx < 8799) : (normAt idx).ok = true := by
  have hb : idx / 32 < 275 := by omega
  unfold normAt
  set b := idx / 32; set r := idx % 32
  have hr : r < (normBatch b).length := by
    have hlen : (normBatch b).length = if b < 274 then 32 else 31 := by
      interval_cases b <;> rfl
    rw [hlen]; split_ifs <;> omega
  have hmem : (normBatch b).getD r dummyNorm ∈ normBatch b := by simp [List.getD, hr]
  have hall : (normBatch b).all NormalEntry.ok = true := by
    interval_cases b
    · exact RescuePlansN1.nBatch_0_ok
    · exact RescuePlansN1.nBatch_1_ok
    · exact RescuePlansN1.nBatch_2_ok
    · exact RescuePlansN1.nBatch_3_ok
    · exact RescuePlansN1.nBatch_4_ok
    · exact RescuePlansN1.nBatch_5_ok
    · exact RescuePlansN1.nBatch_6_ok
    · exact RescuePlansN1.nBatch_7_ok
    · exact RescuePlansN1.nBatch_8_ok
    · exact RescuePlansN1.nBatch_9_ok
    · exact RescuePlansN1.nBatch_10_ok
    · exact RescuePlansN1.nBatch_11_ok
    · exact RescuePlansN1.nBatch_12_ok
    · exact RescuePlansN1.nBatch_13_ok
    · exact RescuePlansN1.nBatch_14_ok
    · exact RescuePlansN1.nBatch_15_ok
    · exact RescuePlansN1.nBatch_16_ok
    · exact RescuePlansN1.nBatch_17_ok
    · exact RescuePlansN1.nBatch_18_ok
    · exact RescuePlansN1.nBatch_19_ok
    · exact RescuePlansN1.nBatch_20_ok
    · exact RescuePlansN1.nBatch_21_ok
    · exact RescuePlansN1.nBatch_22_ok
    · exact RescuePlansN1.nBatch_23_ok
    · exact RescuePlansN1.nBatch_24_ok
    · exact RescuePlansN1.nBatch_25_ok
    · exact RescuePlansN1.nBatch_26_ok
    · exact RescuePlansN1.nBatch_27_ok
    · exact RescuePlansN1.nBatch_28_ok
    · exact RescuePlansN1.nBatch_29_ok
    · exact RescuePlansN1.nBatch_30_ok
    · exact RescuePlansN1.nBatch_31_ok
    · exact RescuePlansN1.nBatch_32_ok
    · exact RescuePlansN1.nBatch_33_ok
    · exact RescuePlansN1.nBatch_34_ok
    · exact RescuePlansN1.nBatch_35_ok
    · exact RescuePlansN1.nBatch_36_ok
    · exact RescuePlansN1.nBatch_37_ok
    · exact RescuePlansN1.nBatch_38_ok
    · exact RescuePlansN1.nBatch_39_ok
    · exact RescuePlansN1.nBatch_40_ok
    · exact RescuePlansN1.nBatch_41_ok
    · exact RescuePlansN1.nBatch_42_ok
    · exact RescuePlansN1.nBatch_43_ok
    · exact RescuePlansN1.nBatch_44_ok
    · exact RescuePlansN1.nBatch_45_ok
    · exact RescuePlansN1.nBatch_46_ok
    · exact RescuePlansN1.nBatch_47_ok
    · exact RescuePlansN1.nBatch_48_ok
    · exact RescuePlansN1.nBatch_49_ok
    · exact RescuePlansN1.nBatch_50_ok
    · exact RescuePlansN1.nBatch_51_ok
    · exact RescuePlansN1.nBatch_52_ok
    · exact RescuePlansN1.nBatch_53_ok
    · exact RescuePlansN1.nBatch_54_ok
    · exact RescuePlansN1.nBatch_55_ok
    · exact RescuePlansN1.nBatch_56_ok
    · exact RescuePlansN1.nBatch_57_ok
    · exact RescuePlansN1.nBatch_58_ok
    · exact RescuePlansN1.nBatch_59_ok
    · exact RescuePlansN1.nBatch_60_ok
    · exact RescuePlansN1.nBatch_61_ok
    · exact RescuePlansN1.nBatch_62_ok
    · exact RescuePlansN1.nBatch_63_ok
    · exact RescuePlansN1.nBatch_64_ok
    · exact RescuePlansN1.nBatch_65_ok
    · exact RescuePlansN1.nBatch_66_ok
    · exact RescuePlansN1.nBatch_67_ok
    · exact RescuePlansN2.nBatch_68_ok
    · exact RescuePlansN2.nBatch_69_ok
    · exact RescuePlansN2.nBatch_70_ok
    · exact RescuePlansN2.nBatch_71_ok
    · exact RescuePlansN2.nBatch_72_ok
    · exact RescuePlansN2.nBatch_73_ok
    · exact RescuePlansN2.nBatch_74_ok
    · exact RescuePlansN2.nBatch_75_ok
    · exact RescuePlansN2.nBatch_76_ok
    · exact RescuePlansN2.nBatch_77_ok
    · exact RescuePlansN2.nBatch_78_ok
    · exact RescuePlansN2.nBatch_79_ok
    · exact RescuePlansN2.nBatch_80_ok
    · exact RescuePlansN2.nBatch_81_ok
    · exact RescuePlansN2.nBatch_82_ok
    · exact RescuePlansN2.nBatch_83_ok
    · exact RescuePlansN2.nBatch_84_ok
    · exact RescuePlansN2.nBatch_85_ok
    · exact RescuePlansN2.nBatch_86_ok
    · exact RescuePlansN2.nBatch_87_ok
    · exact RescuePlansN2.nBatch_88_ok
    · exact RescuePlansN2.nBatch_89_ok
    · exact RescuePlansN2.nBatch_90_ok
    · exact RescuePlansN2.nBatch_91_ok
    · exact RescuePlansN2.nBatch_92_ok
    · exact RescuePlansN2.nBatch_93_ok
    · exact RescuePlansN2.nBatch_94_ok
    · exact RescuePlansN2.nBatch_95_ok
    · exact RescuePlansN2.nBatch_96_ok
    · exact RescuePlansN2.nBatch_97_ok
    · exact RescuePlansN2.nBatch_98_ok
    · exact RescuePlansN2.nBatch_99_ok
    · exact RescuePlansN2.nBatch_100_ok
    · exact RescuePlansN2.nBatch_101_ok
    · exact RescuePlansN2.nBatch_102_ok
    · exact RescuePlansN2.nBatch_103_ok
    · exact RescuePlansN2.nBatch_104_ok
    · exact RescuePlansN2.nBatch_105_ok
    · exact RescuePlansN2.nBatch_106_ok
    · exact RescuePlansN2.nBatch_107_ok
    · exact RescuePlansN2.nBatch_108_ok
    · exact RescuePlansN2.nBatch_109_ok
    · exact RescuePlansN2.nBatch_110_ok
    · exact RescuePlansN2.nBatch_111_ok
    · exact RescuePlansN2.nBatch_112_ok
    · exact RescuePlansN2.nBatch_113_ok
    · exact RescuePlansN2.nBatch_114_ok
    · exact RescuePlansN2.nBatch_115_ok
    · exact RescuePlansN2.nBatch_116_ok
    · exact RescuePlansN2.nBatch_117_ok
    · exact RescuePlansN2.nBatch_118_ok
    · exact RescuePlansN2.nBatch_119_ok
    · exact RescuePlansN2.nBatch_120_ok
    · exact RescuePlansN2.nBatch_121_ok
    · exact RescuePlansN2.nBatch_122_ok
    · exact RescuePlansN2.nBatch_123_ok
    · exact RescuePlansN2.nBatch_124_ok
    · exact RescuePlansN2.nBatch_125_ok
    · exact RescuePlansN2.nBatch_126_ok
    · exact RescuePlansN2.nBatch_127_ok
    · exact RescuePlansN2.nBatch_128_ok
    · exact RescuePlansN2.nBatch_129_ok
    · exact RescuePlansN2.nBatch_130_ok
    · exact RescuePlansN2.nBatch_131_ok
    · exact RescuePlansN2.nBatch_132_ok
    · exact RescuePlansN2.nBatch_133_ok
    · exact RescuePlansN2.nBatch_134_ok
    · exact RescuePlansN2.nBatch_135_ok
    · exact RescuePlansN3.nBatch_136_ok
    · exact RescuePlansN3.nBatch_137_ok
    · exact RescuePlansN3.nBatch_138_ok
    · exact RescuePlansN3.nBatch_139_ok
    · exact RescuePlansN3.nBatch_140_ok
    · exact RescuePlansN3.nBatch_141_ok
    · exact RescuePlansN3.nBatch_142_ok
    · exact RescuePlansN3.nBatch_143_ok
    · exact RescuePlansN3.nBatch_144_ok
    · exact RescuePlansN3.nBatch_145_ok
    · exact RescuePlansN3.nBatch_146_ok
    · exact RescuePlansN3.nBatch_147_ok
    · exact RescuePlansN3.nBatch_148_ok
    · exact RescuePlansN3.nBatch_149_ok
    · exact RescuePlansN3.nBatch_150_ok
    · exact RescuePlansN3.nBatch_151_ok
    · exact RescuePlansN3.nBatch_152_ok
    · exact RescuePlansN3.nBatch_153_ok
    · exact RescuePlansN3.nBatch_154_ok
    · exact RescuePlansN3.nBatch_155_ok
    · exact RescuePlansN3.nBatch_156_ok
    · exact RescuePlansN3.nBatch_157_ok
    · exact RescuePlansN3.nBatch_158_ok
    · exact RescuePlansN3.nBatch_159_ok
    · exact RescuePlansN3.nBatch_160_ok
    · exact RescuePlansN3.nBatch_161_ok
    · exact RescuePlansN3.nBatch_162_ok
    · exact RescuePlansN3.nBatch_163_ok
    · exact RescuePlansN3.nBatch_164_ok
    · exact RescuePlansN3.nBatch_165_ok
    · exact RescuePlansN3.nBatch_166_ok
    · exact RescuePlansN3.nBatch_167_ok
    · exact RescuePlansN3.nBatch_168_ok
    · exact RescuePlansN3.nBatch_169_ok
    · exact RescuePlansN3.nBatch_170_ok
    · exact RescuePlansN3.nBatch_171_ok
    · exact RescuePlansN3.nBatch_172_ok
    · exact RescuePlansN3.nBatch_173_ok
    · exact RescuePlansN3.nBatch_174_ok
    · exact RescuePlansN3.nBatch_175_ok
    · exact RescuePlansN3.nBatch_176_ok
    · exact RescuePlansN3.nBatch_177_ok
    · exact RescuePlansN3.nBatch_178_ok
    · exact RescuePlansN3.nBatch_179_ok
    · exact RescuePlansN3.nBatch_180_ok
    · exact RescuePlansN3.nBatch_181_ok
    · exact RescuePlansN3.nBatch_182_ok
    · exact RescuePlansN3.nBatch_183_ok
    · exact RescuePlansN3.nBatch_184_ok
    · exact RescuePlansN3.nBatch_185_ok
    · exact RescuePlansN3.nBatch_186_ok
    · exact RescuePlansN3.nBatch_187_ok
    · exact RescuePlansN3.nBatch_188_ok
    · exact RescuePlansN3.nBatch_189_ok
    · exact RescuePlansN3.nBatch_190_ok
    · exact RescuePlansN3.nBatch_191_ok
    · exact RescuePlansN3.nBatch_192_ok
    · exact RescuePlansN3.nBatch_193_ok
    · exact RescuePlansN3.nBatch_194_ok
    · exact RescuePlansN3.nBatch_195_ok
    · exact RescuePlansN3.nBatch_196_ok
    · exact RescuePlansN3.nBatch_197_ok
    · exact RescuePlansN3.nBatch_198_ok
    · exact RescuePlansN3.nBatch_199_ok
    · exact RescuePlansN3.nBatch_200_ok
    · exact RescuePlansN3.nBatch_201_ok
    · exact RescuePlansN3.nBatch_202_ok
    · exact RescuePlansN3.nBatch_203_ok
    · exact RescuePlansN4.nBatch_204_ok
    · exact RescuePlansN4.nBatch_205_ok
    · exact RescuePlansN4.nBatch_206_ok
    · exact RescuePlansN4.nBatch_207_ok
    · exact RescuePlansN4.nBatch_208_ok
    · exact RescuePlansN4.nBatch_209_ok
    · exact RescuePlansN4.nBatch_210_ok
    · exact RescuePlansN4.nBatch_211_ok
    · exact RescuePlansN4.nBatch_212_ok
    · exact RescuePlansN4.nBatch_213_ok
    · exact RescuePlansN4.nBatch_214_ok
    · exact RescuePlansN4.nBatch_215_ok
    · exact RescuePlansN4.nBatch_216_ok
    · exact RescuePlansN4.nBatch_217_ok
    · exact RescuePlansN4.nBatch_218_ok
    · exact RescuePlansN4.nBatch_219_ok
    · exact RescuePlansN4.nBatch_220_ok
    · exact RescuePlansN4.nBatch_221_ok
    · exact RescuePlansN4.nBatch_222_ok
    · exact RescuePlansN4.nBatch_223_ok
    · exact RescuePlansN4.nBatch_224_ok
    · exact RescuePlansN4.nBatch_225_ok
    · exact RescuePlansN4.nBatch_226_ok
    · exact RescuePlansN4.nBatch_227_ok
    · exact RescuePlansN4.nBatch_228_ok
    · exact RescuePlansN4.nBatch_229_ok
    · exact RescuePlansN4.nBatch_230_ok
    · exact RescuePlansN4.nBatch_231_ok
    · exact RescuePlansN4.nBatch_232_ok
    · exact RescuePlansN4.nBatch_233_ok
    · exact RescuePlansN4.nBatch_234_ok
    · exact RescuePlansN4.nBatch_235_ok
    · exact RescuePlansN4.nBatch_236_ok
    · exact RescuePlansN4.nBatch_237_ok
    · exact RescuePlansN4.nBatch_238_ok
    · exact RescuePlansN4.nBatch_239_ok
    · exact RescuePlansN4.nBatch_240_ok
    · exact RescuePlansN4.nBatch_241_ok
    · exact RescuePlansN4.nBatch_242_ok
    · exact RescuePlansN4.nBatch_243_ok
    · exact RescuePlansN4.nBatch_244_ok
    · exact RescuePlansN4.nBatch_245_ok
    · exact RescuePlansN4.nBatch_246_ok
    · exact RescuePlansN4.nBatch_247_ok
    · exact RescuePlansN4.nBatch_248_ok
    · exact RescuePlansN4.nBatch_249_ok
    · exact RescuePlansN4.nBatch_250_ok
    · exact RescuePlansN4.nBatch_251_ok
    · exact RescuePlansN4.nBatch_252_ok
    · exact RescuePlansN4.nBatch_253_ok
    · exact RescuePlansN4.nBatch_254_ok
    · exact RescuePlansN4.nBatch_255_ok
    · exact RescuePlansN4.nBatch_256_ok
    · exact RescuePlansN4.nBatch_257_ok
    · exact RescuePlansN4.nBatch_258_ok
    · exact RescuePlansN4.nBatch_259_ok
    · exact RescuePlansN4.nBatch_260_ok
    · exact RescuePlansN4.nBatch_261_ok
    · exact RescuePlansN4.nBatch_262_ok
    · exact RescuePlansN4.nBatch_263_ok
    · exact RescuePlansN4.nBatch_264_ok
    · exact RescuePlansN4.nBatch_265_ok
    · exact RescuePlansN4.nBatch_266_ok
    · exact RescuePlansN4.nBatch_267_ok
    · exact RescuePlansN4.nBatch_268_ok
    · exact RescuePlansN4.nBatch_269_ok
    · exact RescuePlansN4.nBatch_270_ok
    · exact RescuePlansN4.nBatch_271_ok
    · exact RescuePlansN4.nBatch_272_ok
    · exact RescuePlansN4.nBatch_273_ok
    · exact RescuePlansN4.nBatch_274_ok
  exact List.all_eq_true.mp hall _ hmem

section EntrySound
noncomputable section

theorem early_card_of_entry {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (idx : ℕ) (hlt : idx < numEarly)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (hjd2 : 2 ≤ jetDegree G)
    (hjd : jetDegree G ≤ (earlyAt idx).a) (hsd : seedDegree G ≤ (earlyAt idx).s)
    (hrows : ∀ sid ∈ (earlyAt idx).ids,
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (_root_.Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179662 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ (earlyAt idx).totalCap := by
  apply early_card_of_spec F Crt (earlyAt idx).toSpec (earlyAt_ok idx hlt) lo hi noPole residues
    prime slope hjd2 hjd hsd
  intro st hst
  obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
  exact hrows sid hsid

theorem normal_piece_of_entry {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (idx : ℕ) (hlt : idx < numNorm)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ (normAt idx).a) (hsd : seedDegree G ≤ (normAt idx).s)
    (hrows : ∀ sid ∈ (normAt idx).ids,
      ∃ Q ∈ evaluated Crt (word M) (stageOfId sid).1.shape
        (_root_.Lower6960.HelperSource.cutoffCount (stageOfId sid).1.shape 179662 M.overhead.toNat (stageOfId sid).2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0))
      (normAt idx).fee (normAt idx).eStop (normAt idx).vStop) := by
  apply normal_piece_of_spec F Crt (normAt idx).toSpec (normAt_ok idx hlt) lo hi noPole residues
    prime slope hjd hsd
  intro st hst
  obtain ⟨sid, hsid, rfl⟩ := List.mem_map.mp hst
  exact hrows sid hsid

end
end EntrySound

end Koala6976.Band2351.RescuePlans
