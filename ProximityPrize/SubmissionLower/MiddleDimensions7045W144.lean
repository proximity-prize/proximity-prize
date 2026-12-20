import ProximityPrize.SubmissionLower.W14LaterDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704644 : WindowCert :=
  { lo := 2251, hi := 2340
    ones := ![
    ⟨204,277,90,90,42,2,342935⟩,
    ⟨204,277,90,90,42,2,342935⟩,
    ⟨204,277,90,90,42,2,342935⟩,
    ⟨204,277,90,90,42,2,342935⟩,
    ⟨204,277,90,90,42,2,342935⟩,
    ⟨204,277,90,90,42,2,342935⟩,
    ⟨300,408,132,132,62,8,16991⟩,
    ⟨300,408,131,131,62,7,6409⟩,
    ⟨323,439,143,143,66,10,48980⟩,
    ⟨285,387,127,127,59,2,1366⟩]
    h0 := ⟨61,83,26,25,12,3,129⟩
    h1 := ⟨61,83,26,25,12,3,129⟩
    mI := 0
    skI := ⟨86,204,65,65,31,5,2⟩
    mT := 0
    skT := ⟨61,265,86,86,42,7,2⟩
    mU := 0
    skU := ⟨61,265,86,86,42,7,2⟩
  }

private theorem stats_w144_7045_row0 : triStatsFast 277 90 90 42 = (490931, 78666952, 28569716) := by decide +kernel
private theorem rank_w144_7045_row0 : triRankFastB 204 277 90 90 42 = 29028349 := w14LaterGeometryArithmetic7045_128
private theorem ug_w144_7045_row0 : pluckerUGFast 277 90 90 42 367 2 = (75902693, 4882240378) := w14LaterGeometryArithmetic7045_129
private theorem w144_7045_row0 : rowCheck 2251 2340 1 ⟨204,277,90,90,42,2,342935⟩ = true :=
  rowCheck_of_vals stats_w144_7045_row0 rank_w144_7045_row0 ug_w144_7045_row0 (by decide +kernel)

private theorem stats_w144_7045_row6 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w144_7045_row6 : triRankFastB 300 408 132 132 62 = 133019379 := w14LaterGeometryArithmetic7045_79
private theorem ug_w144_7045_row6 : pluckerUGFast 408 132 132 62 540 8 = (329613165, 32928197182) := w14LaterGeometryArithmetic7045_80
private theorem w144_7045_row6 : rowCheck 2251 2340 1 ⟨300,408,132,132,62,8,16991⟩ = true :=
  rowCheck_of_vals stats_w144_7045_row6 rank_w144_7045_row6 ug_w144_7045_row6 (by decide +kernel)

private theorem stats_w144_7045_row7 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w144_7045_row7 : triRankFastB 300 408 131 131 62 = 131516244 := w14LaterGeometryArithmetic7045_4
private theorem ug_w144_7045_row7 : pluckerUGFast 408 131 131 62 539 7 = (328712868, 32574332933) := w14LaterGeometryArithmetic7045_5
private theorem w144_7045_row7 : rowCheck 2251 2340 1 ⟨300,408,131,131,62,7,6409⟩ = true :=
  rowCheck_of_vals stats_w144_7045_row7 rank_w144_7045_row7 ug_w144_7045_row7 (by decide +kernel)

private theorem stats_w144_7045_row8 : triStatsFast 439 143 143 66 = (1925781, 489253765, 178172698) := by decide +kernel
private theorem rank_w144_7045_row8 : triRankFastB 323 439 143 143 66 = 179665547 := w14LaterGeometryArithmetic7045_130
private theorem ug_w144_7045_row8 : pluckerUGFast 439 143 143 66 582 10 = (439340663, 47730360936) := w14LaterGeometryArithmetic7045_131
private theorem w144_7045_row8 : rowCheck 2251 2340 1 ⟨323,439,143,143,66,10,48980⟩ = true :=
  rowCheck_of_vals stats_w144_7045_row8 rank_w144_7045_row8 ug_w144_7045_row8 (by decide +kernel)

private theorem stats_w144_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w144_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := w14LaterGeometryArithmetic7045_7
private theorem ug_w144_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := w14LaterGeometryArithmetic7045_8
private theorem w144_7045_row9 : rowCheck 2251 2340 1 ⟨285,387,127,127,59,2,1366⟩ = true :=
  rowCheck_of_vals stats_w144_7045_row9 rank_w144_7045_row9 ug_w144_7045_row9 (by decide +kernel)

private theorem stats_w144_7045_row10 : triStatsFast 83 26 25 12 = (13787, 658214, 229333) := by decide +kernel
private theorem rank_w144_7045_row10 : triRankFastB 61 83 26 25 12 = 247519 := w14LaterGeometryArithmetic7045_132
private theorem ug_w144_7045_row10 : pluckerUGFast 83 26 25 12 109 3 = (563669, 12618593) := w14LaterGeometryArithmetic7045_133
private theorem w144_7045_row10 : rowCheck 2251 2340 2 ⟨61,83,26,25,12,3,129⟩ = true :=
  rowCheck_of_vals stats_w144_7045_row10 rank_w144_7045_row10 ug_w144_7045_row10 (by decide +kernel)

private theorem stats_w144_7045_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w144_7045_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := w14LaterGeometryArithmetic7045_11
private theorem ug_w144_7045_stage0 : pluckerUGFast 204 65 65 31 269 59 = (9152606, 838128832) := w14LaterGeometryArithmetic7045_134
private theorem other_w144_7045_stage0 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := w14LaterGeometryArithmetic7045_13
theorem w144_7045_stage0 : skewCheck 2251 2340 25000 4 ⟨150,204,65,65,31,59,132⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage0 rank_w144_7045_stage0 other_w144_7045_stage0 ug_w144_7045_stage0 (by decide +kernel)

private theorem stats_w144_7045_stage1 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w144_7045_stage1 : triRankFastB 146 199 63 63 29 = 7497069 := w14LaterGeometryArithmetic7045_85
private theorem ug_w144_7045_stage1 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := w14LaterGeometryArithmetic7045_86
private theorem other_w144_7045_stage1 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := w14LaterGeometryArithmetic7045_87
theorem w144_7045_stage1 : skewCheck 2251 2340 25000 9 ⟨146,199,63,63,29,46,150⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage1 rank_w144_7045_stage1 other_w144_7045_stage1 ug_w144_7045_stage1 (by decide +kernel)

private theorem stats_w144_7045_stage2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w144_7045_stage2 : triRankFastB 134 183 57 57 26 = 5229525 := w14LaterGeometryArithmetic7045_135
private theorem ug_w144_7045_stage2 : pluckerUGFast 183 57 57 26 240 29 = (8356330, 550718867) := w14LaterGeometryArithmetic7045_136
private theorem other_w144_7045_stage2 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := w14LaterGeometryArithmetic7045_137
theorem w144_7045_stage2 : skewCheck 2251 2340 25000 14 ⟨134,183,57,57,26,29,149⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage2 rank_w144_7045_stage2 other_w144_7045_stage2 ug_w144_7045_stage2 (by decide +kernel)

private theorem stats_w144_7045_stage3 : triStatsFast 173 54 54 25 = (114660, 11414845, 3996785) := by decide +kernel
private theorem rank_w144_7045_stage3 : triRankFastB 127 173 54 54 25 = 4244395 := w14LaterGeometryArithmetic7045_20
private theorem ug_w144_7045_stage3 : pluckerUGFast 173 54 54 25 227 22 = (7330213, 428954898) := w14LaterGeometryArithmetic7045_138
private theorem other_w144_7045_stage3 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := w14LaterGeometryArithmetic7045_22
theorem w144_7045_stage3 : skewCheck 2251 2340 25000 15 ⟨127,173,54,54,25,22,136⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage3 rank_w144_7045_stage3 other_w144_7045_stage3 ug_w144_7045_stage3 (by decide +kernel)

private theorem stats_w144_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w144_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := w14LaterGeometryArithmetic7045_92
private theorem ug_w144_7045_stage4 : pluckerUGFast 184 57 57 26 241 23 = (9245745, 573377287) := w14LaterGeometryArithmetic7045_139
private theorem other_w144_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := w14LaterGeometryArithmetic7045_94
theorem w144_7045_stage4 : skewCheck 2251 2340 25000 21 ⟨135,184,57,57,26,23,167⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage4 rank_w144_7045_stage4 other_w144_7045_stage4 ug_w144_7045_stage4 (by decide +kernel)

private theorem stats_w144_7045_stage5 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem rank_w144_7045_stage5 : triRankFastB 138 188 58 58 23 = 5571375 := w14LaterGeometryArithmetic7045_95
private theorem ug_w144_7045_stage5 : pluckerUGFast 188 58 58 23 246 21 = (10025095, 617558198) := w14LaterGeometryArithmetic7045_140
private theorem other_w144_7045_stage5 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := w14LaterGeometryArithmetic7045_96
theorem w144_7045_stage5 : skewCheck 2251 2340 25000 23 ⟨138,188,58,58,23,21,172⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage5 rank_w144_7045_stage5 other_w144_7045_stage5 ug_w144_7045_stage5 (by decide +kernel)

private theorem stats_w144_7045_stage6 : triStatsFast 169 52 52 21 = (101376, 9839984, 3356848) := by decide +kernel
private theorem rank_w144_7045_stage6 : triRankFastB 124 169 52 52 21 = 3673109 := w14LaterGeometryArithmetic7045_141
private theorem ug_w144_7045_stage6 : pluckerUGFast 169 52 52 21 221 18 = (6707358, 367699857) := w14LaterGeometryArithmetic7045_142
private theorem other_w144_7045_stage6 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := w14LaterGeometryArithmetic7045_143
theorem w144_7045_stage6 : skewCheck 2251 2340 25000 21 ⟨124,169,52,52,21,18,170⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage6 rank_w144_7045_stage6 other_w144_7045_stage6 ug_w144_7045_stage6 (by decide +kernel)

private theorem stats_w144_7045_stage7 : triStatsFast 160 48 48 19 = (82200, 7529950, 2506590) := by decide +kernel
private theorem rank_w144_7045_stage7 : triRankFastB 117 160 48 48 19 = 2811429 := w14LaterGeometryArithmetic7045_144
private theorem ug_w144_7045_stage7 : pluckerUGFast 160 48 48 19 208 17 = (5153725, 268963206) := w14LaterGeometryArithmetic7045_145
private theorem other_w144_7045_stage7 : pluckerUGFast 160 48 48 19 208 19 = (4983521, 267245996) := w14LaterGeometryArithmetic7045_146
theorem w144_7045_stage7 : skewCheck 2251 2340 25000 19 ⟨117,160,48,48,19,17,176⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage7 rank_w144_7045_stage7 other_w144_7045_stage7 ug_w144_7045_stage7 (by decide +kernel)

private theorem stats_w144_7045_stage8 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w144_7045_stage8 : triRankFastB 109 149 45 45 18 = 2161039 := w14LaterGeometryArithmetic7045_35
private theorem ug_w144_7045_stage8 : pluckerUGFast 149 45 45 18 194 14 = (4100214, 193583388) := w14LaterGeometryArithmetic7045_147
private theorem other_w144_7045_stage8 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := w14LaterGeometryArithmetic7045_37
theorem w144_7045_stage8 : skewCheck 2251 2340 25000 18 ⟨109,149,45,45,18,14,164⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage8 rank_w144_7045_stage8 other_w144_7045_stage8 ug_w144_7045_stage8 (by decide +kernel)

private theorem stats_w144_7045_stage9 : triStatsFast 135 41 41 16 = (51051, 3951480, 1325235) := by decide +kernel
private theorem rank_w144_7045_stage9 : triRankFastB 99 135 41 41 16 = 1482141 := w14LaterGeometryArithmetic7045_38
private theorem ug_w144_7045_stage9 : pluckerUGFast 135 41 41 16 176 11 = (2901698, 120410265) := w14LaterGeometryArithmetic7045_39
private theorem other_w144_7045_stage9 : pluckerUGFast 135 41 41 16 176 16 = (2616844, 118274984) := w14LaterGeometryArithmetic7045_40
theorem w144_7045_stage9 : skewCheck 2251 2340 25000 16 ⟨99,135,41,41,16,11,155⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage9 rank_w144_7045_stage9 other_w144_7045_stage9 ug_w144_7045_stage9 (by decide +kernel)

private theorem stats_w144_7045_stage10 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem rank_w144_7045_stage10 : triRankFastB 93 127 38 38 15 = 1142870 := w14LaterGeometryArithmetic7045_47
private theorem ug_w144_7045_stage10 : pluckerUGFast 127 38 38 15 165 9 = (2310156, 88130808) := w14LaterGeometryArithmetic7045_148
private theorem other_w144_7045_stage10 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := w14LaterGeometryArithmetic7045_49
theorem w144_7045_stage10 : skewCheck 2251 2340 25000 15 ⟨93,127,38,38,15,9,148⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage10 rank_w144_7045_stage10 other_w144_7045_stage10 ug_w144_7045_stage10 (by decide +kernel)

private theorem stats_w144_7045_stage11 : triStatsFast 124 37 37 15 = (39192, 2780424, 922560) := by decide +kernel
private theorem rank_w144_7045_stage11 : triRankFastB 91 124 37 37 15 = 1050710 := w14LaterGeometryArithmetic7045_113
private theorem ug_w144_7045_stage11 : pluckerUGFast 124 37 37 15 161 8 = (2154341, 78943604) := w14LaterGeometryArithmetic7045_114
private theorem other_w144_7045_stage11 : pluckerUGFast 124 37 37 15 161 15 = (1833929, 76889171) := w14LaterGeometryArithmetic7045_115
theorem w144_7045_stage11 : skewCheck 2251 2340 25000 15 ⟨91,124,37,37,15,8,142⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage11 rank_w144_7045_stage11 other_w144_7045_stage11 ug_w144_7045_stage11 (by decide +kernel)

private theorem stats_w144_7045_stage12 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem rank_w144_7045_stage12 : triRankFastB 94 128 40 40 19 = 1317771 := w14LaterGeometryArithmetic7045_50
private theorem ug_w144_7045_stage12 : pluckerUGFast 128 40 40 19 168 7 = (2819742, 102327611) := w14LaterGeometryArithmetic7045_116
private theorem other_w144_7045_stage12 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := w14LaterGeometryArithmetic7045_52
theorem w144_7045_stage12 : skewCheck 2251 2340 25000 19 ⟨94,128,40,40,19,7,135⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage12 rank_w144_7045_stage12 other_w144_7045_stage12 ug_w144_7045_stage12 (by decide +kernel)

private theorem stats_w144_7045_stage13 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem rank_w144_7045_stage13 : triRankFastB 89 121 37 37 17 = 1024395 := w14LaterGeometryArithmetic7045_53
private theorem ug_w144_7045_stage13 : pluckerUGFast 121 37 37 17 158 8 = (2091057, 74637880) := w14LaterGeometryArithmetic7045_149
private theorem other_w144_7045_stage13 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := w14LaterGeometryArithmetic7045_55
theorem w144_7045_stage13 : skewCheck 2251 2340 25000 17 ⟨89,121,37,37,17,8,161⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage13 rank_w144_7045_stage13 other_w144_7045_stage13 ug_w144_7045_stage13 (by decide +kernel)

private theorem stats_w144_7045_stage14 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w144_7045_stage14 : triRankFastB 85 116 35 35 15 = 834270 := w14LaterGeometryArithmetic7045_56
private theorem ug_w144_7045_stage14 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := w14LaterGeometryArithmetic7045_57
private theorem other_w144_7045_stage14 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := w14LaterGeometryArithmetic7045_58
theorem w144_7045_stage14 : skewCheck 2251 2340 25000 15 ⟨85,116,35,35,15,6,131⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage14 rank_w144_7045_stage14 other_w144_7045_stage14 ug_w144_7045_stage14 (by decide +kernel)

private theorem stats_w144_7045_stage15 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w144_7045_stage15 : triRankFastB 82 112 34 34 15 = 738150 := w14LaterGeometryArithmetic7045_59
private theorem ug_w144_7045_stage15 : pluckerUGFast 112 34 34 15 146 6 = (1584264, 50649198) := w14LaterGeometryArithmetic7045_60
private theorem other_w144_7045_stage15 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := w14LaterGeometryArithmetic7045_61
theorem w144_7045_stage15 : skewCheck 2251 2340 25000 15 ⟨82,112,34,34,15,6,144⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage15 rank_w144_7045_stage15 other_w144_7045_stage15 ug_w144_7045_stage15 (by decide +kernel)

private theorem stats_w144_7045_stage16 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem rank_w144_7045_stage16 : triRankFastB 84 115 35 35 17 = 825920 := w14LaterGeometryArithmetic7045_62
private theorem ug_w144_7045_stage16 : pluckerUGFast 115 35 35 17 150 6 = (1792118, 58508368) := w14LaterGeometryArithmetic7045_150
private theorem other_w144_7045_stage16 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := w14LaterGeometryArithmetic7045_64
theorem w144_7045_stage16 : skewCheck 2251 2340 25000 17 ⟨84,115,35,35,17,6,153⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage16 rank_w144_7045_stage16 other_w144_7045_stage16 ug_w144_7045_stage16 (by decide +kernel)

private theorem stats_w144_7045_stage17 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem rank_w144_7045_stage17 : triRankFastB 80 109 33 33 15 = 668974 := w14LaterGeometryArithmetic7045_65
private theorem ug_w144_7045_stage17 : pluckerUGFast 109 33 33 15 142 6 = (1419490, 44409945) := w14LaterGeometryArithmetic7045_151
private theorem other_w144_7045_stage17 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := w14LaterGeometryArithmetic7045_67
theorem w144_7045_stage17 : skewCheck 2251 2340 25000 15 ⟨80,109,33,33,15,6,160⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage17 rank_w144_7045_stage17 other_w144_7045_stage17 ug_w144_7045_stage17 (by decide +kernel)

private theorem stats_w144_7045_stage18 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w144_7045_stage18 : triRankFastB 77 105 32 32 14 = 580040 := w14LaterGeometryArithmetic7045_68
private theorem ug_w144_7045_stage18 : pluckerUGFast 105 32 32 14 137 5 = (1267074, 37299830) := w14LaterGeometryArithmetic7045_69
private theorem other_w144_7045_stage18 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := w14LaterGeometryArithmetic7045_70
theorem w144_7045_stage18 : skewCheck 2251 2340 25000 14 ⟨77,105,32,32,14,5,144⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage18 rank_w144_7045_stage18 other_w144_7045_stage18 ug_w144_7045_stage18 (by decide +kernel)

private theorem stats_w144_7045_stage19 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem rank_w144_7045_stage19 : triRankFastB 76 104 31 31 14 = 538946 := w14LaterGeometryArithmetic7045_71
private theorem ug_w144_7045_stage19 : pluckerUGFast 104 31 31 14 135 5 = (1178199, 34611192) := w14LaterGeometryArithmetic7045_72
private theorem other_w144_7045_stage19 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := w14LaterGeometryArithmetic7045_73
theorem w144_7045_stage19 : skewCheck 2251 2340 25000 14 ⟨76,104,31,31,14,5,157⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage19 rank_w144_7045_stage19 other_w144_7045_stage19 ug_w144_7045_stage19 (by decide +kernel)

private theorem stats_w144_7045_stage20 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w144_7045_stage20 : triRankFastB 74 101 30 30 13 = 478236 := w14LaterGeometryArithmetic7045_74
private theorem ug_w144_7045_stage20 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := w14LaterGeometryArithmetic7045_75
private theorem other_w144_7045_stage20 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := w14LaterGeometryArithmetic7045_76
theorem w144_7045_stage20 : skewCheck 2251 2340 25000 13 ⟨74,101,30,30,13,5,165⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage20 rank_w144_7045_stage20 other_w144_7045_stage20 ug_w144_7045_stage20 (by decide +kernel)

private theorem stats_w144_7045_stage21 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w144_7045_stage21 : triRankFastB 72 99 29 29 12 = 421680 := w14LaterGeometryArithmetic7045_119
private theorem ug_w144_7045_stage21 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := w14LaterGeometryArithmetic7045_120
private theorem other_w144_7045_stage21 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := w14LaterGeometryArithmetic7045_121
theorem w144_7045_stage21 : skewCheck 2251 2340 25000 12 ⟨72,99,29,29,12,5,177⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage21 rank_w144_7045_stage21 other_w144_7045_stage21 ug_w144_7045_stage21 (by decide +kernel)

private theorem stats_w144_7045_stage22 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w144_7045_stage22 : triRankFastB 71 97 29 29 12 = 408222 := w14LaterGeometryArithmetic7045_122
private theorem ug_w144_7045_stage22 : pluckerUGFast 97 29 29 12 126 4 = (911032, 24452965) := w14LaterGeometryArithmetic7045_123
private theorem other_w144_7045_stage22 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := w14LaterGeometryArithmetic7045_124
theorem w144_7045_stage22 : skewCheck 2251 2340 25000 12 ⟨71,97,29,29,12,4,147⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage22 rank_w144_7045_stage22 other_w144_7045_stage22 ug_w144_7045_stage22 (by decide +kernel)

private theorem stats_w144_7045_stage23 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w144_7045_stage23 : triRankFastB 72 98 29 29 13 = 428781 := w14LaterGeometryArithmetic7045_152
private theorem ug_w144_7045_stage23 : pluckerUGFast 98 29 29 13 127 4 = (947927, 25723286) := w14LaterGeometryArithmetic7045_153
private theorem other_w144_7045_stage23 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := w14LaterGeometryArithmetic7045_154
theorem w144_7045_stage23 : skewCheck 2251 2340 25000 13 ⟨72,98,29,29,13,4,157⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage23 rank_w144_7045_stage23 other_w144_7045_stage23 ug_w144_7045_stage23 (by decide +kernel)

private theorem stats_w144_7045_stage24 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w144_7045_stage24 : triRankFastB 135 184 58 58 27 = 5483949 := w14LaterGeometryArithmetic7045_14
private theorem ug_w144_7045_stage24 : pluckerUGFast 184 58 58 27 242 36 = (7898657, 559542785) := w14LaterGeometryArithmetic7045_155
private theorem other_w144_7045_stage24 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := w14LaterGeometryArithmetic7045_16
theorem w144_7045_stage24 : skewCheck 2251 2340 25000 8 ⟨135,184,58,58,27,36,129⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage24 rank_w144_7045_stage24 other_w144_7045_stage24 ug_w144_7045_stage24 (by decide +kernel)

private theorem stats_w144_7045_stage25 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem rank_w144_7045_stage25 : triRankFastB 134 183 56 56 25 = 5068101 := w14LaterGeometryArithmetic7045_23
private theorem ug_w144_7045_stage25 : pluckerUGFast 183 56 56 25 239 25 = (8560572, 542162550) := w14LaterGeometryArithmetic7045_24
private theorem other_w144_7045_stage25 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := w14LaterGeometryArithmetic7045_25
theorem w144_7045_stage25 : skewCheck 2251 2340 25000 20 ⟨134,183,56,56,25,25,177⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage25 rank_w144_7045_stage25 other_w144_7045_stage25 ug_w144_7045_stage25 (by decide +kernel)

private theorem stats_w144_7045_stage26 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w144_7045_stage26 : triRankFastB 136 185 58 58 28 = 5598378 := w14LaterGeometryArithmetic7045_125
private theorem ug_w144_7045_stage26 : pluckerUGFast 185 58 58 28 243 33 = (8406338, 580807565) := w14LaterGeometryArithmetic7045_156
private theorem other_w144_7045_stage26 : pluckerUGFast 185 58 58 28 243 8 = (12470239, 627122094) := w14LaterGeometryArithmetic7045_127
theorem w144_7045_stage26 : skewCheck 2251 2340 25000 8 ⟨136,185,58,58,28,33,129⟩ = true :=
  skewCheck_of_vals stats_w144_7045_stage26 rank_w144_7045_stage26 other_w144_7045_stage26 ug_w144_7045_stage26 (by decide +kernel)

theorem w144_7045_window_dimensions : windowCheck win704644 = true :=
  windowCheck_of_rows (W := win704644) (by decide) (by decide) (by decide) w144_7045_row0 w144_7045_row0 w144_7045_row0 w144_7045_row0 w144_7045_row0 w144_7045_row0 w144_7045_row6 w144_7045_row7 w144_7045_row8 w144_7045_row9 w144_7045_row10 w144_7045_row10

#print axioms w144_7045_window_dimensions

end Koala7000.MiddleBanks
