import ProximityPrize.SubmissionLower.W14LaterDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704643 : WindowCert :=
  { lo := 2171, hi := 2250
    ones := ![
    ⟨204,277,89,89,42,2,262074⟩,
    ⟨204,277,89,89,42,2,262074⟩,
    ⟨204,277,89,89,42,2,262074⟩,
    ⟨204,277,89,89,42,2,262074⟩,
    ⟨203,276,89,89,42,2,307200⟩,
    ⟨203,276,89,89,42,2,307200⟩,
    ⟨300,408,131,131,62,7,5075⟩,
    ⟨300,408,132,132,62,8,9953⟩,
    ⟨319,434,142,142,66,10,23288⟩,
    ⟨285,387,127,127,59,2,1293⟩]
    h0 := ⟨64,87,27,26,13,3,125⟩
    h1 := ⟨64,87,27,26,13,3,125⟩
    mI := 0
    skI := ⟨86,204,65,65,31,5,2⟩
    mT := 0
    skT := ⟨86,265,86,86,42,6,3⟩
    mU := 0
    skU := ⟨86,265,86,86,42,6,3⟩
  }

private theorem stats_w143_7045_row0 : triStatsFast 277 89 89 42 = (481944, 77115512, 27760886) := by decide +kernel
private theorem rank_w143_7045_row0 : triRankFastB 204 277 89 89 42 = 28553563 := w14LaterGeometryArithmetic7045_0
private theorem ug_w143_7045_row0 : pluckerUGFast 277 89 89 42 366 2 = (74405389, 4802235344) := w14LaterGeometryArithmetic7045_1
private theorem w143_7045_row0 : rowCheck 2171 2250 1 ⟨204,277,89,89,42,2,262074⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row0 rank_w143_7045_row0 ug_w143_7045_row0 (by decide +kernel)

private theorem stats_w143_7045_row4 : triStatsFast 276 89 89 42 = (479880, 76543784, 27638938) := by decide +kernel
private theorem rank_w143_7045_row4 : triRankFastB 203 276 89 89 42 = 28224355 := w14LaterGeometryArithmetic7045_77
private theorem ug_w143_7045_row4 : pluckerUGFast 276 89 89 42 365 2 = (73845272, 4744319635) := w14LaterGeometryArithmetic7045_78
private theorem w143_7045_row4 : rowCheck 2171 2250 1 ⟨203,276,89,89,42,2,307200⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row4 rank_w143_7045_row4 ug_w143_7045_row4 (by decide +kernel)

private theorem stats_w143_7045_row6 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w143_7045_row6 : triRankFastB 300 408 131 131 62 = 131516244 := w14LaterGeometryArithmetic7045_4
private theorem ug_w143_7045_row6 : pluckerUGFast 408 131 131 62 539 7 = (328712868, 32574332933) := w14LaterGeometryArithmetic7045_5
private theorem w143_7045_row6 : rowCheck 2171 2250 1 ⟨300,408,131,131,62,7,5075⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row6 rank_w143_7045_row6 ug_w143_7045_row6 (by decide +kernel)

private theorem stats_w143_7045_row7 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w143_7045_row7 : triRankFastB 300 408 132 132 62 = 133019379 := w14LaterGeometryArithmetic7045_79
private theorem ug_w143_7045_row7 : pluckerUGFast 408 132 132 62 540 8 = (329613165, 32928197182) := w14LaterGeometryArithmetic7045_80
private theorem w143_7045_row7 : rowCheck 2171 2250 1 ⟨300,408,132,132,62,8,9953⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row7 rank_w143_7045_row7 ug_w143_7045_row7 (by decide +kernel)

private theorem stats_w143_7045_row8 : triStatsFast 434 142 142 66 = (1877876, 471924684, 172578868) := by decide +kernel
private theorem rank_w143_7045_row8 : triRankFastB 319 434 142 142 66 = 172655270 := w14LaterGeometryArithmetic7045_81
private theorem ug_w143_7045_row8 : pluckerUGFast 434 142 142 66 576 10 = (423305297, 45451139337) := w14LaterGeometryArithmetic7045_82
private theorem w143_7045_row8 : rowCheck 2171 2250 1 ⟨319,434,142,142,66,10,23288⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row8 rank_w143_7045_row8 ug_w143_7045_row8 (by decide +kernel)

private theorem stats_w143_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w143_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := w14LaterGeometryArithmetic7045_7
private theorem ug_w143_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := w14LaterGeometryArithmetic7045_8
private theorem w143_7045_row9 : rowCheck 2171 2250 1 ⟨285,387,127,127,59,2,1293⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row9 rank_w143_7045_row9 ug_w143_7045_row9 (by decide +kernel)

private theorem stats_w143_7045_row10 : triStatsFast 87 27 26 13 = (15584, 779018, 270023) := by decide +kernel
private theorem rank_w143_7045_row10 : triRankFastB 64 87 27 26 13 = 294144 := w14LaterGeometryArithmetic7045_83
private theorem ug_w143_7045_row10 : pluckerUGFast 87 27 26 13 114 3 = (671165, 15677827) := w14LaterGeometryArithmetic7045_84
private theorem w143_7045_row10 : rowCheck 2171 2250 2 ⟨64,87,27,26,13,3,125⟩ = true :=
  rowCheck_of_vals stats_w143_7045_row10 rank_w143_7045_row10 ug_w143_7045_row10 (by decide +kernel)

private theorem stats_w143_7045_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w143_7045_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := w14LaterGeometryArithmetic7045_11
private theorem ug_w143_7045_stage0 : pluckerUGFast 204 65 65 31 269 61 = (8868952, 824518436) := w14LaterGeometryArithmetic7045_12
private theorem other_w143_7045_stage0 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := w14LaterGeometryArithmetic7045_13
theorem w143_7045_stage0 : skewCheck 2171 2250 25000 4 ⟨150,204,65,65,31,61,137⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage0 rank_w143_7045_stage0 other_w143_7045_stage0 ug_w143_7045_stage0 (by decide +kernel)

private theorem stats_w143_7045_stage1 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w143_7045_stage1 : triRankFastB 146 199 63 63 29 = 7497069 := w14LaterGeometryArithmetic7045_85
private theorem ug_w143_7045_stage1 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := w14LaterGeometryArithmetic7045_86
private theorem other_w143_7045_stage1 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := w14LaterGeometryArithmetic7045_87
theorem w143_7045_stage1 : skewCheck 2171 2250 25000 9 ⟨146,199,63,63,29,46,151⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage1 rank_w143_7045_stage1 other_w143_7045_stage1 ug_w143_7045_stage1 (by decide +kernel)

private theorem stats_w143_7045_stage2 : triStatsFast 191 59 59 27 = (150150, 16482004, 5718608) := by decide +kernel
private theorem rank_w143_7045_stage2 : triRankFastB 140 191 59 59 27 = 6121675 := w14LaterGeometryArithmetic7045_88
private theorem ug_w143_7045_stage2 : pluckerUGFast 191 59 59 27 250 38 = (8736041, 648122744) := w14LaterGeometryArithmetic7045_89
private theorem other_w143_7045_stage2 : pluckerUGFast 191 59 59 27 250 13 = (12559216, 705597778) := w14LaterGeometryArithmetic7045_90
theorem w143_7045_stage2 : skewCheck 2171 2250 25000 13 ⟨140,191,59,59,27,38,173⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage2 rank_w143_7045_stage2 other_w143_7045_stage2 ug_w143_7045_stage2 (by decide +kernel)

private theorem stats_w143_7045_stage3 : triStatsFast 173 54 54 25 = (114660, 11414845, 3996785) := by decide +kernel
private theorem rank_w143_7045_stage3 : triRankFastB 127 173 54 54 25 = 4244395 := w14LaterGeometryArithmetic7045_20
private theorem ug_w143_7045_stage3 : pluckerUGFast 173 54 54 25 227 23 = (7217043, 427457431) := w14LaterGeometryArithmetic7045_91
private theorem other_w143_7045_stage3 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := w14LaterGeometryArithmetic7045_22
theorem w143_7045_stage3 : skewCheck 2171 2250 25000 15 ⟨127,173,54,54,25,23,143⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage3 rank_w143_7045_stage3 other_w143_7045_stage3 ug_w143_7045_stage3 (by decide +kernel)

private theorem stats_w143_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w143_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := w14LaterGeometryArithmetic7045_92
private theorem ug_w143_7045_stage4 : pluckerUGFast 184 57 57 26 241 25 = (8980472, 569638193) := w14LaterGeometryArithmetic7045_93
private theorem other_w143_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := w14LaterGeometryArithmetic7045_94
theorem w143_7045_stage4 : skewCheck 2171 2250 25000 21 ⟨135,184,57,57,26,25,181⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage4 rank_w143_7045_stage4 other_w143_7045_stage4 ug_w143_7045_stage4 (by decide +kernel)

private theorem stats_w143_7045_stage5 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem rank_w143_7045_stage5 : triRankFastB 138 188 58 58 23 = 5571375 := w14LaterGeometryArithmetic7045_95
private theorem ug_w143_7045_stage5 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := w14LaterGeometryArithmetic7045_96
private theorem other_w143_7045_stage5 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := w14LaterGeometryArithmetic7045_96
theorem w143_7045_stage5 : skewCheck 2171 2250 25000 23 ⟨138,188,58,58,23,23,188⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage5 rank_w143_7045_stage5 other_w143_7045_stage5 ug_w143_7045_stage5 (by decide +kernel)

private theorem stats_w143_7045_stage6 : triStatsFast 176 53 53 20 = (107457, 10832570, 3595508) := by decide +kernel
private theorem rank_w143_7045_stage6 : triRankFastB 129 176 53 53 20 = 4060731 := w14LaterGeometryArithmetic7045_97
private theorem ug_w143_7045_stage6 : pluckerUGFast 176 53 53 20 229 22 = (7046538, 420509915) := w14LaterGeometryArithmetic7045_98
private theorem other_w143_7045_stage6 : pluckerUGFast 176 53 53 20 229 20 = (7262695, 423080784) := w14LaterGeometryArithmetic7045_99
theorem w143_7045_stage6 : skewCheck 2171 2250 25000 20 ⟨129,176,53,53,20,22,202⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage6 rank_w143_7045_stage6 other_w143_7045_stage6 ug_w143_7045_stage6 (by decide +kernel)

private theorem stats_w143_7045_stage7 : triStatsFast 161 49 49 19 = (85250, 7871830, 2645410) := by decide +kernel
private theorem rank_w143_7045_stage7 : triRankFastB 118 161 49 49 19 = 2942511 := w14LaterGeometryArithmetic7045_100
private theorem ug_w143_7045_stage7 : pluckerUGFast 161 49 49 19 210 17 = (5389720, 281735430) := w14LaterGeometryArithmetic7045_101
private theorem other_w143_7045_stage7 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := w14LaterGeometryArithmetic7045_102
theorem w143_7045_stage7 : skewCheck 2171 2250 25000 19 ⟨118,161,49,49,19,17,177⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage7 rank_w143_7045_stage7 other_w143_7045_stage7 ug_w143_7045_stage7 (by decide +kernel)

private theorem stats_w143_7045_stage8 : triStatsFast 154 46 46 17 = (71280, 6280785, 2062422) := by decide +kernel
private theorem rank_w143_7045_stage8 : triRankFastB 113 154 46 46 17 = 2369103 := w14LaterGeometryArithmetic7045_103
private theorem ug_w143_7045_stage8 : pluckerUGFast 154 46 46 17 200 15 = (4409562, 217457882) := w14LaterGeometryArithmetic7045_104
private theorem other_w143_7045_stage8 : pluckerUGFast 154 46 46 17 200 17 = (4256702, 216116020) := w14LaterGeometryArithmetic7045_105
theorem w143_7045_stage8 : skewCheck 2171 2250 25000 17 ⟨113,154,46,46,17,15,175⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage8 rank_w143_7045_stage8 other_w143_7045_stage8 ug_w143_7045_stage8 (by decide +kernel)

private theorem stats_w143_7045_stage9 : triStatsFast 146 44 44 18 = (64125, 5363244, 1798863) := by decide +kernel
private theorem rank_w143_7045_stage9 : triRankFastB 107 146 44 44 18 = 2011224 := w14LaterGeometryArithmetic7045_106
private theorem ug_w143_7045_stage9 : pluckerUGFast 146 44 44 18 190 13 = (3851578, 176220855) := w14LaterGeometryArithmetic7045_107
private theorem other_w143_7045_stage9 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := w14LaterGeometryArithmetic7045_108
theorem w143_7045_stage9 : skewCheck 2171 2250 25000 18 ⟨107,146,44,44,18,13,164⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage9 rank_w143_7045_stage9 other_w143_7045_stage9 ug_w143_7045_stage9 (by decide +kernel)

private theorem stats_w143_7045_stage10 : triStatsFast 135 40 40 16 = (49300, 3804600, 1253444) := by decide +kernel
private theorem rank_w143_7045_stage10 : triRankFastB 99 135 40 40 16 = 1437204 := w14LaterGeometryArithmetic7045_109
private theorem ug_w143_7045_stage10 : pluckerUGFast 135 40 40 16 175 12 = (2739925, 116441202) := w14LaterGeometryArithmetic7045_110
private theorem other_w143_7045_stage10 : pluckerUGFast 135 40 40 16 175 16 = (2526715, 114769982) := w14LaterGeometryArithmetic7045_111
theorem w143_7045_stage10 : skewCheck 2171 2250 25000 16 ⟨99,135,40,40,16,12,181⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage10 rank_w143_7045_stage10 other_w143_7045_stage10 ug_w143_7045_stage10 (by decide +kernel)

private theorem stats_w143_7045_stage11 : triStatsFast 130 39 39 16 = (45492, 3385856, 1130704) := by decide +kernel
private theorem rank_w143_7045_stage11 : triRankFastB 95 130 39 39 16 = 1264246 := w14LaterGeometryArithmetic7045_44
private theorem ug_w143_7045_stage11 : pluckerUGFast 130 39 39 16 169 9 = (2583018, 100306117) := w14LaterGeometryArithmetic7045_112
private theorem other_w143_7045_stage11 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := w14LaterGeometryArithmetic7045_46
theorem w143_7045_stage11 : skewCheck 2171 2250 25000 16 ⟨95,130,39,39,16,9,148⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage11 rank_w143_7045_stage11 other_w143_7045_stage11 ug_w143_7045_stage11 (by decide +kernel)

private theorem stats_w143_7045_stage12 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem rank_w143_7045_stage12 : triRankFastB 93 127 38 38 15 = 1142870 := w14LaterGeometryArithmetic7045_47
private theorem ug_w143_7045_stage12 : pluckerUGFast 127 38 38 15 165 11 = (2204577, 87531792) := w14LaterGeometryArithmetic7045_48
private theorem other_w143_7045_stage12 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := w14LaterGeometryArithmetic7045_49
theorem w143_7045_stage12 : skewCheck 2171 2250 25000 15 ⟨93,127,38,38,15,11,188⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage12 rank_w143_7045_stage12 other_w143_7045_stage12 ug_w143_7045_stage12 (by decide +kernel)

private theorem stats_w143_7045_stage13 : triStatsFast 124 37 37 15 = (39192, 2780424, 922560) := by decide +kernel
private theorem rank_w143_7045_stage13 : triRankFastB 91 124 37 37 15 = 1050710 := w14LaterGeometryArithmetic7045_113
private theorem ug_w143_7045_stage13 : pluckerUGFast 124 37 37 15 161 8 = (2154341, 78943604) := w14LaterGeometryArithmetic7045_114
private theorem other_w143_7045_stage13 : pluckerUGFast 124 37 37 15 161 15 = (1833929, 76889171) := w14LaterGeometryArithmetic7045_115
theorem w143_7045_stage13 : skewCheck 2171 2250 25000 15 ⟨91,124,37,37,15,8,148⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage13 rank_w143_7045_stage13 other_w143_7045_stage13 ug_w143_7045_stage13 (by decide +kernel)

private theorem stats_w143_7045_stage14 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem rank_w143_7045_stage14 : triRankFastB 94 128 40 40 19 = 1317771 := w14LaterGeometryArithmetic7045_50
private theorem ug_w143_7045_stage14 : pluckerUGFast 128 40 40 19 168 7 = (2819742, 102327611) := w14LaterGeometryArithmetic7045_116
private theorem other_w143_7045_stage14 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := w14LaterGeometryArithmetic7045_52
theorem w143_7045_stage14 : skewCheck 2171 2250 25000 19 ⟨94,128,40,40,19,7,139⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage14 rank_w143_7045_stage14 other_w143_7045_stage14 ug_w143_7045_stage14 (by decide +kernel)

private theorem stats_w143_7045_stage15 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem rank_w143_7045_stage15 : triRankFastB 89 121 37 37 17 = 1024395 := w14LaterGeometryArithmetic7045_53
private theorem ug_w143_7045_stage15 : pluckerUGFast 121 37 37 17 158 7 = (2148221, 74896303) := w14LaterGeometryArithmetic7045_117
private theorem other_w143_7045_stage15 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := w14LaterGeometryArithmetic7045_55
theorem w143_7045_stage15 : skewCheck 2171 2250 25000 17 ⟨89,121,37,37,17,7,150⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage15 rank_w143_7045_stage15 other_w143_7045_stage15 ug_w143_7045_stage15 (by decide +kernel)

private theorem stats_w143_7045_stage16 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w143_7045_stage16 : triRankFastB 85 116 35 35 15 = 834270 := w14LaterGeometryArithmetic7045_56
private theorem ug_w143_7045_stage16 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := w14LaterGeometryArithmetic7045_57
private theorem other_w143_7045_stage16 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := w14LaterGeometryArithmetic7045_58
theorem w143_7045_stage16 : skewCheck 2171 2250 25000 15 ⟨85,116,35,35,15,6,137⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage16 rank_w143_7045_stage16 other_w143_7045_stage16 ug_w143_7045_stage16 (by decide +kernel)

private theorem stats_w143_7045_stage17 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w143_7045_stage17 : triRankFastB 82 112 34 34 15 = 738150 := w14LaterGeometryArithmetic7045_59
private theorem ug_w143_7045_stage17 : pluckerUGFast 112 34 34 15 146 6 = (1584264, 50649198) := w14LaterGeometryArithmetic7045_60
private theorem other_w143_7045_stage17 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := w14LaterGeometryArithmetic7045_61
theorem w143_7045_stage17 : skewCheck 2171 2250 25000 15 ⟨82,112,34,34,15,6,152⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage17 rank_w143_7045_stage17 other_w143_7045_stage17 ug_w143_7045_stage17 (by decide +kernel)

private theorem stats_w143_7045_stage18 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem rank_w143_7045_stage18 : triRankFastB 84 115 35 35 17 = 825920 := w14LaterGeometryArithmetic7045_62
private theorem ug_w143_7045_stage18 : pluckerUGFast 115 35 35 17 150 5 = (1848071, 58709470) := w14LaterGeometryArithmetic7045_63
private theorem other_w143_7045_stage18 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := w14LaterGeometryArithmetic7045_64
theorem w143_7045_stage18 : skewCheck 2171 2250 25000 17 ⟨84,115,35,35,17,5,140⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage18 rank_w143_7045_stage18 other_w143_7045_stage18 ug_w143_7045_stage18 (by decide +kernel)

private theorem stats_w143_7045_stage19 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem rank_w143_7045_stage19 : triRankFastB 80 109 33 33 15 = 668974 := w14LaterGeometryArithmetic7045_65
private theorem ug_w143_7045_stage19 : pluckerUGFast 109 33 33 15 142 5 = (1465296, 44573955) := w14LaterGeometryArithmetic7045_66
private theorem other_w143_7045_stage19 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := w14LaterGeometryArithmetic7045_67
theorem w143_7045_stage19 : skewCheck 2171 2250 25000 15 ⟨80,109,33,33,15,5,146⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage19 rank_w143_7045_stage19 other_w143_7045_stage19 ug_w143_7045_stage19 (by decide +kernel)

private theorem stats_w143_7045_stage20 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w143_7045_stage20 : triRankFastB 77 105 32 32 14 = 580040 := w14LaterGeometryArithmetic7045_68
private theorem ug_w143_7045_stage20 : pluckerUGFast 105 32 32 14 137 5 = (1267074, 37299830) := w14LaterGeometryArithmetic7045_69
private theorem other_w143_7045_stage20 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := w14LaterGeometryArithmetic7045_70
theorem w143_7045_stage20 : skewCheck 2171 2250 25000 14 ⟨77,105,32,32,14,5,154⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage20 rank_w143_7045_stage20 other_w143_7045_stage20 ug_w143_7045_stage20 (by decide +kernel)

private theorem stats_w143_7045_stage21 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem rank_w143_7045_stage21 : triRankFastB 76 104 31 31 14 = 538946 := w14LaterGeometryArithmetic7045_71
private theorem ug_w143_7045_stage21 : pluckerUGFast 104 31 31 14 135 5 = (1178199, 34611192) := w14LaterGeometryArithmetic7045_72
private theorem other_w143_7045_stage21 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := w14LaterGeometryArithmetic7045_73
theorem w143_7045_stage21 : skewCheck 2171 2250 25000 14 ⟨76,104,31,31,14,5,169⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage21 rank_w143_7045_stage21 other_w143_7045_stage21 ug_w143_7045_stage21 (by decide +kernel)

private theorem stats_w143_7045_stage22 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w143_7045_stage22 : triRankFastB 74 101 30 30 13 = 478236 := w14LaterGeometryArithmetic7045_74
private theorem ug_w143_7045_stage22 : pluckerUGFast 101 30 30 13 131 4 = (1069874, 29758262) := w14LaterGeometryArithmetic7045_118
private theorem other_w143_7045_stage22 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := w14LaterGeometryArithmetic7045_76
theorem w143_7045_stage22 : skewCheck 2171 2250 25000 13 ⟨74,101,30,30,13,4,147⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage22 rank_w143_7045_stage22 other_w143_7045_stage22 ug_w143_7045_stage22 (by decide +kernel)

private theorem stats_w143_7045_stage23 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w143_7045_stage23 : triRankFastB 72 99 29 29 12 = 421680 := w14LaterGeometryArithmetic7045_119
private theorem ug_w143_7045_stage23 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := w14LaterGeometryArithmetic7045_120
private theorem other_w143_7045_stage23 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := w14LaterGeometryArithmetic7045_121
theorem w143_7045_stage23 : skewCheck 2171 2250 25000 12 ⟨72,99,29,29,12,5,196⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage23 rank_w143_7045_stage23 other_w143_7045_stage23 ug_w143_7045_stage23 (by decide +kernel)

private theorem stats_w143_7045_stage24 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w143_7045_stage24 : triRankFastB 71 97 29 29 12 = 408222 := w14LaterGeometryArithmetic7045_122
private theorem ug_w143_7045_stage24 : pluckerUGFast 97 29 29 12 126 4 = (911032, 24452965) := w14LaterGeometryArithmetic7045_123
private theorem other_w143_7045_stage24 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := w14LaterGeometryArithmetic7045_124
theorem w143_7045_stage24 : skewCheck 2171 2250 25000 12 ⟨71,97,29,29,12,4,160⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage24 rank_w143_7045_stage24 other_w143_7045_stage24 ug_w143_7045_stage24 (by decide +kernel)

private theorem stats_w143_7045_stage25 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w143_7045_stage25 : triRankFastB 135 184 58 58 27 = 5483949 := w14LaterGeometryArithmetic7045_14
private theorem ug_w143_7045_stage25 : pluckerUGFast 184 58 58 27 242 38 = (7662797, 553406675) := w14LaterGeometryArithmetic7045_15
private theorem other_w143_7045_stage25 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := w14LaterGeometryArithmetic7045_16
theorem w143_7045_stage25 : skewCheck 2171 2250 25000 8 ⟨135,184,58,58,27,38,134⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage25 rank_w143_7045_stage25 other_w143_7045_stage25 ug_w143_7045_stage25 (by decide +kernel)

private theorem stats_w143_7045_stage26 : triStatsFast 180 56 56 26 = (128061, 13259475, 4631535) := by decide +kernel
private theorem rank_w143_7045_stage26 : triRankFastB 132 180 56 56 26 = 4921590 := w14LaterGeometryArithmetic7045_17
private theorem ug_w143_7045_stage26 : pluckerUGFast 180 56 56 26 236 25 = (8252543, 514938866) := w14LaterGeometryArithmetic7045_18
private theorem other_w143_7045_stage26 : pluckerUGFast 180 56 56 26 236 12 = (10148243, 534537144) := w14LaterGeometryArithmetic7045_19
theorem w143_7045_stage26 : skewCheck 2171 2250 25000 12 ⟨132,180,56,56,26,25,125⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage26 rank_w143_7045_stage26 other_w143_7045_stage26 ug_w143_7045_stage26 (by decide +kernel)

private theorem stats_w143_7045_stage27 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem rank_w143_7045_stage27 : triRankFastB 134 183 56 56 25 = 5068101 := w14LaterGeometryArithmetic7045_23
private theorem ug_w143_7045_stage27 : pluckerUGFast 183 56 56 25 239 25 = (8560572, 542162550) := w14LaterGeometryArithmetic7045_24
private theorem other_w143_7045_stage27 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := w14LaterGeometryArithmetic7045_25
theorem w143_7045_stage27 : skewCheck 2171 2250 25000 20 ⟨134,183,56,56,25,25,179⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage27 rank_w143_7045_stage27 other_w143_7045_stage27 ug_w143_7045_stage27 (by decide +kernel)

private theorem stats_w143_7045_stage28 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w143_7045_stage28 : triRankFastB 136 185 58 58 28 = 5598378 := w14LaterGeometryArithmetic7045_125
private theorem ug_w143_7045_stage28 : pluckerUGFast 185 58 58 28 243 35 = (8162528, 575204506) := w14LaterGeometryArithmetic7045_126
private theorem other_w143_7045_stage28 : pluckerUGFast 185 58 58 28 243 8 = (12470239, 627122094) := w14LaterGeometryArithmetic7045_127
theorem w143_7045_stage28 : skewCheck 2171 2250 25000 8 ⟨136,185,58,58,28,35,126⟩ = true :=
  skewCheck_of_vals stats_w143_7045_stage28 rank_w143_7045_stage28 other_w143_7045_stage28 ug_w143_7045_stage28 (by decide +kernel)

theorem w143_7045_window_dimensions : windowCheck win704643 = true :=
  windowCheck_of_rows (W := win704643) (by decide) (by decide) (by decide) w143_7045_row0 w143_7045_row0 w143_7045_row0 w143_7045_row0 w143_7045_row4 w143_7045_row4 w143_7045_row6 w143_7045_row7 w143_7045_row8 w143_7045_row9 w143_7045_row10 w143_7045_row10

#print axioms w143_7045_window_dimensions

end Koala7000.MiddleBanks
