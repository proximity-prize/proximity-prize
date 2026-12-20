import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W15PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704653 : WindowCert :=
  { lo := 2534, hi := 2600
    ones := ![
    ⟨203,276,89,89,42,1,4897⟩,
    ⟨203,276,89,89,42,1,4897⟩,
    ⟨203,276,89,89,42,1,4897⟩,
    ⟨203,276,89,89,42,1,4897⟩,
    ⟨208,283,92,92,43,2,64738⟩,
    ⟨208,283,92,92,43,2,64738⟩,
    ⟨330,449,145,145,68,8,7568⟩,
    ⟨330,449,146,146,68,9,20824⟩,
    ⟨340,461,153,153,71,10,88501⟩,
    ⟨304,413,136,136,64,3,1762⟩]
    h0 := ⟨64,87,27,27,12,4,128⟩
    h1 := ⟨64,87,27,27,12,4,128⟩
    mI := 0
    skI := ⟨61,227,73,73,35,6,2⟩
    mT := 0
    skT := ⟨61,265,86,86,42,7,2⟩
    mU := 0
    skU := ⟨61,265,86,86,42,7,2⟩
  }

private theorem stats_w153_7045_row0 : triStatsFast 276 89 89 42 = (479880, 76543784, 27638938) := by decide +kernel
private theorem rank_w153_7045_row0 : triRankFastB 203 276 89 89 42 = 28224355 := w15GeometryArithmetic7045_0
private theorem ug_w153_7045_row0 : pluckerUGFast 276 89 89 42 365 1 = (75164180, 4746174016) := w15GeometryArithmetic7045_1
private theorem w153_7045_row0 : rowCheck 2534 2600 1 ⟨203,276,89,89,42,1,4897⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row0 rank_w153_7045_row0 ug_w153_7045_row0 (by decide +kernel)

private theorem stats_w153_7045_row4 : triStatsFast 283 92 92 43 = (523600, 85725750, 31152880) := by decide +kernel
private theorem rank_w153_7045_row4 : triRankFastB 208 283 92 92 43 = 31474574 := w15GeometryArithmetic7045_79
private theorem ug_w153_7045_row4 : pluckerUGFast 283 92 92 43 375 2 = (82773653, 5433357475) := w15GeometryArithmetic7045_80
private theorem w153_7045_row4 : rowCheck 2534 2600 1 ⟨208,283,92,92,43,2,64738⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row4 rank_w153_7045_row4 ug_w153_7045_row4 (by decide +kernel)

private theorem stats_w153_7045_row6 : triStatsFast 449 145 145 68 = (2031705, 527335536, 190849147) := by decide +kernel
private theorem rank_w153_7045_row6 : triRankFastB 330 449 145 145 68 = 193654080 := w15GeometryArithmetic7045_4
private theorem ug_w153_7045_row6 : pluckerUGFast 449 145 145 68 594 8 = (484046212, 52812628998) := w15GeometryArithmetic7045_5
private theorem w153_7045_row6 : rowCheck 2534 2600 1 ⟨330,449,145,145,68,8,7568⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row6 rank_w153_7045_row6 ug_w153_7045_row6 (by decide +kernel)

private theorem stats_w153_7045_row7 : triStatsFast 449 146 146 68 = (2055027, 533863672, 194254159) := by decide +kernel
private theorem rank_w153_7045_row7 : triRankFastB 330 449 146 146 68 = 195635718 := w15GeometryArithmetic7045_6
private theorem ug_w153_7045_row7 : pluckerUGFast 449 146 146 68 595 9 = (485185718, 53325496412) := w15GeometryArithmetic7045_7
private theorem w153_7045_row7 : rowCheck 2534 2600 1 ⟨330,449,146,146,68,9,20824⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row7 rank_w153_7045_row7 ug_w153_7045_row7 (by decide +kernel)

private theorem stats_w153_7045_row8 : triStatsFast 461 153 153 71 = (2303748, 616126596, 228031860) := by decide +kernel
private theorem rank_w153_7045_row8 : triRankFastB 340 461 153 153 71 = 226185117 := w15GeometryArithmetic7045_8
private theorem ug_w153_7045_row8 : pluckerUGFast 461 153 153 71 614 10 = (555875023, 62747374683) := w15GeometryArithmetic7045_9
private theorem w153_7045_row8 : rowCheck 2534 2600 1 ⟨340,461,153,153,71,10,88501⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row8 rank_w153_7045_row8 ug_w153_7045_row8 (by decide +kernel)

private theorem stats_w153_7045_row9 : triStatsFast 413 136 136 64 = (1641770, 392957175, 144567020) := by decide +kernel
private theorem rank_w153_7045_row9 : triRankFastB 304 413 136 136 64 = 143985410 := w15GeometryArithmetic7045_10
private theorem ug_w153_7045_row9 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := w15GeometryArithmetic7045_11
private theorem w153_7045_row9 : rowCheck 2534 2600 1 ⟨304,413,136,136,64,3,1762⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row9 rank_w153_7045_row9 ug_w153_7045_row9 (by decide +kernel)

private theorem stats_w153_7045_row10 : triStatsFast 87 27 27 12 = (15496, 775008, 267722) := by decide +kernel
private theorem rank_w153_7045_row10 : triRankFastB 64 87 27 27 12 = 292256 := w15GeometryArithmetic7045_12
private theorem ug_w153_7045_row10 : pluckerUGFast 87 27 27 12 114 4 = (640057, 15516111) := w15GeometryArithmetic7045_13
private theorem w153_7045_row10 : rowCheck 2534 2600 2 ⟨64,87,27,27,12,4,128⟩ = true :=
  rowCheck_of_vals stats_w153_7045_row10 rank_w153_7045_row10 ug_w153_7045_row10 (by decide +kernel)

private theorem stats_w153_7045_stage0 : triStatsFast 208 66 66 29 = (200640, 24065875, 8516790) := by decide +kernel
private theorem rank_w153_7045_stage0 : triRankFastB 153 208 66 66 29 = 8935685 := w15GeometryArithmetic7045_14
private theorem ug_w153_7045_stage0 : pluckerUGFast 208 66 66 29 274 48 = (11594311, 984968181) := w15GeometryArithmetic7045_15
private theorem other_w153_7045_stage0 : pluckerUGFast 208 66 66 29 274 9 = (19943939, 1122794809) := w15GeometryArithmetic7045_16
theorem w153_7045_stage0 : skewCheck 2534 2600 25000 9 ⟨153,208,66,66,29,48,146⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage0 rank_w153_7045_stage0 other_w153_7045_stage0 ug_w153_7045_stage0 (by decide +kernel)

private theorem stats_w153_7045_stage1 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem rank_w153_7045_stage1 : triRankFastB 135 184 58 58 26 = 5453679 := w15GeometryArithmetic7045_81
private theorem ug_w153_7045_stage1 : pluckerUGFast 184 58 58 26 242 36 = (7858572, 556636354) := w15GeometryArithmetic7045_82
private theorem other_w153_7045_stage1 : pluckerUGFast 184 58 58 26 242 11 = (11528811, 606379345) := w15GeometryArithmetic7045_83
theorem w153_7045_stage1 : skewCheck 2534 2600 25000 11 ⟨135,184,58,58,26,36,147⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage1 rank_w153_7045_stage1 other_w153_7045_stage1 ug_w153_7045_stage1 (by decide +kernel)

private theorem stats_w153_7045_stage2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w153_7045_stage2 : triRankFastB 134 183 57 57 26 = 5229525 := w15GeometryArithmetic7045_17
private theorem ug_w153_7045_stage2 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := w15GeometryArithmetic7045_18
private theorem other_w153_7045_stage2 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := w15GeometryArithmetic7045_19
theorem w153_7045_stage2 : skewCheck 2534 2600 25000 14 ⟨134,183,57,57,26,28,141⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage2 rank_w153_7045_stage2 other_w153_7045_stage2 ug_w153_7045_stage2 (by decide +kernel)

private theorem stats_w153_7045_stage3 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w153_7045_stage3 : triRankFastB 135 184 58 58 27 = 5483949 := w15GeometryArithmetic7045_84
private theorem ug_w153_7045_stage3 : pluckerUGFast 184 58 58 27 242 28 = (8882560, 580189434) := w15GeometryArithmetic7045_85
private theorem other_w153_7045_stage3 : pluckerUGFast 184 58 58 27 242 19 = (10147334, 597499606) := w15GeometryArithmetic7045_86
theorem w153_7045_stage3 : skewCheck 2534 2600 25000 19 ⟨135,184,58,58,27,28,173⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage3 rank_w153_7045_stage3 other_w153_7045_stage3 ug_w153_7045_stage3 (by decide +kernel)

private theorem stats_w153_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w153_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := w15GeometryArithmetic7045_23
private theorem ug_w153_7045_stage4 : pluckerUGFast 184 57 57 26 241 20 = (9666557, 578537626) := w15GeometryArithmetic7045_24
private theorem other_w153_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := w15GeometryArithmetic7045_25
theorem w153_7045_stage4 : skewCheck 2534 2600 25000 21 ⟨135,184,57,57,26,20,145⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage4 rank_w153_7045_stage4 other_w153_7045_stage4 ug_w153_7045_stage4 (by decide +kernel)

private theorem stats_w153_7045_stage5 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem rank_w153_7045_stage5 : triRankFastB 131 179 54 54 21 = 4380029 := w15GeometryArithmetic7045_26
private theorem ug_w153_7045_stage5 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := w15GeometryArithmetic7045_27
private theorem other_w153_7045_stage5 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := w15GeometryArithmetic7045_28
theorem w153_7045_stage5 : skewCheck 2534 2600 25000 21 ⟨131,179,54,54,21,22,181⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage5 rank_w153_7045_stage5 other_w153_7045_stage5 ug_w153_7045_stage5 (by decide +kernel)

private theorem stats_w153_7045_stage6 : triStatsFast 161 49 49 19 = (85250, 7871830, 2645410) := by decide +kernel
private theorem rank_w153_7045_stage6 : triRankFastB 118 161 49 49 19 = 2942511 := w15GeometryArithmetic7045_87
private theorem ug_w153_7045_stage6 : pluckerUGFast 161 49 49 19 210 17 = (5389720, 281735430) := w15GeometryArithmetic7045_88
private theorem other_w153_7045_stage6 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := w15GeometryArithmetic7045_89
theorem w153_7045_stage6 : skewCheck 2534 2600 25000 19 ⟨118,161,49,49,19,17,161⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage6 rank_w153_7045_stage6 other_w153_7045_stage6 ug_w153_7045_stage6 (by decide +kernel)

private theorem stats_w153_7045_stage7 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w153_7045_stage7 : triRankFastB 109 149 45 45 18 = 2161039 := w15GeometryArithmetic7045_90
private theorem ug_w153_7045_stage7 : pluckerUGFast 149 45 45 18 194 15 = (4023984, 192973325) := w15GeometryArithmetic7045_91
private theorem other_w153_7045_stage7 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := w15GeometryArithmetic7045_92
theorem w153_7045_stage7 : skewCheck 2534 2600 25000 18 ⟨109,149,45,45,18,15,159⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage7 rank_w153_7045_stage7 other_w153_7045_stage7 ug_w153_7045_stage7 (by decide +kernel)

private theorem stats_w153_7045_stage8 : triStatsFast 141 42 42 17 = (56628, 4567407, 1514355) := by decide +kernel
private theorem rank_w153_7045_stage8 : triRankFastB 103 141 42 42 17 = 1706372 := w15GeometryArithmetic7045_93
private theorem ug_w153_7045_stage8 : pluckerUGFast 141 42 42 17 183 14 = (3191350, 144898640) := w15GeometryArithmetic7045_94
private theorem other_w153_7045_stage8 : pluckerUGFast 141 42 42 17 183 17 = (3013114, 143344652) := w15GeometryArithmetic7045_95
theorem w153_7045_stage8 : skewCheck 2534 2600 25000 17 ⟨103,141,42,42,17,14,164⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage8 rank_w153_7045_stage8 other_w153_7045_stage8 ug_w153_7045_stage8 (by decide +kernel)

private theorem stats_w153_7045_stage9 : triStatsFast 134 40 40 15 = (47840, 3667560, 1205160) := by decide +kernel
private theorem rank_w153_7045_stage9 : triRankFastB 98 134 40 40 15 = 1374526 := w15GeometryArithmetic7045_96
private theorem ug_w153_7045_stage9 : pluckerUGFast 134 40 40 15 174 11 = (2692505, 111567165) := w15GeometryArithmetic7045_97
private theorem other_w153_7045_stage9 : pluckerUGFast 134 40 40 15 174 15 = (2478205, 110028198) := w15GeometryArithmetic7045_98
theorem w153_7045_stage9 : skewCheck 2534 2600 25000 15 ⟨98,134,40,40,15,11,142⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage9 rank_w153_7045_stage9 other_w153_7045_stage9 ug_w153_7045_stage9 (by decide +kernel)

private theorem stats_w153_7045_stage10 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem rank_w153_7045_stage10 : triRankFastB 93 127 38 38 15 = 1142870 := w15GeometryArithmetic7045_99
private theorem ug_w153_7045_stage10 : pluckerUGFast 127 38 38 15 165 11 = (2204577, 87531792) := w15GeometryArithmetic7045_100
private theorem other_w153_7045_stage10 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := w15GeometryArithmetic7045_101
theorem w153_7045_stage10 : skewCheck 2534 2600 25000 15 ⟨93,127,38,38,15,11,154⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage10 rank_w153_7045_stage10 other_w153_7045_stage10 ug_w153_7045_stage10 (by decide +kernel)

private theorem stats_w153_7045_stage11 : triStatsFast 124 37 37 15 = (39192, 2780424, 922560) := by decide +kernel
private theorem rank_w153_7045_stage11 : triRankFastB 91 124 37 37 15 = 1050710 := w15GeometryArithmetic7045_102
private theorem ug_w153_7045_stage11 : pluckerUGFast 124 37 37 15 161 9 = (2100921, 78678978) := w15GeometryArithmetic7045_103
private theorem other_w153_7045_stage11 : pluckerUGFast 124 37 37 15 161 15 = (1833929, 76889171) := w15GeometryArithmetic7045_104
theorem w153_7045_stage11 : skewCheck 2534 2600 25000 15 ⟨91,124,37,37,15,9,137⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage11 rank_w153_7045_stage11 other_w153_7045_stage11 ug_w153_7045_stage11 (by decide +kernel)

private theorem stats_w153_7045_stage12 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem rank_w153_7045_stage12 : triRankFastB 88 120 36 36 14 = 920045 := w15GeometryArithmetic7045_43
private theorem ug_w153_7045_stage12 : pluckerUGFast 120 36 36 14 156 9 = (1831091, 66742872) := w15GeometryArithmetic7045_44
private theorem other_w153_7045_stage12 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := w15GeometryArithmetic7045_45
theorem w153_7045_stage12 : skewCheck 2534 2600 25000 14 ⟨88,120,36,36,14,9,142⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage12 rank_w153_7045_stage12 other_w153_7045_stage12 ug_w153_7045_stage12 (by decide +kernel)

private theorem stats_w153_7045_stage13 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w153_7045_stage13 : triRankFastB 85 116 35 35 15 = 834270 := w15GeometryArithmetic7045_46
private theorem ug_w153_7045_stage13 : pluckerUGFast 116 35 35 15 151 8 = (1697224, 58773780) := w15GeometryArithmetic7045_105
private theorem other_w153_7045_stage13 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := w15GeometryArithmetic7045_48
theorem w153_7045_stage13 : skewCheck 2534 2600 25000 15 ⟨85,116,35,35,15,8,142⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage13 rank_w153_7045_stage13 other_w153_7045_stage13 ug_w153_7045_stage13 (by decide +kernel)

private theorem stats_w153_7045_stage14 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w153_7045_stage14 : triRankFastB 82 112 34 34 15 = 738150 := w15GeometryArithmetic7045_106
private theorem ug_w153_7045_stage14 : pluckerUGFast 112 34 34 15 146 7 = (1538067, 50465549) := w15GeometryArithmetic7045_107
private theorem other_w153_7045_stage14 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := w15GeometryArithmetic7045_108
theorem w153_7045_stage14 : skewCheck 2534 2600 25000 15 ⟨82,112,34,34,15,7,139⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage14 rank_w153_7045_stage14 other_w153_7045_stage14 ug_w153_7045_stage14 (by decide +kernel)

private theorem stats_w153_7045_stage15 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem rank_w153_7045_stage15 : triRankFastB 84 115 35 35 17 = 825920 := w15GeometryArithmetic7045_109
private theorem ug_w153_7045_stage15 : pluckerUGFast 115 35 35 17 150 6 = (1792118, 58508368) := w15GeometryArithmetic7045_110
private theorem other_w153_7045_stage15 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := w15GeometryArithmetic7045_111
theorem w153_7045_stage15 : skewCheck 2534 2600 25000 17 ⟨84,115,35,35,17,6,132⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage15 rank_w153_7045_stage15 other_w153_7045_stage15 ug_w153_7045_stage15 (by decide +kernel)

private theorem stats_w153_7045_stage16 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w153_7045_stage16 : triRankFastB 77 105 32 32 14 = 580040 := w15GeometryArithmetic7045_55
private theorem ug_w153_7045_stage16 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := w15GeometryArithmetic7045_56
private theorem other_w153_7045_stage16 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := w15GeometryArithmetic7045_57
theorem w153_7045_stage16 : skewCheck 2534 2600 25000 14 ⟨77,105,32,32,14,6,138⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage16 rank_w153_7045_stage16 other_w153_7045_stage16 ug_w153_7045_stage16 (by decide +kernel)

private theorem stats_w153_7045_stage17 : triStatsFast 112 34 34 16 = (31008, 1991295, 679422) := by decide +kernel
private theorem rank_w153_7045_stage17 : triRankFastB 82 112 34 34 16 = 744998 := w15GeometryArithmetic7045_58
private theorem ug_w153_7045_stage17 : pluckerUGFast 112 34 34 16 146 6 = (1599004, 51114930) := w15GeometryArithmetic7045_59
private theorem other_w153_7045_stage17 : pluckerUGFast 112 34 34 16 146 17 = (1207151, 48558945) := w15GeometryArithmetic7045_60
theorem w153_7045_stage17 : skewCheck 2534 2600 25000 17 ⟨82,112,34,34,16,6,143⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage17 rank_w153_7045_stage17 other_w153_7045_stage17 ug_w153_7045_stage17 (by decide +kernel)

private theorem stats_w153_7045_stage18 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w153_7045_stage18 : triRankFastB 74 101 30 30 13 = 478236 := w15GeometryArithmetic7045_61
private theorem ug_w153_7045_stage18 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := w15GeometryArithmetic7045_62
private theorem other_w153_7045_stage18 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := w15GeometryArithmetic7045_63
theorem w153_7045_stage18 : skewCheck 2534 2600 25000 13 ⟨74,101,30,30,13,5,131⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage18 rank_w153_7045_stage18 other_w153_7045_stage18 ug_w153_7045_stage18 (by decide +kernel)

private theorem stats_w153_7045_stage19 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w153_7045_stage19 : triRankFastB 72 99 29 29 12 = 421680 := w15GeometryArithmetic7045_64
private theorem ug_w153_7045_stage19 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := w15GeometryArithmetic7045_65
private theorem other_w153_7045_stage19 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := w15GeometryArithmetic7045_66
theorem w153_7045_stage19 : skewCheck 2534 2600 25000 12 ⟨72,99,29,29,12,5,136⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage19 rank_w153_7045_stage19 other_w153_7045_stage19 ug_w153_7045_stage19 (by decide +kernel)

private theorem stats_w153_7045_stage20 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w153_7045_stage20 : triRankFastB 71 97 29 29 12 = 408222 := w15GeometryArithmetic7045_67
private theorem ug_w153_7045_stage20 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := w15GeometryArithmetic7045_68
private theorem other_w153_7045_stage20 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := w15GeometryArithmetic7045_69
theorem w153_7045_stage20 : skewCheck 2534 2600 25000 12 ⟨71,97,29,29,12,5,139⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage20 rank_w153_7045_stage20 other_w153_7045_stage20 ug_w153_7045_stage20 (by decide +kernel)

private theorem stats_w153_7045_stage21 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w153_7045_stage21 : triRankFastB 72 98 29 29 13 = 428781 := w15GeometryArithmetic7045_70
private theorem ug_w153_7045_stage21 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := w15GeometryArithmetic7045_71
private theorem other_w153_7045_stage21 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := w15GeometryArithmetic7045_72
theorem w153_7045_stage21 : skewCheck 2534 2600 25000 13 ⟨72,98,29,29,13,5,148⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage21 rank_w153_7045_stage21 other_w153_7045_stage21 ug_w153_7045_stage21 (by decide +kernel)

private theorem stats_w153_7045_stage22 : triStatsFast 173 54 54 25 = (114660, 11414845, 3996785) := by decide +kernel
private theorem rank_w153_7045_stage22 : triRankFastB 127 173 54 54 25 = 4244395 := w15GeometryArithmetic7045_20
private theorem ug_w153_7045_stage22 : pluckerUGFast 173 54 54 25 227 23 = (7217043, 427457431) := w15GeometryArithmetic7045_21
private theorem other_w153_7045_stage22 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := w15GeometryArithmetic7045_22
theorem w153_7045_stage22 : skewCheck 2534 2600 25000 15 ⟨127,173,54,54,25,23,136⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage22 rank_w153_7045_stage22 other_w153_7045_stage22 ug_w153_7045_stage22 (by decide +kernel)

private theorem stats_w153_7045_stage23 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem rank_w153_7045_stage23 : triRankFastB 118 161 50 50 23 = 3164166 := w15GeometryArithmetic7045_76
private theorem ug_w153_7045_stage23 : pluckerUGFast 161 50 50 23 211 19 = (5618332, 300567537) := w15GeometryArithmetic7045_112
private theorem other_w153_7045_stage23 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := w15GeometryArithmetic7045_78
theorem w153_7045_stage23 : skewCheck 2534 2600 25000 16 ⟨118,161,50,50,23,19,138⟩ = true :=
  skewCheck_of_vals stats_w153_7045_stage23 rank_w153_7045_stage23 other_w153_7045_stage23 ug_w153_7045_stage23 (by decide +kernel)

theorem w153_7045_window_dimensions : windowCheck win704653 = true :=
  windowCheck_of_rows (W := win704653) (by decide) (by decide) (by decide) w153_7045_row0 w153_7045_row0 w153_7045_row0 w153_7045_row0 w153_7045_row4 w153_7045_row4 w153_7045_row6 w153_7045_row7 w153_7045_row8 w153_7045_row9 w153_7045_row10 w153_7045_row10

#print axioms w153_7045_window_dimensions

end Koala7000.MiddleBanks
