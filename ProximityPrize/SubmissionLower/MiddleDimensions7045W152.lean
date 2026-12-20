import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W15PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704652 : WindowCert :=
  { lo := 2467, hi := 2533
    ones := ![
    ⟨203,276,89,89,42,1,4602⟩,
    ⟨203,276,89,89,42,1,4602⟩,
    ⟨203,276,89,89,42,1,4602⟩,
    ⟨203,276,89,89,42,1,4602⟩,
    ⟨208,283,91,91,43,2,66182⟩,
    ⟨208,283,91,91,43,2,66182⟩,
    ⟨330,449,145,145,68,8,6357⟩,
    ⟨330,449,146,146,68,9,13617⟩,
    ⟨340,461,153,153,71,10,27029⟩,
    ⟨304,413,136,136,64,3,1687⟩]
    h0 := ⟨64,87,27,27,12,4,132⟩
    h1 := ⟨64,87,27,27,12,4,132⟩
    mI := 0
    skI := ⟨61,227,73,73,35,6,2⟩
    mT := 0
    skT := ⟨61,265,86,86,42,7,2⟩
    mU := 0
    skU := ⟨61,265,86,86,42,7,2⟩
  }

private theorem stats_w152_7045_row0 : triStatsFast 276 89 89 42 = (479880, 76543784, 27638938) := by decide +kernel
private theorem rank_w152_7045_row0 : triRankFastB 203 276 89 89 42 = 28224355 := w15GeometryArithmetic7045_0
private theorem ug_w152_7045_row0 : pluckerUGFast 276 89 89 42 365 1 = (75164180, 4746174016) := w15GeometryArithmetic7045_1
private theorem w152_7045_row0 : rowCheck 2467 2533 1 ⟨203,276,89,89,42,1,4602⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row0 rank_w152_7045_row0 ug_w152_7045_row0 (by decide +kernel)

private theorem stats_w152_7045_row4 : triStatsFast 283 91 91 43 = (514206, 84068908, 30288632) := by decide +kernel
private theorem rank_w152_7045_row4 : triRankFastB 208 283 91 91 43 = 30970105 := w15GeometryArithmetic7045_2
private theorem ug_w152_7045_row4 : pluckerUGFast 283 91 91 43 374 2 = (81173395, 5346086935) := w15GeometryArithmetic7045_3
private theorem w152_7045_row4 : rowCheck 2467 2533 1 ⟨208,283,91,91,43,2,66182⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row4 rank_w152_7045_row4 ug_w152_7045_row4 (by decide +kernel)

private theorem stats_w152_7045_row6 : triStatsFast 449 145 145 68 = (2031705, 527335536, 190849147) := by decide +kernel
private theorem rank_w152_7045_row6 : triRankFastB 330 449 145 145 68 = 193654080 := w15GeometryArithmetic7045_4
private theorem ug_w152_7045_row6 : pluckerUGFast 449 145 145 68 594 8 = (484046212, 52812628998) := w15GeometryArithmetic7045_5
private theorem w152_7045_row6 : rowCheck 2467 2533 1 ⟨330,449,145,145,68,8,6357⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row6 rank_w152_7045_row6 ug_w152_7045_row6 (by decide +kernel)

private theorem stats_w152_7045_row7 : triStatsFast 449 146 146 68 = (2055027, 533863672, 194254159) := by decide +kernel
private theorem rank_w152_7045_row7 : triRankFastB 330 449 146 146 68 = 195635718 := w15GeometryArithmetic7045_6
private theorem ug_w152_7045_row7 : pluckerUGFast 449 146 146 68 595 9 = (485185718, 53325496412) := w15GeometryArithmetic7045_7
private theorem w152_7045_row7 : rowCheck 2467 2533 1 ⟨330,449,146,146,68,9,13617⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row7 rank_w152_7045_row7 ug_w152_7045_row7 (by decide +kernel)

private theorem stats_w152_7045_row8 : triStatsFast 461 153 153 71 = (2303748, 616126596, 228031860) := by decide +kernel
private theorem rank_w152_7045_row8 : triRankFastB 340 461 153 153 71 = 226185117 := w15GeometryArithmetic7045_8
private theorem ug_w152_7045_row8 : pluckerUGFast 461 153 153 71 614 10 = (555875023, 62747374683) := w15GeometryArithmetic7045_9
private theorem w152_7045_row8 : rowCheck 2467 2533 1 ⟨340,461,153,153,71,10,27029⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row8 rank_w152_7045_row8 ug_w152_7045_row8 (by decide +kernel)

private theorem stats_w152_7045_row9 : triStatsFast 413 136 136 64 = (1641770, 392957175, 144567020) := by decide +kernel
private theorem rank_w152_7045_row9 : triRankFastB 304 413 136 136 64 = 143985410 := w15GeometryArithmetic7045_10
private theorem ug_w152_7045_row9 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := w15GeometryArithmetic7045_11
private theorem w152_7045_row9 : rowCheck 2467 2533 1 ⟨304,413,136,136,64,3,1687⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row9 rank_w152_7045_row9 ug_w152_7045_row9 (by decide +kernel)

private theorem stats_w152_7045_row10 : triStatsFast 87 27 27 12 = (15496, 775008, 267722) := by decide +kernel
private theorem rank_w152_7045_row10 : triRankFastB 64 87 27 27 12 = 292256 := w15GeometryArithmetic7045_12
private theorem ug_w152_7045_row10 : pluckerUGFast 87 27 27 12 114 4 = (640057, 15516111) := w15GeometryArithmetic7045_13
private theorem w152_7045_row10 : rowCheck 2467 2533 2 ⟨64,87,27,27,12,4,132⟩ = true :=
  rowCheck_of_vals stats_w152_7045_row10 rank_w152_7045_row10 ug_w152_7045_row10 (by decide +kernel)

private theorem stats_w152_7045_stage0 : triStatsFast 208 66 66 29 = (200640, 24065875, 8516790) := by decide +kernel
private theorem rank_w152_7045_stage0 : triRankFastB 153 208 66 66 29 = 8935685 := w15GeometryArithmetic7045_14
private theorem ug_w152_7045_stage0 : pluckerUGFast 208 66 66 29 274 48 = (11594311, 984968181) := w15GeometryArithmetic7045_15
private theorem other_w152_7045_stage0 : pluckerUGFast 208 66 66 29 274 9 = (19943939, 1122794809) := w15GeometryArithmetic7045_16
theorem w152_7045_stage0 : skewCheck 2467 2533 25000 9 ⟨153,208,66,66,29,48,146⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage0 rank_w152_7045_stage0 other_w152_7045_stage0 ug_w152_7045_stage0 (by decide +kernel)

private theorem stats_w152_7045_stage1 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w152_7045_stage1 : triRankFastB 134 183 57 57 26 = 5229525 := w15GeometryArithmetic7045_17
private theorem ug_w152_7045_stage1 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := w15GeometryArithmetic7045_18
private theorem other_w152_7045_stage1 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := w15GeometryArithmetic7045_19
theorem w152_7045_stage1 : skewCheck 2467 2533 25000 14 ⟨134,183,57,57,26,28,141⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage1 rank_w152_7045_stage1 other_w152_7045_stage1 ug_w152_7045_stage1 (by decide +kernel)

private theorem stats_w152_7045_stage2 : triStatsFast 173 54 54 25 = (114660, 11414845, 3996785) := by decide +kernel
private theorem rank_w152_7045_stage2 : triRankFastB 127 173 54 54 25 = 4244395 := w15GeometryArithmetic7045_20
private theorem ug_w152_7045_stage2 : pluckerUGFast 173 54 54 25 227 23 = (7217043, 427457431) := w15GeometryArithmetic7045_21
private theorem other_w152_7045_stage2 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := w15GeometryArithmetic7045_22
theorem w152_7045_stage2 : skewCheck 2467 2533 25000 15 ⟨127,173,54,54,25,23,137⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage2 rank_w152_7045_stage2 other_w152_7045_stage2 ug_w152_7045_stage2 (by decide +kernel)

private theorem stats_w152_7045_stage3 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w152_7045_stage3 : triRankFastB 135 184 57 57 26 = 5321541 := w15GeometryArithmetic7045_23
private theorem ug_w152_7045_stage3 : pluckerUGFast 184 57 57 26 241 20 = (9666557, 578537626) := w15GeometryArithmetic7045_24
private theorem other_w152_7045_stage3 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := w15GeometryArithmetic7045_25
theorem w152_7045_stage3 : skewCheck 2467 2533 25000 21 ⟨135,184,57,57,26,20,146⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage3 rank_w152_7045_stage3 other_w152_7045_stage3 ug_w152_7045_stage3 (by decide +kernel)

private theorem stats_w152_7045_stage4 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem rank_w152_7045_stage4 : triRankFastB 131 179 54 54 21 = 4380029 := w15GeometryArithmetic7045_26
private theorem ug_w152_7045_stage4 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := w15GeometryArithmetic7045_27
private theorem other_w152_7045_stage4 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := w15GeometryArithmetic7045_28
theorem w152_7045_stage4 : skewCheck 2467 2533 25000 21 ⟨131,179,54,54,21,22,183⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage4 rank_w152_7045_stage4 other_w152_7045_stage4 ug_w152_7045_stage4 (by decide +kernel)

private theorem stats_w152_7045_stage5 : triStatsFast 165 50 50 18 = (88407, 8360836, 2769440) := by decide +kernel
private theorem rank_w152_7045_stage5 : triRankFastB 121 165 50 50 18 = 3135208 := w15GeometryArithmetic7045_29
private theorem ug_w152_7045_stage5 : pluckerUGFast 165 50 50 18 215 18 = (5674779, 306718336) := w15GeometryArithmetic7045_30
private theorem other_w152_7045_stage5 : pluckerUGFast 165 50 50 18 215 18 = (5674779, 306718336) := w15GeometryArithmetic7045_30
theorem w152_7045_stage5 : skewCheck 2467 2533 25000 18 ⟨121,165,50,50,18,18,170⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage5 rank_w152_7045_stage5 other_w152_7045_stage5 ug_w152_7045_stage5 (by decide +kernel)

private theorem stats_w152_7045_stage6 : triStatsFast 153 46 46 17 = (70740, 6197625, 2046381) := by decide +kernel
private theorem rank_w152_7045_stage6 : triRankFastB 112 153 46 46 17 = 2320503 := w15GeometryArithmetic7045_31
private theorem ug_w152_7045_stage6 : pluckerUGFast 153 46 46 17 199 14 = (4421302, 213348267) := w15GeometryArithmetic7045_32
private theorem other_w152_7045_stage6 : pluckerUGFast 153 46 46 17 199 17 = (4189212, 211369626) := w15GeometryArithmetic7045_33
theorem w152_7045_stage6 : skewCheck 2467 2533 25000 17 ⟨112,153,46,46,17,14,149⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage6 rank_w152_7045_stage6 other_w152_7045_stage6 ug_w152_7045_stage6 (by decide +kernel)

private theorem stats_w152_7045_stage7 : triStatsFast 142 43 43 16 = (57834, 4706688, 1564476) := by decide +kernel
private theorem rank_w152_7045_stage7 : triRankFastB 104 142 43 43 16 = 1761621 := w15GeometryArithmetic7045_34
private theorem ug_w152_7045_stage7 : pluckerUGFast 142 43 43 16 185 13 = (3356886, 150231041) := w15GeometryArithmetic7045_35
private theorem other_w152_7045_stage7 : pluckerUGFast 142 43 43 16 185 16 = (3167304, 148721428) := w15GeometryArithmetic7045_36
theorem w152_7045_stage7 : skewCheck 2467 2533 25000 16 ⟨104,142,43,43,16,13,153⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage7 rank_w152_7045_stage7 other_w152_7045_stage7 ug_w152_7045_stage7 (by decide +kernel)

private theorem stats_w152_7045_stage8 : triStatsFast 137 40 40 15 = (49088, 3837288, 1237440) := by decide +kernel
private theorem rank_w152_7045_stage8 : triRankFastB 100 137 40 40 15 = 1440676 := w15GeometryArithmetic7045_37
private theorem ug_w152_7045_stage8 : pluckerUGFast 137 40 40 15 177 13 = (2721733, 119451840) := w15GeometryArithmetic7045_38
private theorem other_w152_7045_stage8 : pluckerUGFast 137 40 40 15 177 15 = (2616211, 118632131) := w15GeometryArithmetic7045_39
theorem w152_7045_stage8 : skewCheck 2467 2533 25000 15 ⟨100,137,40,40,15,13,167⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage8 rank_w152_7045_stage8 other_w152_7045_stage8 ug_w152_7045_stage8 (by decide +kernel)

private theorem stats_w152_7045_stage9 : triStatsFast 130 39 39 16 = (45492, 3385856, 1130704) := by decide +kernel
private theorem rank_w152_7045_stage9 : triRankFastB 95 130 39 39 16 = 1264246 := w15GeometryArithmetic7045_40
private theorem ug_w152_7045_stage9 : pluckerUGFast 130 39 39 16 169 10 = (2522927, 99974301) := w15GeometryArithmetic7045_41
private theorem other_w152_7045_stage9 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := w15GeometryArithmetic7045_42
theorem w152_7045_stage9 : skewCheck 2467 2533 25000 16 ⟨95,130,39,39,16,10,142⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage9 rank_w152_7045_stage9 other_w152_7045_stage9 ug_w152_7045_stage9 (by decide +kernel)

private theorem stats_w152_7045_stage10 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem rank_w152_7045_stage10 : triRankFastB 88 120 36 36 14 = 920045 := w15GeometryArithmetic7045_43
private theorem ug_w152_7045_stage10 : pluckerUGFast 120 36 36 14 156 9 = (1831091, 66742872) := w15GeometryArithmetic7045_44
private theorem other_w152_7045_stage10 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := w15GeometryArithmetic7045_45
theorem w152_7045_stage10 : skewCheck 2467 2533 25000 14 ⟨88,120,36,36,14,9,147⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage10 rank_w152_7045_stage10 other_w152_7045_stage10 ug_w152_7045_stage10 (by decide +kernel)

private theorem stats_w152_7045_stage11 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w152_7045_stage11 : triRankFastB 85 116 35 35 15 = 834270 := w15GeometryArithmetic7045_46
private theorem ug_w152_7045_stage11 : pluckerUGFast 116 35 35 15 151 7 = (1744470, 58985303) := w15GeometryArithmetic7045_47
private theorem other_w152_7045_stage11 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := w15GeometryArithmetic7045_48
theorem w152_7045_stage11 : skewCheck 2467 2533 25000 15 ⟨85,116,35,35,15,7,132⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage11 rank_w152_7045_stage11 other_w152_7045_stage11 ug_w152_7045_stage11 (by decide +kernel)

private theorem stats_w152_7045_stage12 : triStatsFast 108 33 33 14 = (27750, 1719650, 584750) := by decide +kernel
private theorem rank_w152_7045_stage12 : triRankFastB 79 108 33 33 14 = 641240 := w15GeometryArithmetic7045_49
private theorem ug_w152_7045_stage12 : pluckerUGFast 108 33 33 14 141 6 = (1371916, 42505206) := w15GeometryArithmetic7045_50
private theorem other_w152_7045_stage12 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := w15GeometryArithmetic7045_51
theorem w152_7045_stage12 : skewCheck 2467 2533 25000 14 ⟨79,108,33,33,14,6,132⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage12 rank_w152_7045_stage12 other_w152_7045_stage12 ug_w152_7045_stage12 (by decide +kernel)

private theorem stats_w152_7045_stage13 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem rank_w152_7045_stage13 : triRankFastB 80 109 33 33 15 = 668974 := w15GeometryArithmetic7045_52
private theorem ug_w152_7045_stage13 : pluckerUGFast 109 33 33 15 142 6 = (1419490, 44409945) := w15GeometryArithmetic7045_53
private theorem other_w152_7045_stage13 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := w15GeometryArithmetic7045_54
theorem w152_7045_stage13 : skewCheck 2467 2533 25000 15 ⟨80,109,33,33,15,6,139⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage13 rank_w152_7045_stage13 other_w152_7045_stage13 ug_w152_7045_stage13 (by decide +kernel)

private theorem stats_w152_7045_stage14 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w152_7045_stage14 : triRankFastB 77 105 32 32 14 = 580040 := w15GeometryArithmetic7045_55
private theorem ug_w152_7045_stage14 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := w15GeometryArithmetic7045_56
private theorem other_w152_7045_stage14 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := w15GeometryArithmetic7045_57
theorem w152_7045_stage14 : skewCheck 2467 2533 25000 14 ⟨77,105,32,32,14,6,144⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage14 rank_w152_7045_stage14 other_w152_7045_stage14 ug_w152_7045_stage14 (by decide +kernel)

private theorem stats_w152_7045_stage15 : triStatsFast 112 34 34 16 = (31008, 1991295, 679422) := by decide +kernel
private theorem rank_w152_7045_stage15 : triRankFastB 82 112 34 34 16 = 744998 := w15GeometryArithmetic7045_58
private theorem ug_w152_7045_stage15 : pluckerUGFast 112 34 34 16 146 6 = (1599004, 51114930) := w15GeometryArithmetic7045_59
private theorem other_w152_7045_stage15 : pluckerUGFast 112 34 34 16 146 17 = (1207151, 48558945) := w15GeometryArithmetic7045_60
theorem w152_7045_stage15 : skewCheck 2467 2533 25000 17 ⟨82,112,34,34,16,6,148⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage15 rank_w152_7045_stage15 other_w152_7045_stage15 ug_w152_7045_stage15 (by decide +kernel)

private theorem stats_w152_7045_stage16 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w152_7045_stage16 : triRankFastB 74 101 30 30 13 = 478236 := w15GeometryArithmetic7045_61
private theorem ug_w152_7045_stage16 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := w15GeometryArithmetic7045_62
private theorem other_w152_7045_stage16 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := w15GeometryArithmetic7045_63
theorem w152_7045_stage16 : skewCheck 2467 2533 25000 13 ⟨74,101,30,30,13,5,137⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage16 rank_w152_7045_stage16 other_w152_7045_stage16 ug_w152_7045_stage16 (by decide +kernel)

private theorem stats_w152_7045_stage17 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w152_7045_stage17 : triRankFastB 72 99 29 29 12 = 421680 := w15GeometryArithmetic7045_64
private theorem ug_w152_7045_stage17 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := w15GeometryArithmetic7045_65
private theorem other_w152_7045_stage17 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := w15GeometryArithmetic7045_66
theorem w152_7045_stage17 : skewCheck 2467 2533 25000 12 ⟨72,99,29,29,12,5,143⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage17 rank_w152_7045_stage17 other_w152_7045_stage17 ug_w152_7045_stage17 (by decide +kernel)

private theorem stats_w152_7045_stage18 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w152_7045_stage18 : triRankFastB 71 97 29 29 12 = 408222 := w15GeometryArithmetic7045_67
private theorem ug_w152_7045_stage18 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := w15GeometryArithmetic7045_68
private theorem other_w152_7045_stage18 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := w15GeometryArithmetic7045_69
theorem w152_7045_stage18 : skewCheck 2467 2533 25000 12 ⟨71,97,29,29,12,5,146⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage18 rank_w152_7045_stage18 other_w152_7045_stage18 ug_w152_7045_stage18 (by decide +kernel)

private theorem stats_w152_7045_stage19 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w152_7045_stage19 : triRankFastB 72 98 29 29 13 = 428781 := w15GeometryArithmetic7045_70
private theorem ug_w152_7045_stage19 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := w15GeometryArithmetic7045_71
private theorem other_w152_7045_stage19 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := w15GeometryArithmetic7045_72
theorem w152_7045_stage19 : skewCheck 2467 2533 25000 13 ⟨72,98,29,29,13,5,156⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage19 rank_w152_7045_stage19 other_w152_7045_stage19 ug_w152_7045_stage19 (by decide +kernel)

private theorem stats_w152_7045_stage20 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem rank_w152_7045_stage20 : triRankFastB 134 183 56 56 25 = 5068101 := w15GeometryArithmetic7045_73
private theorem ug_w152_7045_stage20 : pluckerUGFast 183 56 56 25 239 25 = (8560572, 542162550) := w15GeometryArithmetic7045_74
private theorem other_w152_7045_stage20 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := w15GeometryArithmetic7045_75
theorem w152_7045_stage20 : skewCheck 2467 2533 25000 20 ⟨134,183,56,56,25,25,172⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage20 rank_w152_7045_stage20 other_w152_7045_stage20 ug_w152_7045_stage20 (by decide +kernel)

private theorem stats_w152_7045_stage21 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem rank_w152_7045_stage21 : triRankFastB 118 161 50 50 23 = 3164166 := w15GeometryArithmetic7045_76
private theorem ug_w152_7045_stage21 : pluckerUGFast 161 50 50 23 211 20 = (5524285, 299503144) := w15GeometryArithmetic7045_77
private theorem other_w152_7045_stage21 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := w15GeometryArithmetic7045_78
theorem w152_7045_stage21 : skewCheck 2467 2533 25000 16 ⟨118,161,50,50,23,20,146⟩ = true :=
  skewCheck_of_vals stats_w152_7045_stage21 rank_w152_7045_stage21 other_w152_7045_stage21 ug_w152_7045_stage21 (by decide +kernel)

theorem w152_7045_window_dimensions : windowCheck win704652 = true :=
  windowCheck_of_rows (W := win704652) (by decide) (by decide) (by decide) w152_7045_row0 w152_7045_row0 w152_7045_row0 w152_7045_row0 w152_7045_row4 w152_7045_row4 w152_7045_row6 w152_7045_row7 w152_7045_row8 w152_7045_row9 w152_7045_row10 w152_7045_row10

#print axioms w152_7045_window_dimensions

end Koala7000.MiddleBanks
