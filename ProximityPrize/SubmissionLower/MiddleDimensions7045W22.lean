import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W22PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704522 : WindowCert :=
  { lo := 3281, hi := 3349
    ones := ![
    ⟨195,265,87,87,42,1,136840⟩,
    ⟨195,265,87,87,42,1,136840⟩,
    ⟨195,265,87,87,42,1,136840⟩,
    ⟨195,265,87,87,42,1,136840⟩,
    ⟨196,267,86,86,40,1,109055⟩,
    ⟨196,267,86,86,40,1,109055⟩,
    ⟨323,439,143,143,67,6,11667⟩,
    ⟨366,498,162,162,78,8,14330⟩,
    ⟨372,506,165,165,78,9,62427⟩,
    ⟨375,510,167,167,79,4,2450⟩]
    h0 := ⟨44,60,18,18,8,2,98⟩
    h1 := ⟨44,60,18,18,8,2,98⟩
    mI := 0
    skI := ⟨44,231,74,74,35,4,1⟩
    mT := 0
    skT := ⟨44,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨44,229,73,73,35,6,1⟩
  }

private theorem stats_w22_7045_row0 : triStatsFast 265 87 87 42 = (440105, 67559579, 24786748) := by decide +kernel
private theorem rank_w22_7045_row0 : triRankFastB 195 265 87 87 42 = 24805577 := w22GeometryArithmetic7045_0
private theorem ug_w22_7045_row0 : pluckerUGFast 265 87 87 42 352 1 = (66296884, 4001463623) := w22GeometryArithmetic7045_1
private theorem w22_7045_row0 : rowCheck 3281 3349 1 ⟨195,265,87,87,42,1,136840⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row0 rank_w22_7045_row0 ug_w22_7045_row0 (by decide +kernel)

private theorem stats_w22_7045_row4 : triStatsFast 267 86 86 40 = (433575, 66891951, 24107877) := by decide +kernel
private theorem rank_w22_7045_row4 : triRankFastB 196 267 86 86 40 = 24566072 := w22GeometryArithmetic7045_2
private theorem ug_w22_7045_row4 : pluckerUGFast 267 86 86 40 353 1 = (65645978, 4015690130) := w22GeometryArithmetic7045_3
private theorem w22_7045_row4 : rowCheck 3281 3349 1 ⟨196,267,86,86,40,1,109055⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row4 rank_w22_7045_row4 ug_w22_7045_row4 (by decide +kernel)

private theorem stats_w22_7045_row6 : triStatsFast 439 143 143 67 = (1929466, 490194320, 178682988) := by decide +kernel
private theorem rank_w22_7045_row6 : triRankFastB 323 439 143 143 67 = 180006052 := w22GeometryArithmetic7045_4
private theorem ug_w22_7045_row6 : pluckerUGFast 439 143 143 67 582 6 = (458591013, 47921353264) := w22GeometryArithmetic7045_5
private theorem w22_7045_row6 : rowCheck 3281 3349 1 ⟨323,439,143,143,67,6,11667⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row6 rank_w22_7045_row6 ug_w22_7045_row6 (by decide +kernel)

private theorem stats_w22_7045_row7 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w22_7045_row7 : triRankFastB 366 498 162 162 78 = 296230095 := w22GeometryArithmetic7045_6
private theorem ug_w22_7045_row7 : pluckerUGFast 498 162 162 78 660 8 = (748304342, 89604094850) := w22GeometryArithmetic7045_7
private theorem w22_7045_row7 : rowCheck 3281 3349 1 ⟨366,498,162,162,78,8,14330⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row7 rank_w22_7045_row7 ug_w22_7045_row7 (by decide +kernel)

private theorem stats_w22_7045_row8 : triStatsFast 506 165 165 78 = (2951124, 864317828, 315583828) := by decide +kernel
private theorem rank_w22_7045_row8 : triRankFastB 372 506 165 165 78 = 316552136 := w22GeometryArithmetic7045_8
private theorem ug_w22_7045_row8 : pluckerUGFast 506 165 165 78 671 9 = (793401801, 97176648624) := w22GeometryArithmetic7045_9
private theorem w22_7045_row8 : rowCheck 3281 3349 1 ⟨372,506,165,165,78,9,62427⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row8 rank_w22_7045_row8 ug_w22_7045_row8 (by decide +kernel)

private theorem stats_w22_7045_row9 : triStatsFast 510 167 167 79 = (3043800, 898999680, 329417160) := by decide +kernel
private theorem rank_w22_7045_row9 : triRankFastB 375 510 167 167 79 = 328942089 := w22GeometryArithmetic7045_10
private theorem ug_w22_7045_row9 : pluckerUGFast 510 167 167 79 677 4 = (864533296, 101921838630) := w22GeometryArithmetic7045_11
private theorem w22_7045_row9 : rowCheck 3281 3349 1 ⟨375,510,167,167,79,4,2450⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row9 rank_w22_7045_row9 ug_w22_7045_row9 (by decide +kernel)

private theorem stats_w22_7045_row10 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem rank_w22_7045_row10 : triRankFastB 44 60 18 18 8 = 67274 := w22GeometryArithmetic7045_12
private theorem ug_w22_7045_row10 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := w22GeometryArithmetic7045_13
private theorem w22_7045_row10 : rowCheck 3281 3349 2 ⟨44,60,18,18,8,2,98⟩ = true :=
  rowCheck_of_vals stats_w22_7045_row10 rank_w22_7045_row10 ug_w22_7045_row10 (by decide +kernel)

private theorem stats_w22_7045_stage0 : triStatsFast 231 74 74 35 = (280800, 37453560, 13441170) := by decide +kernel
private theorem rank_w22_7045_stage0 : triRankFastB 170 231 74 74 35 = 13870385 := w22GeometryArithmetic7045_14
private theorem ug_w22_7045_stage0 : pluckerUGFast 231 74 74 35 305 76 = (13192412, 1450661377) := w22GeometryArithmetic7045_15
private theorem other_w22_7045_stage0 : pluckerUGFast 231 74 74 35 305 5 = (33838974, 1945438929) := w22GeometryArithmetic7045_16
theorem w22_7045_stage0 : skewCheck 3281 3349 25000 5 ⟨170,231,74,74,35,76,153⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage0 rank_w22_7045_stage0 other_w22_7045_stage0 ug_w22_7045_stage0 (by decide +kernel)

private theorem stats_w22_7045_stage1 : triStatsFast 202 64 64 32 = (186219, 21688887, 7717776) := by decide +kernel
private theorem rank_w22_7045_stage1 : triRankFastB 148 202 64 64 32 = 7982139 := w22GeometryArithmetic7045_17
private theorem ug_w22_7045_stage1 : pluckerUGFast 202 64 64 32 266 48 = (10232390, 854599920) := w22GeometryArithmetic7045_18
private theorem other_w22_7045_stage1 : pluckerUGFast 202 64 64 32 266 9 = (17889368, 982661012) := w22GeometryArithmetic7045_19
theorem w22_7045_stage1 : skewCheck 3281 3349 25000 9 ⟨148,202,64,64,32,48,146⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage1 rank_w22_7045_stage1 other_w22_7045_stage1 ug_w22_7045_stage1 (by decide +kernel)

private theorem stats_w22_7045_stage2 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w22_7045_stage2 : triRankFastB 146 199 63 63 30 = 7525391 := w22GeometryArithmetic7045_20
private theorem ug_w22_7045_stage2 : pluckerUGFast 199 63 63 30 262 37 = (11136937, 837348373) := w22GeometryArithmetic7045_21
private theorem other_w22_7045_stage2 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := w22GeometryArithmetic7045_22
theorem w22_7045_stage2 : skewCheck 3281 3349 25000 14 ⟨146,199,63,63,30,37,151⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage2 rank_w22_7045_stage2 other_w22_7045_stage2 ug_w22_7045_stage2 (by decide +kernel)

private theorem stats_w22_7045_stage3 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem rank_w22_7045_stage3 : triRankFastB 138 188 59 59 28 = 5943739 := w22GeometryArithmetic7045_23
private theorem ug_w22_7045_stage3 : pluckerUGFast 188 59 59 28 247 32 = (9157431, 633055939) := w22GeometryArithmetic7045_24
private theorem other_w22_7045_stage3 : pluckerUGFast 188 59 59 28 247 17 = (11389038, 665081967) := w22GeometryArithmetic7045_25
theorem w22_7045_stage3 : skewCheck 3281 3349 25000 17 ⟨138,188,59,59,28,32,164⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage3 rank_w22_7045_stage3 other_w22_7045_stage3 ug_w22_7045_stage3 (by decide +kernel)

private theorem stats_w22_7045_stage4 : triStatsFast 178 57 57 27 = (130634, 13424922, 4810624) := by decide +kernel
private theorem rank_w22_7045_stage4 : triRankFastB 131 178 57 57 27 = 4981277 := w22GeometryArithmetic7045_26
private theorem ug_w22_7045_stage4 : pluckerUGFast 178 57 57 27 235 25 = (8284204, 509965176) := w22GeometryArithmetic7045_27
private theorem other_w22_7045_stage4 : pluckerUGFast 178 57 57 27 235 19 = (9087983, 520160868) := w22GeometryArithmetic7045_28
theorem w22_7045_stage4 : skewCheck 3281 3349 25000 19 ⟨131,178,57,57,27,25,155⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage4 rank_w22_7045_stage4 other_w22_7045_stage4 ug_w22_7045_stage4 (by decide +kernel)

private theorem stats_w22_7045_stage5 : triStatsFast 182 55 55 21 = (119735, 12487475, 4165007) := by decide +kernel
private theorem rank_w22_7045_stage5 : triRankFastB 133 182 55 55 21 = 4642060 := w22GeometryArithmetic7045_29
private theorem ug_w22_7045_stage5 : pluckerUGFast 182 55 55 21 237 24 = (7970828, 498382157) := w22GeometryArithmetic7045_30
private theorem other_w22_7045_stage5 : pluckerUGFast 182 55 55 21 237 21 = (8326816, 502956532) := w22GeometryArithmetic7045_31
theorem w22_7045_stage5 : skewCheck 3281 3349 25000 21 ⟨133,182,55,55,21,24,174⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage5 rank_w22_7045_stage5 other_w22_7045_stage5 ug_w22_7045_stage5 (by decide +kernel)

private theorem stats_w22_7045_stage6 : triStatsFast 156 47 47 17 = (74493, 6655917, 2194755) := by decide +kernel
private theorem rank_w22_7045_stage6 : triRankFastB 114 156 47 47 17 = 2480775 := w22GeometryArithmetic7045_32
private theorem ug_w22_7045_stage6 : pluckerUGFast 156 47 47 17 203 19 = (4371722, 229984692) := w22GeometryArithmetic7045_33
private theorem other_w22_7045_stage6 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := w22GeometryArithmetic7045_34
theorem w22_7045_stage6 : skewCheck 3281 3349 25000 17 ⟨114,156,47,47,17,19,159⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage6 rank_w22_7045_stage6 other_w22_7045_stage6 ug_w22_7045_stage6 (by decide +kernel)

private theorem stats_w22_7045_stage7 : triStatsFast 140 42 42 16 = (55080, 4414509, 1460538) := by decide +kernel
private theorem rank_w22_7045_stage7 : triRankFastB 102 140 42 42 16 = 1636580 := w22GeometryArithmetic7045_35
private theorem ug_w22_7045_stage7 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := w22GeometryArithmetic7045_36
private theorem other_w22_7045_stage7 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := w22GeometryArithmetic7045_36
theorem w22_7045_stage7 : skewCheck 3281 3349 25000 16 ⟨102,140,42,42,16,16,152⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage7 rank_w22_7045_stage7 other_w22_7045_stage7 ug_w22_7045_stage7 (by decide +kernel)

private theorem stats_w22_7045_stage8 : triStatsFast 130 38 38 15 = (43008, 3190816, 1036992) := by decide +kernel
private theorem rank_w22_7045_stage8 : triRankFastB 95 130 38 38 15 = 1200860 := w22GeometryArithmetic7045_37
private theorem ug_w22_7045_stage8 : pluckerUGFast 130 38 38 15 168 13 = (2231695, 94056161) := w22GeometryArithmetic7045_38
private theorem other_w22_7045_stage8 : pluckerUGFast 130 38 38 15 168 15 = (2141439, 93342964) := w22GeometryArithmetic7045_39
theorem w22_7045_stage8 : skewCheck 3281 3349 25000 15 ⟨95,130,38,38,15,13,139⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage8 rank_w22_7045_stage8 other_w22_7045_stage8 ug_w22_7045_stage8 (by decide +kernel)

private theorem stats_w22_7045_stage9 : triStatsFast 122 36 36 13 = (35280, 2458820, 795025) := by decide +kernel
private theorem rank_w22_7045_stage9 : triRankFastB 89 122 36 36 13 = 920447 := w22GeometryArithmetic7045_40
private theorem ug_w22_7045_stage9 : pluckerUGFast 122 36 36 13 158 10 = (1808934, 68513868) := w22GeometryArithmetic7045_41
private theorem other_w22_7045_stage9 : pluckerUGFast 122 36 36 13 158 13 = (1689766, 67763709) := w22GeometryArithmetic7045_42
theorem w22_7045_stage9 : skewCheck 3281 3349 25000 13 ⟨89,122,36,36,13,10,119⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage9 rank_w22_7045_stage9 other_w22_7045_stage9 ug_w22_7045_stage9 (by decide +kernel)

private theorem stats_w22_7045_stage10 : triStatsFast 113 34 34 13 = (29876, 1933239, 640549) := by decide +kernel
private theorem rank_w22_7045_stage10 : triRankFastB 83 113 34 34 13 = 731308 := w22GeometryArithmetic7045_43
private theorem ug_w22_7045_stage10 : pluckerUGFast 113 34 34 13 147 9 = (1430676, 49708881) := w22GeometryArithmetic7045_44
private theorem other_w22_7045_stage10 : pluckerUGFast 113 34 34 13 147 13 = (1296173, 48885145) := w22GeometryArithmetic7045_45
theorem w22_7045_stage10 : skewCheck 3281 3349 25000 13 ⟨83,113,34,34,13,9,118⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage10 rank_w22_7045_stage10 other_w22_7045_stage10 ug_w22_7045_stage10 (by decide +kernel)

private theorem stats_w22_7045_stage11 : triStatsFast 108 32 32 12 = (25389, 1567202, 510874) := by decide +kernel
private theorem rank_w22_7045_stage11 : triRankFastB 79 108 32 32 12 = 590222 := w22GeometryArithmetic7045_46
private theorem ug_w22_7045_stage11 : pluckerUGFast 108 32 32 12 140 8 = (1181011, 38840884) := w22GeometryArithmetic7045_47
private theorem other_w22_7045_stage11 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := w22GeometryArithmetic7045_48
theorem w22_7045_stage11 : skewCheck 3281 3349 25000 12 ⟨79,108,32,32,12,8,114⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage11 rank_w22_7045_stage11 other_w22_7045_stage11 ug_w22_7045_stage11 (by decide +kernel)

private theorem stats_w22_7045_stage12 : triStatsFast 103 30 30 12 = (21983, 1291563, 418379) := by decide +kernel
private theorem rank_w22_7045_stage12 : triRankFastB 75 103 30 30 12 = 483729 := w22GeometryArithmetic7045_49
private theorem ug_w22_7045_stage12 : pluckerUGFast 103 30 30 12 133 8 = (964670, 30669056) := w22GeometryArithmetic7045_50
private theorem other_w22_7045_stage12 : pluckerUGFast 103 30 30 12 133 12 = (866481, 30115835) := w22GeometryArithmetic7045_51
theorem w22_7045_stage12 : skewCheck 3281 3349 25000 12 ⟨75,103,30,30,12,8,125⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage12 rank_w22_7045_stage12 other_w22_7045_stage12 ug_w22_7045_stage12 (by decide +kernel)

private theorem stats_w22_7045_stage13 : triStatsFast 104 30 30 13 = (22680, 1344021, 435792) := by decide +kernel
private theorem rank_w22_7045_stage13 : triRankFastB 76 104 30 30 13 = 508731 := w22GeometryArithmetic7045_52
private theorem ug_w22_7045_stage13 : pluckerUGFast 104 30 30 13 134 7 = (1035894, 32434345) := w22GeometryArithmetic7045_53
private theorem other_w22_7045_stage13 : pluckerUGFast 104 30 30 13 134 13 = (881977, 31561075) := w22GeometryArithmetic7045_54
theorem w22_7045_stage13 : skewCheck 3281 3349 25000 13 ⟨76,104,30,30,13,7,118⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage13 rank_w22_7045_stage13 other_w22_7045_stage13 ug_w22_7045_stage13 (by decide +kernel)

private theorem stats_w22_7045_stage14 : triStatsFast 100 30 30 12 = (21242, 1215981, 403910) := by decide +kernel
private theorem rank_w22_7045_stage14 : triRankFastB 73 100 30 30 12 = 454333 := w22GeometryArithmetic7045_55
private theorem ug_w22_7045_stage14 : pluckerUGFast 100 30 30 12 130 7 = (927813, 27892509) := w22GeometryArithmetic7045_56
private theorem other_w22_7045_stage14 : pluckerUGFast 100 30 30 12 130 13 = (784688, 27084977) := w22GeometryArithmetic7045_57
theorem w22_7045_stage14 : skewCheck 3281 3349 25000 13 ⟨73,100,30,30,12,7,127⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage14 rank_w22_7045_stage14 other_w22_7045_stage14 ug_w22_7045_stage14 (by decide +kernel)

private theorem stats_w22_7045_stage15 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w22_7045_stage15 : triRankFastB 72 99 29 29 12 = 421680 := w22GeometryArithmetic7045_58
private theorem ug_w22_7045_stage15 : pluckerUGFast 99 29 29 12 128 6 = (889758, 25964660) := w22GeometryArithmetic7045_59
private theorem other_w22_7045_stage15 : pluckerUGFast 99 29 29 12 128 13 = (729082, 25100642) := w22GeometryArithmetic7045_60
theorem w22_7045_stage15 : skewCheck 3281 3349 25000 13 ⟨72,99,29,29,12,6,118⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage15 rank_w22_7045_stage15 other_w22_7045_stage15 ug_w22_7045_stage15 (by decide +kernel)

private theorem stats_w22_7045_stage16 : triStatsFast 105 31 31 13 = (24073, 1444247, 476126) := by decide +kernel
private theorem rank_w22_7045_stage16 : triRankFastB 77 105 31 31 13 = 547431 := w22GeometryArithmetic7045_61
private theorem ug_w22_7045_stage16 : pluckerUGFast 105 31 31 13 136 7 = (1113850, 34946685) := w22GeometryArithmetic7045_62
private theorem other_w22_7045_stage16 : pluckerUGFast 105 31 31 13 136 16 = (879921, 33404829) := w22GeometryArithmetic7045_63
theorem w22_7045_stage16 : skewCheck 3281 3349 25000 16 ⟨77,105,31,31,13,7,143⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage16 rank_w22_7045_stage16 other_w22_7045_stage16 ug_w22_7045_stage16 (by decide +kernel)

private theorem stats_w22_7045_stage17 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w22_7045_stage17 : triRankFastB 65 89 26 26 11 = 283355 := w22GeometryArithmetic7045_64
private theorem ug_w22_7045_stage17 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w22GeometryArithmetic7045_65
private theorem other_w22_7045_stage17 : pluckerUGFast 89 26 26 11 115 11 = (494844, 15110737) := w22GeometryArithmetic7045_66
theorem w22_7045_stage17 : skewCheck 3281 3349 25000 11 ⟨65,89,26,26,11,5,112⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage17 rank_w22_7045_stage17 other_w22_7045_stage17 ug_w22_7045_stage17 (by decide +kernel)

private theorem stats_w22_7045_stage18 : triStatsFast 100 29 29 12 = (20241, 1154010, 373880) := by decide +kernel
private theorem rank_w22_7045_stage18 : triRankFastB 73 100 29 29 12 = 435369 := w22GeometryArithmetic7045_67
private theorem ug_w22_7045_stage18 : pluckerUGFast 100 29 29 12 129 6 = (910309, 26849723) := w22GeometryArithmetic7045_68
private theorem other_w22_7045_stage18 : pluckerUGFast 100 29 29 12 129 15 = (710025, 25652348) := w22GeometryArithmetic7045_69
theorem w22_7045_stage18 : skewCheck 3281 3349 25000 15 ⟨73,100,29,29,12,6,139⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage18 rank_w22_7045_stage18 other_w22_7045_stage18 ug_w22_7045_stage18 (by decide +kernel)

private theorem stats_w22_7045_stage19 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w22_7045_stage19 : triRankFastB 65 89 26 26 11 = 283355 := w22GeometryArithmetic7045_64
private theorem ug_w22_7045_stage19 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w22GeometryArithmetic7045_65
private theorem other_w22_7045_stage19 : pluckerUGFast 89 26 26 11 115 12 = (480526, 15011439) := w22GeometryArithmetic7045_70
theorem w22_7045_stage19 : skewCheck 3281 3349 25000 12 ⟨65,89,26,26,11,5,125⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage19 rank_w22_7045_stage19 other_w22_7045_stage19 ug_w22_7045_stage19 (by decide +kernel)

private theorem stats_w22_7045_stage20 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w22_7045_stage20 : triRankFastB 61 83 24 24 10 = 216039 := w22GeometryArithmetic7045_71
private theorem ug_w22_7045_stage20 : pluckerUGFast 83 24 24 10 107 5 = (443802, 10921404) := w22GeometryArithmetic7045_72
private theorem other_w22_7045_stage20 : pluckerUGFast 83 24 24 10 107 10 = (374294, 10625007) := w22GeometryArithmetic7045_73
theorem w22_7045_stage20 : skewCheck 3281 3349 25000 10 ⟨61,83,24,24,10,5,131⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage20 rank_w22_7045_stage20 other_w22_7045_stage20 ug_w22_7045_stage20 (by decide +kernel)

private theorem stats_w22_7045_stage21 : triStatsFast 94 28 28 13 = (18144, 975576, 326697) := by decide +kernel
private theorem rank_w22_7045_stage21 : triRankFastB 69 94 28 28 13 = 370051 := w22GeometryArithmetic7045_74
private theorem ug_w22_7045_stage21 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := w22GeometryArithmetic7045_75
private theorem other_w22_7045_stage21 : pluckerUGFast 94 28 28 13 122 15 = (582591, 20081562) := w22GeometryArithmetic7045_76
theorem w22_7045_stage21 : skewCheck 3281 3349 25000 15 ⟨69,94,28,28,13,5,136⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage21 rank_w22_7045_stage21 other_w22_7045_stage21 ug_w22_7045_stage21 (by decide +kernel)

private theorem stats_w22_7045_stage22 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w22_7045_stage22 : triRankFastB 65 89 26 26 11 = 283355 := w22GeometryArithmetic7045_64
private theorem ug_w22_7045_stage22 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w22GeometryArithmetic7045_65
private theorem other_w22_7045_stage22 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := w22GeometryArithmetic7045_77
theorem w22_7045_stage22 : skewCheck 3281 3349 25000 13 ⟨65,89,26,26,11,5,141⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage22 rank_w22_7045_stage22 other_w22_7045_stage22 ug_w22_7045_stage22 (by decide +kernel)

private theorem stats_w22_7045_stage23 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w22_7045_stage23 : triRankFastB 61 84 24 24 10 = 216040 := w22GeometryArithmetic7045_78
private theorem ug_w22_7045_stage23 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := w22GeometryArithmetic7045_79
private theorem other_w22_7045_stage23 : pluckerUGFast 84 24 24 10 108 11 = (373684, 10989375) := w22GeometryArithmetic7045_80
theorem w22_7045_stage23 : skewCheck 3281 3349 25000 11 ⟨61,84,24,24,10,5,149⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage23 rank_w22_7045_stage23 other_w22_7045_stage23 ug_w22_7045_stage23 (by decide +kernel)

private theorem stats_w22_7045_stage24 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w22_7045_stage24 : triRankFastB 61 83 24 24 10 = 216039 := w22GeometryArithmetic7045_71
private theorem ug_w22_7045_stage24 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := w22GeometryArithmetic7045_81
private theorem other_w22_7045_stage24 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := w22GeometryArithmetic7045_82
theorem w22_7045_stage24 : skewCheck 3281 3349 25000 11 ⟨61,83,24,24,10,4,123⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage24 rank_w22_7045_stage24 other_w22_7045_stage24 ug_w22_7045_stage24 (by decide +kernel)

private theorem stats_w22_7045_stage25 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w22_7045_stage25 : triRankFastB 65 89 26 26 11 = 283355 := w22GeometryArithmetic7045_64
private theorem ug_w22_7045_stage25 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w22GeometryArithmetic7045_65
private theorem other_w22_7045_stage25 : pluckerUGFast 89 26 26 11 115 14 = (453200, 14786657) := w22GeometryArithmetic7045_83
theorem w22_7045_stage25 : skewCheck 3281 3349 25000 14 ⟨65,89,26,26,11,5,161⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage25 rank_w22_7045_stage25 other_w22_7045_stage25 ug_w22_7045_stage25 (by decide +kernel)

private theorem stats_w22_7045_stage26 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w22_7045_stage26 : triRankFastB 63 86 25 25 11 = 250403 := w22GeometryArithmetic7045_84
private theorem ug_w22_7045_stage26 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w22GeometryArithmetic7045_85
private theorem other_w22_7045_stage26 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := w22GeometryArithmetic7045_86
theorem w22_7045_stage26 : skewCheck 3281 3349 25000 13 ⟨63,86,25,25,11,4,132⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage26 rank_w22_7045_stage26 other_w22_7045_stage26 ug_w22_7045_stage26 (by decide +kernel)

private theorem stats_w22_7045_stage27 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w22_7045_stage27 : triRankFastB 61 84 24 24 10 = 216040 := w22GeometryArithmetic7045_78
private theorem ug_w22_7045_stage27 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := w22GeometryArithmetic7045_87
private theorem other_w22_7045_stage27 : pluckerUGFast 84 24 24 10 108 12 = (362366, 10908618) := w22GeometryArithmetic7045_88
theorem w22_7045_stage27 : skewCheck 3281 3349 25000 12 ⟨61,84,24,24,10,4,137⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage27 rank_w22_7045_stage27 other_w22_7045_stage27 ug_w22_7045_stage27 (by decide +kernel)

private theorem stats_w22_7045_stage28 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w22_7045_stage28 : triRankFastB 61 83 24 24 10 = 216039 := w22GeometryArithmetic7045_71
private theorem ug_w22_7045_stage28 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := w22GeometryArithmetic7045_81
private theorem other_w22_7045_stage28 : pluckerUGFast 83 24 24 10 107 12 = (351523, 10471347) := w22GeometryArithmetic7045_89
theorem w22_7045_stage28 : skewCheck 3281 3349 25000 12 ⟨61,83,24,24,10,4,140⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage28 rank_w22_7045_stage28 other_w22_7045_stage28 ug_w22_7045_stage28 (by decide +kernel)

private theorem stats_w22_7045_stage29 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w22_7045_stage29 : triRankFastB 65 89 26 26 11 = 283355 := w22GeometryArithmetic7045_64
private theorem ug_w22_7045_stage29 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := w22GeometryArithmetic7045_90
private theorem other_w22_7045_stage29 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := w22GeometryArithmetic7045_91
theorem w22_7045_stage29 : skewCheck 3281 3349 25000 15 ⟨65,89,26,26,11,4,146⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage29 rank_w22_7045_stage29 other_w22_7045_stage29 ug_w22_7045_stage29 (by decide +kernel)

private theorem stats_w22_7045_stage30 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w22_7045_stage30 : triRankFastB 63 86 25 25 11 = 250403 := w22GeometryArithmetic7045_84
private theorem ug_w22_7045_stage30 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w22GeometryArithmetic7045_85
private theorem other_w22_7045_stage30 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := w22GeometryArithmetic7045_92
theorem w22_7045_stage30 : skewCheck 3281 3349 25000 14 ⟨63,86,25,25,11,4,150⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage30 rank_w22_7045_stage30 other_w22_7045_stage30 ug_w22_7045_stage30 (by decide +kernel)

private theorem stats_w22_7045_stage31 : triStatsFast 82 24 24 11 = (11928, 558250, 183702) := by decide +kernel
private theorem rank_w22_7045_stage31 : triRankFastB 60 82 24 24 11 = 211685 := w22GeometryArithmetic7045_93
private theorem ug_w22_7045_stage31 : pluckerUGFast 82 24 24 11 106 4 = (457668, 10729764) := w22GeometryArithmetic7045_94
private theorem other_w22_7045_stage31 : pluckerUGFast 82 24 24 11 106 13 = (335779, 10131440) := w22GeometryArithmetic7045_95
theorem w22_7045_stage31 : skewCheck 3281 3349 25000 13 ⟨60,82,24,24,11,4,162⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage31 rank_w22_7045_stage31 other_w22_7045_stage31 ug_w22_7045_stage31 (by decide +kernel)

private theorem stats_w22_7045_stage32 : triStatsFast 88 25 25 11 = (13770, 689190, 220476) := by decide +kernel
private theorem rank_w22_7045_stage32 : triRankFastB 64 88 25 25 11 = 259674 := w22GeometryArithmetic7045_96
private theorem ug_w22_7045_stage32 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := w22GeometryArithmetic7045_97
private theorem other_w22_7045_stage32 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := w22GeometryArithmetic7045_98
theorem w22_7045_stage32 : skewCheck 3281 3349 25000 15 ⟨64,88,25,25,11,4,165⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage32 rank_w22_7045_stage32 other_w22_7045_stage32 ug_w22_7045_stage32 (by decide +kernel)

private theorem stats_w22_7045_stage33 : triStatsFast 86 24 24 11 = (12600, 615034, 194318) := by decide +kernel
private theorem rank_w22_7045_stage33 : triRankFastB 63 86 24 24 11 = 236886 := w22GeometryArithmetic7045_99
private theorem ug_w22_7045_stage33 : pluckerUGFast 86 24 24 11 110 4 = (508736, 12562848) := w22GeometryArithmetic7045_100
private theorem other_w22_7045_stage33 : pluckerUGFast 86 24 24 11 110 14 = (368365, 11831466) := w22GeometryArithmetic7045_101
theorem w22_7045_stage33 : skewCheck 3281 3349 25000 14 ⟨63,86,24,24,11,4,172⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage33 rank_w22_7045_stage33 other_w22_7045_stage33 ug_w22_7045_stage33 (by decide +kernel)

private theorem stats_w22_7045_stage34 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w22_7045_stage34 : triRankFastB 63 86 25 25 11 = 250403 := w22GeometryArithmetic7045_84
private theorem ug_w22_7045_stage34 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w22GeometryArithmetic7045_85
private theorem other_w22_7045_stage34 : pluckerUGFast 86 25 25 11 111 15 = (379975, 12380608) := w22GeometryArithmetic7045_102
theorem w22_7045_stage34 : skewCheck 3281 3349 25000 15 ⟨63,86,25,25,11,4,173⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage34 rank_w22_7045_stage34 other_w22_7045_stage34 ug_w22_7045_stage34 (by decide +kernel)

private theorem stats_w22_7045_stage35 : triStatsFast 78 23 23 10 = (10395, 463155, 152625) := by decide +kernel
private theorem rank_w22_7045_stage35 : triRankFastB 57 78 23 23 10 = 174888 := w22GeometryArithmetic7045_103
private theorem ug_w22_7045_stage35 : pluckerUGFast 78 23 23 10 101 3 = (393967, 8500426) := w22GeometryArithmetic7045_104
private theorem other_w22_7045_stage35 : pluckerUGFast 78 23 23 10 101 12 = (282213, 8023450) := w22GeometryArithmetic7045_105
theorem w22_7045_stage35 : skewCheck 3281 3349 25000 12 ⟨57,78,23,23,10,3,134⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage35 rank_w22_7045_stage35 other_w22_7045_stage35 ug_w22_7045_stage35 (by decide +kernel)

private theorem stats_w22_7045_stage36 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w22_7045_stage36 : triRankFastB 61 84 24 24 10 = 216040 := w22GeometryArithmetic7045_78
private theorem ug_w22_7045_stage36 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := w22GeometryArithmetic7045_87
private theorem other_w22_7045_stage36 : pluckerUGFast 84 24 24 10 108 14 = (340782, 10726725) := w22GeometryArithmetic7045_106
theorem w22_7045_stage36 : skewCheck 3281 3349 25000 14 ⟨61,84,24,24,10,4,186⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage36 rank_w22_7045_stage36 other_w22_7045_stage36 ug_w22_7045_stage36 (by decide +kernel)

private theorem stats_w22_7045_stage37 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w22_7045_stage37 : triRankFastB 61 83 24 24 10 = 216039 := w22GeometryArithmetic7045_71
private theorem ug_w22_7045_stage37 : pluckerUGFast 83 24 24 10 107 3 = (481904, 11023584) := w22GeometryArithmetic7045_107
private theorem other_w22_7045_stage37 : pluckerUGFast 83 24 24 10 107 14 = (330270, 10292037) := w22GeometryArithmetic7045_108
theorem w22_7045_stage37 : skewCheck 3281 3349 25000 14 ⟨61,83,24,24,10,3,143⟩ = true :=
  skewCheck_of_vals stats_w22_7045_stage37 rank_w22_7045_stage37 other_w22_7045_stage37 ug_w22_7045_stage37 (by decide +kernel)

theorem w22_7045_window_dimensions : windowCheck win704522 = true :=
  windowCheck_of_rows (W := win704522) (by decide) (by decide) (by decide) w22_7045_row0 w22_7045_row0 w22_7045_row0 w22_7045_row0 w22_7045_row4 w22_7045_row4 w22_7045_row6 w22_7045_row7 w22_7045_row8 w22_7045_row9 w22_7045_row10 w22_7045_row10

#print axioms w22_7045_window_dimensions

end Koala7000.MiddleBanks
