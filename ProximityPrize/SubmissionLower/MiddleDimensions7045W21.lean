import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W21PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704521 : WindowCert :=
  { lo := 3201, hi := 3280
    ones := ![
    ⟨195,265,87,87,42,1,70923⟩,
    ⟨195,265,87,87,42,1,70923⟩,
    ⟨195,265,87,87,42,1,70923⟩,
    ⟨195,265,87,87,42,1,70923⟩,
    ⟨195,265,86,86,41,1,103692⟩,
    ⟨195,265,86,86,41,1,103692⟩,
    ⟨323,439,143,143,68,5,4885⟩,
    ⟨368,500,163,163,78,9,61483⟩,
    ⟨372,506,165,165,78,9,31538⟩,
    ⟨375,510,167,167,79,4,2359⟩]
    h0 := ⟨44,60,18,18,8,2,102⟩
    h1 := ⟨44,60,18,18,8,2,102⟩
    mI := 0
    skI := ⟨44,218,69,69,33,5,1⟩
    mT := 0
    skT := ⟨44,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨44,229,73,73,35,6,1⟩
  }

private theorem stats_w21_7045_row0 : triStatsFast 265 87 87 42 = (440105, 67559579, 24786748) := by decide +kernel
private theorem rank_w21_7045_row0 : triRankFastB 195 265 87 87 42 = 24805577 := w21GeometryArithmetic7045_0
private theorem ug_w21_7045_row0 : pluckerUGFast 265 87 87 42 352 1 = (66296884, 4001463623) := w21GeometryArithmetic7045_1
private theorem w21_7045_row0 : rowCheck 3201 3280 1 ⟨195,265,87,87,42,1,70923⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row0 rank_w21_7045_row0 ug_w21_7045_row0 (by decide +kernel)

private theorem stats_w21_7045_row4 : triStatsFast 265 86 86 41 = (430836, 66036565, 23981685) := by decide +kernel
private theorem rank_w21_7045_row4 : triRankFastB 195 265 86 86 41 = 24333441 := w21GeometryArithmetic7045_2
private theorem ug_w21_7045_row4 : pluckerUGFast 265 86 86 41 351 1 = (64800513, 3925419157) := w21GeometryArithmetic7045_3
private theorem w21_7045_row4 : rowCheck 3201 3280 1 ⟨195,265,86,86,41,1,103692⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row4 rank_w21_7045_row4 ug_w21_7045_row4 (by decide +kernel)

private theorem stats_w21_7045_row6 : triStatsFast 439 143 143 68 = (1932414, 490946776, 179094192) := by decide +kernel
private theorem rank_w21_7045_row6 : triRankFastB 323 439 143 143 68 = 180278940 := w21GeometryArithmetic7045_4
private theorem ug_w21_7045_row6 : pluckerUGFast 439 143 143 68 582 5 = (464224728, 48011658419) := w21GeometryArithmetic7045_5
private theorem w21_7045_row6 : rowCheck 3201 3280 1 ⟨323,439,143,143,68,5,4885⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row6 rank_w21_7045_row6 ug_w21_7045_row6 (by decide +kernel)

private theorem stats_w21_7045_row7 : triStatsFast 500 163 163 78 = (2850083, 824801791, 301249199) := by decide +kernel
private theorem rank_w21_7045_row7 : triRankFastB 368 500 163 163 78 = 302910890 := w21GeometryArithmetic7045_6
private theorem ug_w21_7045_row7 : pluckerUGFast 500 163 163 78 663 9 = (756414709, 91639951435) := w21GeometryArithmetic7045_7
private theorem w21_7045_row7 : rowCheck 3201 3280 1 ⟨368,500,163,163,78,9,61483⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row7 rank_w21_7045_row7 ug_w21_7045_row7 (by decide +kernel)

private theorem stats_w21_7045_row8 : triStatsFast 506 165 165 78 = (2951124, 864317828, 315583828) := by decide +kernel
private theorem rank_w21_7045_row8 : triRankFastB 372 506 165 165 78 = 316552136 := w21GeometryArithmetic7045_8
private theorem ug_w21_7045_row8 : pluckerUGFast 506 165 165 78 671 9 = (793401801, 97176648624) := w21GeometryArithmetic7045_9
private theorem w21_7045_row8 : rowCheck 3201 3280 1 ⟨372,506,165,165,78,9,31538⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row8 rank_w21_7045_row8 ug_w21_7045_row8 (by decide +kernel)

private theorem stats_w21_7045_row9 : triStatsFast 510 167 167 79 = (3043800, 898999680, 329417160) := by decide +kernel
private theorem rank_w21_7045_row9 : triRankFastB 375 510 167 167 79 = 328942089 := w21GeometryArithmetic7045_10
private theorem ug_w21_7045_row9 : pluckerUGFast 510 167 167 79 677 4 = (864533296, 101921838630) := w21GeometryArithmetic7045_11
private theorem w21_7045_row9 : rowCheck 3201 3280 1 ⟨375,510,167,167,79,4,2359⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row9 rank_w21_7045_row9 ug_w21_7045_row9 (by decide +kernel)

private theorem stats_w21_7045_row10 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem rank_w21_7045_row10 : triRankFastB 44 60 18 18 8 = 67274 := w21GeometryArithmetic7045_12
private theorem ug_w21_7045_row10 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := w21GeometryArithmetic7045_13
private theorem w21_7045_row10 : rowCheck 3201 3280 2 ⟨44,60,18,18,8,2,102⟩ = true :=
  rowCheck_of_vals stats_w21_7045_row10 rank_w21_7045_row10 ug_w21_7045_row10 (by decide +kernel)

private theorem stats_w21_7045_stage0 : triStatsFast 214 69 69 33 = (227069, 28081076, 10134652) := by decide +kernel
private theorem rank_w21_7045_stage0 : triRankFastB 157 214 69 69 33 = 10307675 := w21GeometryArithmetic7045_14
private theorem ug_w21_7045_stage0 : pluckerUGFast 214 69 69 33 283 72 = (9631961, 991660405) := w21GeometryArithmetic7045_15
private theorem other_w21_7045_stage0 : pluckerUGFast 214 69 69 33 283 4 = (25706056, 1351008512) := w21GeometryArithmetic7045_16
theorem w21_7045_stage0 : skewCheck 3201 3280 25000 4 ⟨157,214,69,69,33,72,145⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage0 rank_w21_7045_stage0 other_w21_7045_stage0 ug_w21_7045_stage0 (by decide +kernel)

private theorem stats_w21_7045_stage1 : triStatsFast 203 64 64 29 = (185760, 21728070, 7667240) := by decide +kernel
private theorem rank_w21_7045_stage1 : triRankFastB 149 203 64 64 29 = 8043054 := w21GeometryArithmetic7045_17
private theorem ug_w21_7045_stage1 : pluckerUGFast 203 64 64 29 267 47 = (10454615, 868975021) := w21GeometryArithmetic7045_18
private theorem other_w21_7045_stage1 : pluckerUGFast 203 64 64 29 267 9 = (17940209, 991112643) := w21GeometryArithmetic7045_19
theorem w21_7045_stage1 : skewCheck 3201 3280 25000 9 ⟨149,203,64,64,29,47,143⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage1 rank_w21_7045_stage1 other_w21_7045_stage1 ug_w21_7045_stage1 (by decide +kernel)

private theorem stats_w21_7045_stage2 : triStatsFast 185 58 58 27 = (140672, 14984480, 5270034) := by decide +kernel
private theorem rank_w21_7045_stage2 : triRankFastB 136 185 58 58 27 = 5579821 := w21GeometryArithmetic7045_20
private theorem ug_w21_7045_stage2 : pluckerUGFast 185 58 58 27 243 36 = (8017931, 570482853) := w21GeometryArithmetic7045_21
private theorem other_w21_7045_stage2 : pluckerUGFast 185 58 58 27 243 12 = (11529019, 619535533) := w21GeometryArithmetic7045_22
theorem w21_7045_stage2 : skewCheck 3201 3280 25000 12 ⟨136,185,58,58,27,36,147⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage2 rank_w21_7045_stage2 other_w21_7045_stage2 ug_w21_7045_stage2 (by decide +kernel)

private theorem stats_w21_7045_stage3 : triStatsFast 191 59 59 27 = (150150, 16482004, 5718608) := by decide +kernel
private theorem rank_w21_7045_stage3 : triRankFastB 140 191 59 59 27 = 6121675 := w21GeometryArithmetic7045_23
private theorem ug_w21_7045_stage3 : pluckerUGFast 191 59 59 27 250 30 = (9783606, 671935863) := w21GeometryArithmetic7045_24
private theorem other_w21_7045_stage3 : pluckerUGFast 191 59 59 27 250 17 = (11780796, 699005777) := w21GeometryArithmetic7045_25
theorem w21_7045_stage3 : skewCheck 3201 3280 25000 17 ⟨140,191,59,59,27,30,154⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage3 rank_w21_7045_stage3 other_w21_7045_stage3 ug_w21_7045_stage3 (by decide +kernel)

private theorem stats_w21_7045_stage4 : triStatsFast 175 54 54 25 = (116220, 11687065, 4052555) := by decide +kernel
private theorem rank_w21_7045_stage4 : triRankFastB 128 175 54 54 25 = 4323214 := w21GeometryArithmetic7045_26
private theorem ug_w21_7045_stage4 : pluckerUGFast 175 54 54 25 229 26 = (7100020, 439903041) := w21GeometryArithmetic7045_27
private theorem other_w21_7045_stage4 : pluckerUGFast 175 54 54 25 229 18 = (8032852, 451828961) := w21GeometryArithmetic7045_28
theorem w21_7045_stage4 : skewCheck 3201 3280 25000 18 ⟨128,175,54,54,25,26,161⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage4 rank_w21_7045_stage4 other_w21_7045_stage4 ug_w21_7045_stage4 (by decide +kernel)

private theorem stats_w21_7045_stage5 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem rank_w21_7045_stage5 : triRankFastB 138 188 58 58 23 = 5571375 := w21GeometryArithmetic7045_29
private theorem ug_w21_7045_stage5 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := w21GeometryArithmetic7045_30
private theorem other_w21_7045_stage5 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := w21GeometryArithmetic7045_30
theorem w21_7045_stage5 : skewCheck 3201 3280 25000 23 ⟨138,188,58,58,23,23,167⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage5 rank_w21_7045_stage5 other_w21_7045_stage5 ug_w21_7045_stage5 (by decide +kernel)

private theorem stats_w21_7045_stage6 : triStatsFast 160 48 48 19 = (82200, 7529950, 2506590) := by decide +kernel
private theorem rank_w21_7045_stage6 : triRankFastB 117 160 48 48 19 = 2811429 := w21GeometryArithmetic7045_31
private theorem ug_w21_7045_stage6 : pluckerUGFast 160 48 48 19 208 20 = (4901386, 266323169) := w21GeometryArithmetic7045_32
private theorem other_w21_7045_stage6 : pluckerUGFast 160 48 48 19 208 19 = (4983521, 267245996) := w21GeometryArithmetic7045_33
theorem w21_7045_stage6 : skewCheck 3201 3280 25000 19 ⟨117,160,48,48,19,20,167⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage6 rank_w21_7045_stage6 other_w21_7045_stage6 ug_w21_7045_stage6 (by decide +kernel)

private theorem stats_w21_7045_stage7 : triStatsFast 146 44 44 18 = (64125, 5363244, 1798863) := by decide +kernel
private theorem rank_w21_7045_stage7 : triRankFastB 107 146 44 44 18 = 2011224 := w21GeometryArithmetic7045_34
private theorem ug_w21_7045_stage7 : pluckerUGFast 146 44 44 18 190 15 = (3706016, 175088513) := w21GeometryArithmetic7045_35
private theorem other_w21_7045_stage7 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := w21GeometryArithmetic7045_36
theorem w21_7045_stage7 : skewCheck 3201 3280 25000 18 ⟨107,146,44,44,18,15,143⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage7 rank_w21_7045_stage7 other_w21_7045_stage7 ug_w21_7045_stage7 (by decide +kernel)

private theorem stats_w21_7045_stage8 : triStatsFast 131 39 39 15 = (45000, 3371600, 1109200) := by decide +kernel
private theorem rank_w21_7045_stage8 : triRankFastB 96 131 39 39 15 = 1270550 := w21GeometryArithmetic7045_37
private theorem ug_w21_7045_stage8 : pluckerUGFast 131 39 39 15 170 13 = (2358737, 99604007) := w21GeometryArithmetic7045_38
private theorem other_w21_7045_stage8 : pluckerUGFast 131 39 39 15 170 15 = (2263263, 98856883) := w21GeometryArithmetic7045_39
theorem w21_7045_stage8 : skewCheck 3201 3280 25000 15 ⟨96,131,39,39,15,13,139⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage8 rank_w21_7045_stage8 other_w21_7045_stage8 ug_w21_7045_stage8 (by decide +kernel)

private theorem stats_w21_7045_stage9 : triStatsFast 122 36 36 13 = (35280, 2458820, 795025) := by decide +kernel
private theorem rank_w21_7045_stage9 : triRankFastB 89 122 36 36 13 = 920447 := w21GeometryArithmetic7045_40
private theorem ug_w21_7045_stage9 : pluckerUGFast 122 36 36 13 158 11 = (1767265, 68274090) := w21GeometryArithmetic7045_41
private theorem other_w21_7045_stage9 : pluckerUGFast 122 36 36 13 158 13 = (1689766, 67763709) := w21GeometryArithmetic7045_42
theorem w21_7045_stage9 : skewCheck 3201 3280 25000 13 ⟨89,122,36,36,13,11,130⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage9 rank_w21_7045_stage9 other_w21_7045_stage9 ug_w21_7045_stage9 (by decide +kernel)

private theorem stats_w21_7045_stage10 : triStatsFast 115 34 34 13 = (30492, 2003771, 654115) := by decide +kernel
private theorem rank_w21_7045_stage10 : triRankFastB 84 115 34 34 13 = 751950 := w21GeometryArithmetic7045_43
private theorem ug_w21_7045_stage10 : pluckerUGFast 115 34 34 13 149 9 = (1490684, 52730551) := w21GeometryArithmetic7045_44
private theorem other_w21_7045_stage10 : pluckerUGFast 115 34 34 13 149 13 = (1353263, 51890721) := w21GeometryArithmetic7045_45
theorem w21_7045_stage10 : skewCheck 3201 3280 25000 13 ⟨84,115,34,34,13,9,119⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage10 rank_w21_7045_stage10 other_w21_7045_stage10 ug_w21_7045_stage10 (by decide +kernel)

private theorem stats_w21_7045_stage11 : triStatsFast 108 32 32 12 = (25389, 1567202, 510874) := by decide +kernel
private theorem rank_w21_7045_stage11 : triRankFastB 79 108 32 32 12 = 590222 := w21GeometryArithmetic7045_46
private theorem ug_w21_7045_stage11 : pluckerUGFast 108 32 32 12 140 9 = (1149471, 38693145) := w21GeometryArithmetic7045_47
private theorem other_w21_7045_stage11 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := w21GeometryArithmetic7045_48
theorem w21_7045_stage11 : skewCheck 3201 3280 25000 12 ⟨79,108,32,32,12,9,129⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage11 rank_w21_7045_stage11 other_w21_7045_stage11 ug_w21_7045_stage11 (by decide +kernel)

private theorem stats_w21_7045_stage12 : triStatsFast 108 33 33 14 = (27750, 1719650, 584750) := by decide +kernel
private theorem rank_w21_7045_stage12 : triRankFastB 79 108 33 33 14 = 641240 := w21GeometryArithmetic7045_49
private theorem ug_w21_7045_stage12 : pluckerUGFast 108 33 33 14 141 7 = (1330961, 42344414) := w21GeometryArithmetic7045_50
private theorem other_w21_7045_stage12 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := w21GeometryArithmetic7045_51
theorem w21_7045_stage12 : skewCheck 3201 3280 25000 14 ⟨79,108,33,33,14,7,111⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage12 rank_w21_7045_stage12 other_w21_7045_stage12 ug_w21_7045_stage12 (by decide +kernel)

private theorem stats_w21_7045_stage13 : triStatsFast 100 30 30 12 = (21242, 1215981, 403910) := by decide +kernel
private theorem rank_w21_7045_stage13 : triRankFastB 73 100 30 30 12 = 454333 := w21GeometryArithmetic7045_52
private theorem ug_w21_7045_stage13 : pluckerUGFast 100 30 30 12 130 7 = (927813, 27892509) := w21GeometryArithmetic7045_53
private theorem other_w21_7045_stage13 : pluckerUGFast 100 30 30 12 130 12 = (805569, 27236959) := w21GeometryArithmetic7045_54
theorem w21_7045_stage13 : skewCheck 3201 3280 25000 12 ⟨73,100,30,30,12,7,119⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage13 rank_w21_7045_stage13 other_w21_7045_stage13 ug_w21_7045_stage13 (by decide +kernel)

private theorem stats_w21_7045_stage14 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w21_7045_stage14 : triRankFastB 72 99 29 29 12 = 421680 := w21GeometryArithmetic7045_55
private theorem ug_w21_7045_stage14 : pluckerUGFast 99 29 29 12 128 6 = (889758, 25964660) := w21GeometryArithmetic7045_56
private theorem other_w21_7045_stage14 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := w21GeometryArithmetic7045_57
theorem w21_7045_stage14 : skewCheck 3201 3280 25000 12 ⟨72,99,29,29,12,6,111⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage14 rank_w21_7045_stage14 other_w21_7045_stage14 ug_w21_7045_stage14 (by decide +kernel)

private theorem stats_w21_7045_stage15 : triStatsFast 105 31 31 13 = (24073, 1444247, 476126) := by decide +kernel
private theorem rank_w21_7045_stage15 : triRankFastB 77 105 31 31 13 = 547431 := w21GeometryArithmetic7045_58
private theorem ug_w21_7045_stage15 : pluckerUGFast 105 31 31 13 136 7 = (1113850, 34946685) := w21GeometryArithmetic7045_59
private theorem other_w21_7045_stage15 : pluckerUGFast 105 31 31 13 136 15 = (901976, 33618543) := w21GeometryArithmetic7045_60
theorem w21_7045_stage15 : skewCheck 3201 3280 25000 15 ⟨77,105,31,31,13,7,135⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage15 rank_w21_7045_stage15 other_w21_7045_stage15 ug_w21_7045_stage15 (by decide +kernel)

private theorem stats_w21_7045_stage16 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w21_7045_stage16 : triRankFastB 68 93 28 28 12 = 352998 := w21GeometryArithmetic7045_61
private theorem ug_w21_7045_stage16 : pluckerUGFast 93 28 28 12 121 6 = (731251, 20146951) := w21GeometryArithmetic7045_62
private theorem other_w21_7045_stage16 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := w21GeometryArithmetic7045_63
theorem w21_7045_stage16 : skewCheck 3201 3280 25000 12 ⟨68,93,28,28,12,6,125⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage16 rank_w21_7045_stage16 other_w21_7045_stage16 ug_w21_7045_stage16 (by decide +kernel)

private theorem stats_w21_7045_stage17 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w21_7045_stage17 : triRankFastB 72 98 29 29 13 = 428781 := w21GeometryArithmetic7045_64
private theorem ug_w21_7045_stage17 : pluckerUGFast 98 29 29 13 127 6 = (884161, 25518213) := w21GeometryArithmetic7045_65
private theorem other_w21_7045_stage17 : pluckerUGFast 98 29 29 13 127 14 = (703195, 24483808) := w21GeometryArithmetic7045_66
theorem w21_7045_stage17 : skewCheck 3201 3280 25000 14 ⟨72,98,29,29,13,6,132⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage17 rank_w21_7045_stage17 other_w21_7045_stage17 ug_w21_7045_stage17 (by decide +kernel)

private theorem stats_w21_7045_stage18 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w21_7045_stage18 : triRankFastB 66 90 27 27 12 = 313894 := w21GeometryArithmetic7045_67
private theorem ug_w21_7045_stage18 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := w21GeometryArithmetic7045_68
private theorem other_w21_7045_stage18 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := w21GeometryArithmetic7045_69
theorem w21_7045_stage18 : skewCheck 3201 3280 25000 12 ⟨66,90,27,27,12,5,119⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage18 rank_w21_7045_stage18 other_w21_7045_stage18 ug_w21_7045_stage18 (by decide +kernel)

private theorem stats_w21_7045_stage19 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w21_7045_stage19 : triRankFastB 72 98 29 29 13 = 428781 := w21GeometryArithmetic7045_64
private theorem ug_w21_7045_stage19 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := w21GeometryArithmetic7045_70
private theorem other_w21_7045_stage19 : pluckerUGFast 98 29 29 13 127 15 = (684753, 24315561) := w21GeometryArithmetic7045_71
theorem w21_7045_stage19 : skewCheck 3201 3280 25000 15 ⟨72,98,29,29,13,5,124⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage19 rank_w21_7045_stage19 other_w21_7045_stage19 ug_w21_7045_stage19 (by decide +kernel)

private theorem stats_w21_7045_stage20 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w21_7045_stage20 : triRankFastB 65 89 26 26 11 = 283355 := w21GeometryArithmetic7045_72
private theorem ug_w21_7045_stage20 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w21GeometryArithmetic7045_73
private theorem other_w21_7045_stage20 : pluckerUGFast 89 26 26 11 115 12 = (480526, 15011439) := w21GeometryArithmetic7045_74
theorem w21_7045_stage20 : skewCheck 3201 3280 25000 12 ⟨65,89,26,26,11,5,131⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage20 rank_w21_7045_stage20 other_w21_7045_stage20 ug_w21_7045_stage20 (by decide +kernel)

private theorem stats_w21_7045_stage21 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w21_7045_stage21 : triRankFastB 61 84 24 24 10 = 216040 := w21GeometryArithmetic7045_75
private theorem ug_w21_7045_stage21 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := w21GeometryArithmetic7045_76
private theorem other_w21_7045_stage21 : pluckerUGFast 84 24 24 10 108 10 = (385482, 11064408) := w21GeometryArithmetic7045_77
theorem w21_7045_stage21 : skewCheck 3201 3280 25000 10 ⟨61,84,24,24,10,5,136⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage21 rank_w21_7045_stage21 other_w21_7045_stage21 ug_w21_7045_stage21 (by decide +kernel)

private theorem stats_w21_7045_stage22 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w21_7045_stage22 : triRankFastB 69 94 28 28 12 = 365153 := w21GeometryArithmetic7045_78
private theorem ug_w21_7045_stage22 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := w21GeometryArithmetic7045_79
private theorem other_w21_7045_stage22 : pluckerUGFast 94 28 28 12 122 15 = (575336, 19826508) := w21GeometryArithmetic7045_80
theorem w21_7045_stage22 : skewCheck 3201 3280 25000 15 ⟨69,94,28,28,12,5,143⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage22 rank_w21_7045_stage22 other_w21_7045_stage22 ug_w21_7045_stage22 (by decide +kernel)

private theorem stats_w21_7045_stage23 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w21_7045_stage23 : triRankFastB 65 89 26 26 11 = 283355 := w21GeometryArithmetic7045_72
private theorem ug_w21_7045_stage23 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w21GeometryArithmetic7045_73
private theorem other_w21_7045_stage23 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := w21GeometryArithmetic7045_81
theorem w21_7045_stage23 : skewCheck 3201 3280 25000 13 ⟨65,89,26,26,11,5,148⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage23 rank_w21_7045_stage23 other_w21_7045_stage23 ug_w21_7045_stage23 (by decide +kernel)

private theorem stats_w21_7045_stage24 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w21_7045_stage24 : triRankFastB 63 86 25 25 11 = 250403 := w21GeometryArithmetic7045_82
private theorem ug_w21_7045_stage24 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w21GeometryArithmetic7045_83
private theorem other_w21_7045_stage24 : pluckerUGFast 86 25 25 11 111 12 = (416090, 12697980) := w21GeometryArithmetic7045_84
theorem w21_7045_stage24 : skewCheck 3201 3280 25000 12 ⟨63,86,25,25,11,4,123⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage24 rank_w21_7045_stage24 other_w21_7045_stage24 ug_w21_7045_stage24 (by decide +kernel)

private theorem stats_w21_7045_stage25 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w21_7045_stage25 : triRankFastB 69 94 28 28 12 = 365153 := w21GeometryArithmetic7045_78
private theorem ug_w21_7045_stage25 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := w21GeometryArithmetic7045_79
private theorem other_w21_7045_stage25 : pluckerUGFast 94 28 28 12 122 16 = (559450, 19664113) := w21GeometryArithmetic7045_85
theorem w21_7045_stage25 : skewCheck 3201 3280 25000 16 ⟨69,94,28,28,12,5,161⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage25 rank_w21_7045_stage25 other_w21_7045_stage25 ug_w21_7045_stage25 (by decide +kernel)

private theorem stats_w21_7045_stage26 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w21_7045_stage26 : triRankFastB 66 90 26 26 11 = 293531 := w21GeometryArithmetic7045_86
private theorem ug_w21_7045_stage26 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := w21GeometryArithmetic7045_87
private theorem other_w21_7045_stage26 : pluckerUGFast 90 26 26 11 116 14 = (466475, 15366545) := w21GeometryArithmetic7045_88
theorem w21_7045_stage26 : skewCheck 3201 3280 25000 14 ⟨66,90,26,26,11,5,166⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage26 rank_w21_7045_stage26 other_w21_7045_stage26 ug_w21_7045_stage26 (by decide +kernel)

private theorem stats_w21_7045_stage27 : triStatsFast 86 25 25 12 = (13559, 665028, 218218) := by decide +kernel
private theorem rank_w21_7045_stage27 : triRankFastB 63 86 25 25 12 = 253161 := w21GeometryArithmetic7045_89
private theorem ug_w21_7045_stage27 : pluckerUGFast 86 25 25 12 111 4 = (549288, 13420609) := w21GeometryArithmetic7045_90
private theorem other_w21_7045_stage27 : pluckerUGFast 86 25 25 12 111 13 = (407870, 12732834) := w21GeometryArithmetic7045_91
theorem w21_7045_stage27 : skewCheck 3201 3280 25000 13 ⟨63,86,25,25,12,4,138⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage27 rank_w21_7045_stage27 other_w21_7045_stage27 ug_w21_7045_stage27 (by decide +kernel)

private theorem stats_w21_7045_stage28 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w21_7045_stage28 : triRankFastB 63 86 25 25 11 = 250403 := w21GeometryArithmetic7045_82
private theorem ug_w21_7045_stage28 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w21GeometryArithmetic7045_83
private theorem other_w21_7045_stage28 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := w21GeometryArithmetic7045_92
theorem w21_7045_stage28 : skewCheck 3201 3280 25000 13 ⟨63,86,25,25,11,4,139⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage28 rank_w21_7045_stage28 other_w21_7045_stage28 ug_w21_7045_stage28 (by decide +kernel)

private theorem stats_w21_7045_stage29 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w21_7045_stage29 : triRankFastB 61 83 24 24 10 = 216039 := w21GeometryArithmetic7045_93
private theorem ug_w21_7045_stage29 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := w21GeometryArithmetic7045_94
private theorem other_w21_7045_stage29 : pluckerUGFast 83 24 24 10 107 12 = (351523, 10471347) := w21GeometryArithmetic7045_95
theorem w21_7045_stage29 : skewCheck 3201 3280 25000 12 ⟨61,83,24,24,10,4,148⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage29 rank_w21_7045_stage29 other_w21_7045_stage29 ug_w21_7045_stage29 (by decide +kernel)

private theorem stats_w21_7045_stage30 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w21_7045_stage30 : triRankFastB 66 90 26 26 11 = 293531 := w21GeometryArithmetic7045_86
private theorem ug_w21_7045_stage30 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := w21GeometryArithmetic7045_96
private theorem other_w21_7045_stage30 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := w21GeometryArithmetic7045_97
theorem w21_7045_stage30 : skewCheck 3201 3280 25000 15 ⟨66,90,26,26,11,4,151⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage30 rank_w21_7045_stage30 other_w21_7045_stage30 ug_w21_7045_stage30 (by decide +kernel)

private theorem stats_w21_7045_stage31 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w21_7045_stage31 : triRankFastB 65 89 26 26 11 = 283355 := w21GeometryArithmetic7045_72
private theorem ug_w21_7045_stage31 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := w21GeometryArithmetic7045_98
private theorem other_w21_7045_stage31 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := w21GeometryArithmetic7045_99
theorem w21_7045_stage31 : skewCheck 3201 3280 25000 15 ⟨65,89,26,26,11,4,154⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage31 rank_w21_7045_stage31 other_w21_7045_stage31 ug_w21_7045_stage31 (by decide +kernel)

private theorem stats_w21_7045_stage32 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w21_7045_stage32 : triRankFastB 63 86 25 25 11 = 250403 := w21GeometryArithmetic7045_82
private theorem ug_w21_7045_stage32 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w21GeometryArithmetic7045_83
private theorem other_w21_7045_stage32 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := w21GeometryArithmetic7045_100
theorem w21_7045_stage32 : skewCheck 3201 3280 25000 14 ⟨63,86,25,25,11,4,159⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage32 rank_w21_7045_stage32 other_w21_7045_stage32 ug_w21_7045_stage32 (by decide +kernel)

private theorem stats_w21_7045_stage33 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w21_7045_stage33 : triRankFastB 66 90 26 26 11 = 293531 := w21GeometryArithmetic7045_86
private theorem ug_w21_7045_stage33 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := w21GeometryArithmetic7045_96
private theorem other_w21_7045_stage33 : pluckerUGFast 90 26 26 11 116 16 = (440054, 15100493) := w21GeometryArithmetic7045_101
theorem w21_7045_stage33 : skewCheck 3201 3280 25000 16 ⟨66,90,26,26,11,4,172⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage33 rank_w21_7045_stage33 other_w21_7045_stage33 ug_w21_7045_stage33 (by decide +kernel)

private theorem stats_w21_7045_stage34 : triStatsFast 88 25 25 11 = (13770, 689190, 220476) := by decide +kernel
private theorem rank_w21_7045_stage34 : triRankFastB 64 88 25 25 11 = 259674 := w21GeometryArithmetic7045_102
private theorem ug_w21_7045_stage34 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := w21GeometryArithmetic7045_103
private theorem other_w21_7045_stage34 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := w21GeometryArithmetic7045_104
theorem w21_7045_stage34 : skewCheck 3201 3280 25000 15 ⟨64,88,25,25,11,4,175⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage34 rank_w21_7045_stage34 other_w21_7045_stage34 ug_w21_7045_stage34 (by decide +kernel)

private theorem stats_w21_7045_stage35 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w21_7045_stage35 : triRankFastB 63 86 25 25 11 = 250403 := w21GeometryArithmetic7045_82
private theorem ug_w21_7045_stage35 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w21GeometryArithmetic7045_83
private theorem other_w21_7045_stage35 : pluckerUGFast 86 25 25 11 111 15 = (379975, 12380608) := w21GeometryArithmetic7045_105
theorem w21_7045_stage35 : skewCheck 3201 3280 25000 15 ⟨63,86,25,25,11,4,185⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage35 rank_w21_7045_stage35 other_w21_7045_stage35 ug_w21_7045_stage35 (by decide +kernel)

private theorem stats_w21_7045_stage36 : triStatsFast 78 23 23 10 = (10395, 463155, 152625) := by decide +kernel
private theorem rank_w21_7045_stage36 : triRankFastB 57 78 23 23 10 = 174888 := w21GeometryArithmetic7045_106
private theorem ug_w21_7045_stage36 : pluckerUGFast 78 23 23 10 101 3 = (393967, 8500426) := w21GeometryArithmetic7045_107
private theorem other_w21_7045_stage36 : pluckerUGFast 78 23 23 10 101 12 = (282213, 8023450) := w21GeometryArithmetic7045_108
theorem w21_7045_stage36 : skewCheck 3201 3280 25000 12 ⟨57,78,23,23,10,3,142⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage36 rank_w21_7045_stage36 other_w21_7045_stage36 ug_w21_7045_stage36 (by decide +kernel)

private theorem stats_w21_7045_stage37 : triStatsFast 83 24 24 11 = (12096, 572194, 186356) := by decide +kernel
private theorem rank_w21_7045_stage37 : triRankFastB 61 83 24 24 11 = 219917 := w21GeometryArithmetic7045_109
private theorem ug_w21_7045_stage37 : pluckerUGFast 83 24 24 11 107 3 = (490812, 11221144) := w21GeometryArithmetic7045_110
private theorem other_w21_7045_stage37 : pluckerUGFast 83 24 24 11 107 14 = (335776, 10467333) := w21GeometryArithmetic7045_111
theorem w21_7045_stage37 : skewCheck 3201 3280 25000 14 ⟨61,83,24,24,11,3,147⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage37 rank_w21_7045_stage37 other_w21_7045_stage37 ug_w21_7045_stage37 (by decide +kernel)

private theorem stats_w21_7045_stage38 : triStatsFast 82 23 23 10 = (11011, 512743, 161909) := by decide +kernel
private theorem rank_w21_7045_stage38 : triRankFastB 60 82 23 23 10 = 196834 := w21GeometryArithmetic7045_112
private theorem ug_w21_7045_stage38 : pluckerUGFast 82 23 23 10 105 3 = (439427, 10026348) := w21GeometryArithmetic7045_113
private theorem other_w21_7045_stage38 : pluckerUGFast 82 23 23 10 105 13 = (310789, 9440941) := w21GeometryArithmetic7045_114
theorem w21_7045_stage38 : skewCheck 3201 3280 25000 13 ⟨60,82,23,23,10,3,149⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage38 rank_w21_7045_stage38 other_w21_7045_stage38 ug_w21_7045_stage38 (by decide +kernel)

private theorem stats_w21_7045_stage39 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w21_7045_stage39 : triRankFastB 136 185 58 58 28 = 5598378 := w21GeometryArithmetic7045_115
private theorem ug_w21_7045_stage39 : pluckerUGFast 185 58 58 28 243 28 = (9036360, 593124675) := w21GeometryArithmetic7045_116
private theorem other_w21_7045_stage39 : pluckerUGFast 185 58 58 28 243 16 = (10812062, 615523638) := w21GeometryArithmetic7045_117
theorem w21_7045_stage39 : skewCheck 3201 3280 25000 16 ⟨136,185,58,58,28,28,144⟩ = true :=
  skewCheck_of_vals stats_w21_7045_stage39 rank_w21_7045_stage39 other_w21_7045_stage39 ug_w21_7045_stage39 (by decide +kernel)

theorem w21_7045_window_dimensions : windowCheck win704521 = true :=
  windowCheck_of_rows (W := win704521) (by decide) (by decide) (by decide) w21_7045_row0 w21_7045_row0 w21_7045_row0 w21_7045_row0 w21_7045_row4 w21_7045_row4 w21_7045_row6 w21_7045_row7 w21_7045_row8 w21_7045_row9 w21_7045_row10 w21_7045_row10

#print axioms w21_7045_window_dimensions

end Koala7000.MiddleBanks
