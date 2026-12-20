import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W19PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704519 : WindowCert :=
  { lo := 3001, hi := 3100
    ones := ![
    ⟨194,264,85,85,41,1,134864⟩,
    ⟨194,264,85,85,41,1,134864⟩,
    ⟨194,264,85,85,41,1,134864⟩,
    ⟨194,264,85,85,41,1,134864⟩,
    ⟨194,264,85,85,41,1,134864⟩,
    ⟨194,264,85,85,41,1,134864⟩,
    ⟨323,439,143,143,67,7,21861⟩,
    ⟨366,498,162,162,78,9,18536⟩,
    ⟨366,498,162,162,78,9,18536⟩,
    ⟨367,499,163,163,78,4,2198⟩]
    h0 := ⟨56,76,24,24,11,2,81⟩
    h1 := ⟨56,76,24,24,11,2,81⟩
    mI := 0
    skI := ⟨48,228,73,73,34,6,1⟩
    mT := 0
    skT := ⟨48,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨48,229,73,73,35,6,1⟩
  }

private theorem stats_w19_7045_row0 : triStatsFast 264 85 85 41 = (420525, 64147230, 23150750) := by decide +kernel
private theorem rank_w19_7045_row0 : triRankFastB 194 264 85 85 41 = 23619354 := w19GeometryArithmetic7045_0
private theorem ug_w19_7045_row0 : pluckerUGFast 264 85 85 41 349 1 = (62941935, 3808030769) := w19GeometryArithmetic7045_1
private theorem w19_7045_row0 : rowCheck 3001 3100 1 ⟨194,264,85,85,41,1,134864⟩ = true :=
  rowCheck_of_vals stats_w19_7045_row0 rank_w19_7045_row0 ug_w19_7045_row0 (by decide +kernel)

private theorem stats_w19_7045_row6 : triStatsFast 439 143 143 67 = (1929466, 490194320, 178682988) := by decide +kernel
private theorem rank_w19_7045_row6 : triRankFastB 323 439 143 143 67 = 180006052 := w19GeometryArithmetic7045_2
private theorem ug_w19_7045_row6 : pluckerUGFast 439 143 143 67 582 7 = (453806390, 47898755859) := w19GeometryArithmetic7045_3
private theorem w19_7045_row6 : rowCheck 3001 3100 1 ⟨323,439,143,143,67,7,21861⟩ = true :=
  rowCheck_of_vals stats_w19_7045_row6 rank_w19_7045_row6 ug_w19_7045_row6 (by decide +kernel)

private theorem stats_w19_7045_row7 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w19_7045_row7 : triRankFastB 366 498 162 162 78 = 296230095 := w19GeometryArithmetic7045_4
private theorem ug_w19_7045_row7 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := w19GeometryArithmetic7045_5
private theorem w19_7045_row7 : rowCheck 3001 3100 1 ⟨366,498,162,162,78,9,18536⟩ = true :=
  rowCheck_of_vals stats_w19_7045_row7 rank_w19_7045_row7 ug_w19_7045_row7 (by decide +kernel)

private theorem stats_w19_7045_row9 : triStatsFast 499 163 163 78 = (2843289, 821404791, 300512682) := by decide +kernel
private theorem rank_w19_7045_row9 : triRankFastB 367 499 163 163 78 = 300964409 := w19GeometryArithmetic7045_6
private theorem ug_w19_7045_row9 : pluckerUGFast 499 163 163 78 662 4 = (789265151, 91191898981) := w19GeometryArithmetic7045_7
private theorem w19_7045_row9 : rowCheck 3001 3100 1 ⟨367,499,163,163,78,4,2198⟩ = true :=
  rowCheck_of_vals stats_w19_7045_row9 rank_w19_7045_row9 ug_w19_7045_row9 (by decide +kernel)

private theorem stats_w19_7045_row10 : triStatsFast 76 24 24 11 = (10920, 478114, 167778) := by decide +kernel
private theorem rank_w19_7045_row10 : triRankFastB 56 76 24 24 11 = 180428 := w19GeometryArithmetic7045_8
private theorem ug_w19_7045_row10 : pluckerUGFast 76 24 24 11 100 2 = (425793, 8421145) := w19GeometryArithmetic7045_9
private theorem w19_7045_row10 : rowCheck 3001 3100 2 ⟨56,76,24,24,11,2,81⟩ = true :=
  rowCheck_of_vals stats_w19_7045_row10 rank_w19_7045_row10 ug_w19_7045_row10 (by decide +kernel)

private theorem stats_w19_7045_stage0 : triStatsFast 215 69 69 33 = (228327, 28351546, 10192265) := by decide +kernel
private theorem rank_w19_7045_stage0 : triRankFastB 158 215 69 69 33 = 10463038 := w19GeometryArithmetic7045_10
private theorem ug_w19_7045_stage0 : pluckerUGFast 215 69 69 33 284 72 = (9787952, 1010640080) := w19GeometryArithmetic7045_11
private theorem other_w19_7045_stage0 : pluckerUGFast 215 69 69 33 284 4 = (25963347, 1372299277) := w19GeometryArithmetic7045_12
theorem w19_7045_stage0 : skewCheck 3001 3100 25000 4 ⟨158,215,69,69,33,72,145⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage0 rank_w19_7045_stage0 other_w19_7045_stage0 ug_w19_7045_stage0 (by decide +kernel)

private theorem stats_w19_7045_stage1 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w19_7045_stage1 : triRankFastB 150 204 65 65 31 = 8424939 := w19GeometryArithmetic7045_13
private theorem ug_w19_7045_stage1 : pluckerUGFast 204 65 65 31 269 45 = (11263624, 922016356) := w19GeometryArithmetic7045_14
private theorem other_w19_7045_stage1 : pluckerUGFast 204 65 65 31 269 9 = (18785366, 1038803666) := w19GeometryArithmetic7045_15
theorem w19_7045_stage1 : skewCheck 3001 3100 25000 9 ⟨150,204,65,65,31,45,137⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage1 rank_w19_7045_stage1 other_w19_7045_stage1 ug_w19_7045_stage1 (by decide +kernel)

private theorem stats_w19_7045_stage2 : triStatsFast 186 59 59 28 = (146160, 15676704, 5574438) := by decide +kernel
private theorem rank_w19_7045_stage2 : triRankFastB 137 186 59 59 28 = 5842979 := w19GeometryArithmetic7045_16
private theorem ug_w19_7045_stage2 : pluckerUGFast 186 59 59 28 245 36 = (8392293, 598073033) := w19GeometryArithmetic7045_17
private theorem other_w19_7045_stage2 : pluckerUGFast 186 59 59 28 245 12 = (12066972, 649231951) := w19GeometryArithmetic7045_18
theorem w19_7045_stage2 : skewCheck 3001 3100 25000 12 ⟨137,186,59,59,28,36,147⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage2 rank_w19_7045_stage2 other_w19_7045_stage2 ug_w19_7045_stage2 (by decide +kernel)

private theorem stats_w19_7045_stage3 : triStatsFast 185 58 58 29 = (141300, 15051675, 5305985) := by decide +kernel
private theorem rank_w19_7045_stage3 : triRankFastB 136 185 58 58 29 = 5604591 := w19GeometryArithmetic7045_19
private theorem ug_w19_7045_stage3 : pluckerUGFast 185 58 58 29 243 30 = (8788779, 589079148) := w19GeometryArithmetic7045_20
private theorem other_w19_7045_stage3 : pluckerUGFast 185 58 58 29 243 16 = (10823370, 616183696) := w19GeometryArithmetic7045_21
theorem w19_7045_stage3 : skewCheck 3001 3100 25000 16 ⟨136,185,58,58,29,30,154⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage3 rank_w19_7045_stage3 other_w19_7045_stage3 ug_w19_7045_stage3 (by decide +kernel)

private theorem stats_w19_7045_stage4 : triStatsFast 182 56 56 27 = (130200, 13612130, 4719190) := by decide +kernel
private theorem rank_w19_7045_stage4 : triRankFastB 133 182 56 56 27 = 5027348 := w19GeometryArithmetic7045_22
private theorem ug_w19_7045_stage4 : pluckerUGFast 182 56 56 27 238 27 = (8272272, 532971722) := w19GeometryArithmetic7045_23
private theorem other_w19_7045_stage4 : pluckerUGFast 182 56 56 27 238 19 = (9313668, 546951516) := w19GeometryArithmetic7045_24
theorem w19_7045_stage4 : skewCheck 3001 3100 25000 19 ⟨133,182,56,56,27,27,167⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage4 rank_w19_7045_stage4 other_w19_7045_stage4 ug_w19_7045_stage4 (by decide +kernel)

private theorem stats_w19_7045_stage5 : triStatsFast 189 57 57 22 = (133722, 14479374, 4829356) := by decide +kernel
private theorem rank_w19_7045_stage5 : triRankFastB 138 189 57 57 22 = 5373313 := w19GeometryArithmetic7045_25
private theorem ug_w19_7045_stage5 : pluckerUGFast 189 57 57 22 246 26 = (9104192, 598022458) := w19GeometryArithmetic7045_26
private theorem other_w19_7045_stage5 : pluckerUGFast 189 57 57 22 246 22 = (9627714, 605259287) := w19GeometryArithmetic7045_27
theorem w19_7045_stage5 : skewCheck 3001 3100 25000 22 ⟨138,189,57,57,22,26,188⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage5 rank_w19_7045_stage5 other_w19_7045_stage5 ug_w19_7045_stage5 (by decide +kernel)

private theorem stats_w19_7045_stage6 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w19_7045_stage6 : triRankFastB 109 149 45 45 18 = 2161039 := w19GeometryArithmetic7045_28
private theorem ug_w19_7045_stage6 : pluckerUGFast 149 45 45 18 194 16 = (3950445, 192343087) := w19GeometryArithmetic7045_29
private theorem other_w19_7045_stage6 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := w19GeometryArithmetic7045_30
theorem w19_7045_stage6 : skewCheck 3001 3100 25000 18 ⟨109,149,45,45,18,16,152⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage6 rank_w19_7045_stage6 other_w19_7045_stage6 ug_w19_7045_stage6 (by decide +kernel)

private theorem stats_w19_7045_stage7 : triStatsFast 100 30 30 12 = (21242, 1215981, 403910) := by decide +kernel
private theorem rank_w19_7045_stage7 : triRankFastB 73 100 30 30 12 = 454333 := w19GeometryArithmetic7045_31
private theorem ug_w19_7045_stage7 : pluckerUGFast 100 30 30 12 130 6 = (957523, 28007889) := w19GeometryArithmetic7045_32
private theorem other_w19_7045_stage7 : pluckerUGFast 100 30 30 12 130 13 = (784688, 27084977) := w19GeometryArithmetic7045_33
theorem w19_7045_stage7 : skewCheck 3001 3100 25000 13 ⟨73,100,30,30,12,6,125⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage7 rank_w19_7045_stage7 other_w19_7045_stage7 ug_w19_7045_stage7 (by decide +kernel)

private theorem stats_w19_7045_stage8 : triStatsFast 195 61 61 30 = (164176, 18428880, 6485200) := by decide +kernel
private theorem rank_w19_7045_stage8 : triRankFastB 143 195 61 61 30 = 6824801 := w19GeometryArithmetic7045_34
private theorem ug_w19_7045_stage8 : pluckerUGFast 195 61 61 30 256 46 = (8763655, 706024416) := w19GeometryArithmetic7045_35
private theorem other_w19_7045_stage8 : pluckerUGFast 195 61 61 30 256 8 = (15409023, 810767067) := w19GeometryArithmetic7045_36
theorem w19_7045_stage8 : skewCheck 3001 3100 25000 8 ⟨143,195,61,61,30,46,140⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage8 rank_w19_7045_stage8 other_w19_7045_stage8 ug_w19_7045_stage8 (by decide +kernel)

private theorem stats_w19_7045_stage9 : triStatsFast 165 50 50 18 = (88407, 8360836, 2769440) := by decide +kernel
private theorem rank_w19_7045_stage9 : triRankFastB 121 165 50 50 18 = 3135208 := w19GeometryArithmetic7045_37
private theorem ug_w19_7045_stage9 : pluckerUGFast 165 50 50 18 215 19 = (5582985, 305776416) := w19GeometryArithmetic7045_38
private theorem other_w19_7045_stage9 : pluckerUGFast 165 50 50 18 215 18 = (5674779, 306718336) := w19GeometryArithmetic7045_39
theorem w19_7045_stage9 : skewCheck 3001 3100 25000 18 ⟨121,165,50,50,18,19,159⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage9 rank_w19_7045_stage9 other_w19_7045_stage9 ug_w19_7045_stage9 (by decide +kernel)

private theorem stats_w19_7045_stage10 : triStatsFast 137 40 40 15 = (49088, 3837288, 1237440) := by decide +kernel
private theorem rank_w19_7045_stage10 : triRankFastB 100 137 40 40 15 = 1440676 := w19GeometryArithmetic7045_40
private theorem ug_w19_7045_stage10 : pluckerUGFast 137 40 40 15 177 14 = (2667772, 119044663) := w19GeometryArithmetic7045_41
private theorem other_w19_7045_stage10 : pluckerUGFast 137 40 40 15 177 15 = (2616211, 118632131) := w19GeometryArithmetic7045_42
theorem w19_7045_stage10 : skewCheck 3001 3100 25000 15 ⟨100,137,40,40,15,14,149⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage10 rank_w19_7045_stage10 other_w19_7045_stage10 ug_w19_7045_stage10 (by decide +kernel)

private theorem stats_w19_7045_stage11 : triStatsFast 108 33 33 14 = (27750, 1719650, 584750) := by decide +kernel
private theorem rank_w19_7045_stage11 : triRankFastB 79 108 33 33 14 = 641240 := w19GeometryArithmetic7045_43
private theorem ug_w19_7045_stage11 : pluckerUGFast 108 33 33 14 141 7 = (1330961, 42344414) := w19GeometryArithmetic7045_44
private theorem other_w19_7045_stage11 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := w19GeometryArithmetic7045_45
theorem w19_7045_stage11 : skewCheck 3001 3100 25000 14 ⟨79,108,33,33,14,7,118⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage11 rank_w19_7045_stage11 other_w19_7045_stage11 ug_w19_7045_stage11 (by decide +kernel)

private theorem stats_w19_7045_stage12 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w19_7045_stage12 : triRankFastB 68 93 28 28 12 = 352998 := w19GeometryArithmetic7045_46
private theorem ug_w19_7045_stage12 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := w19GeometryArithmetic7045_47
private theorem other_w19_7045_stage12 : pluckerUGFast 93 28 28 12 121 13 = (591980, 19393436) := w19GeometryArithmetic7045_48
theorem w19_7045_stage12 : skewCheck 3001 3100 25000 13 ⟨68,93,28,28,12,5,131⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage12 rank_w19_7045_stage12 other_w19_7045_stage12 ug_w19_7045_stage12 (by decide +kernel)

private theorem stats_w19_7045_stage13 : triStatsFast 216 69 69 34 = (229950, 28668990, 10274880) := by decide +kernel
private theorem rank_w19_7045_stage13 : triRankFastB 159 216 69 69 34 = 10636475 := w19GeometryArithmetic7045_49
private theorem ug_w19_7045_stage13 : pluckerUGFast 216 69 69 34 285 72 = (9958701, 1031283175) := w19GeometryArithmetic7045_50
private theorem other_w19_7045_stage13 : pluckerUGFast 216 69 69 34 285 4 = (26263730, 1395950854) := w19GeometryArithmetic7045_51
theorem w19_7045_stage13 : skewCheck 3001 3100 25000 4 ⟨159,216,69,69,34,72,145⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage13 rank_w19_7045_stage13 other_w19_7045_stage13 ug_w19_7045_stage13 (by decide +kernel)

private theorem stats_w19_7045_stage14 : triStatsFast 115 34 34 13 = (30492, 2003771, 654115) := by decide +kernel
private theorem rank_w19_7045_stage14 : triRankFastB 84 115 34 34 13 = 751950 := w19GeometryArithmetic7045_52
private theorem ug_w19_7045_stage14 : pluckerUGFast 115 34 34 13 149 8 = (1530160, 52921568) := w19GeometryArithmetic7045_53
private theorem other_w19_7045_stage14 : pluckerUGFast 115 34 34 13 149 14 = (1322409, 51651270) := w19GeometryArithmetic7045_54
theorem w19_7045_stage14 : skewCheck 3001 3100 25000 14 ⟨84,115,34,34,13,8,125⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage14 rank_w19_7045_stage14 other_w19_7045_stage14 ug_w19_7045_stage14 (by decide +kernel)

private theorem stats_w19_7045_stage15 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w19_7045_stage15 : triRankFastB 74 101 30 30 13 = 478236 := w19GeometryArithmetic7045_55
private theorem ug_w19_7045_stage15 : pluckerUGFast 101 30 30 13 131 7 = (968424, 29408926) := w19GeometryArithmetic7045_56
private theorem other_w19_7045_stage15 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := w19GeometryArithmetic7045_57
theorem w19_7045_stage15 : skewCheck 3001 3100 25000 13 ⟨74,101,30,30,13,7,135⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage15 rank_w19_7045_stage15 other_w19_7045_stage15 ug_w19_7045_stage15 (by decide +kernel)

private theorem stats_w19_7045_stage16 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w19_7045_stage16 : triRankFastB 69 94 28 28 12 = 365153 := w19GeometryArithmetic7045_58
private theorem ug_w19_7045_stage16 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := w19GeometryArithmetic7045_59
private theorem other_w19_7045_stage16 : pluckerUGFast 94 28 28 12 122 14 = (591579, 19977500) := w19GeometryArithmetic7045_60
theorem w19_7045_stage16 : skewCheck 3001 3100 25000 14 ⟨69,94,28,28,12,5,143⟩ = true :=
  skewCheck_of_vals stats_w19_7045_stage16 rank_w19_7045_stage16 other_w19_7045_stage16 ug_w19_7045_stage16 (by decide +kernel)

theorem w19_7045_window_dimensions : windowCheck win704519 = true :=
  windowCheck_of_rows (W := win704519) (by decide) (by decide) (by decide) w19_7045_row0 w19_7045_row0 w19_7045_row0 w19_7045_row0 w19_7045_row0 w19_7045_row0 w19_7045_row6 w19_7045_row7 w19_7045_row7 w19_7045_row9 w19_7045_row10 w19_7045_row10

#print axioms w19_7045_window_dimensions

end Koala7000.MiddleBanks
