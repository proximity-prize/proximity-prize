import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W20PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704520 : WindowCert :=
  { lo := 3101, hi := 3200
    ones := ![
    ⟨216,294,96,96,45,2,100000⟩,
    ⟨216,294,96,96,45,2,100000⟩,
    ⟨216,294,96,96,45,2,100000⟩,
    ⟨216,294,96,96,45,2,100000⟩,
    ⟨216,294,96,96,45,2,100000⟩,
    ⟨216,294,96,96,45,2,100000⟩,
    ⟨322,438,143,143,67,7,54702⟩,
    ⟨366,497,162,162,78,9,37365⟩,
    ⟨366,498,162,162,78,9,34747⟩,
    ⟨367,499,162,162,78,3,1962⟩]
    h0 := ⟨47,64,19,19,8,2,98⟩
    h1 := ⟨47,64,19,19,8,2,98⟩
    mI := 0
    skI := ⟨46,196,63,63,29,5,2⟩
    mT := 0
    skT := ⟨46,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨46,229,73,73,35,6,1⟩
  }

private theorem stats_w20_7045_row0 : triStatsFast 294 96 96 45 = (590824, 100550710, 36687599) := by decide +kernel
private theorem rank_w20_7045_row0 : triRankFastB 216 294 96 96 45 = 36826063 := w20GeometryArithmetic7045_0
private theorem ug_w20_7045_row0 : pluckerUGFast 294 96 96 45 390 2 = (97211334, 6608990760) := w20GeometryArithmetic7045_1
private theorem w20_7045_row0 : rowCheck 3101 3200 1 ⟨216,294,96,96,45,2,100000⟩ = true :=
  rowCheck_of_vals stats_w20_7045_row0 rank_w20_7045_row0 ug_w20_7045_row0 (by decide +kernel)

private theorem stats_w20_7045_row6 : triStatsFast 438 143 143 67 = (1924230, 487895716, 178185602) := by decide +kernel
private theorem rank_w20_7045_row6 : triRankFastB 322 438 143 143 67 = 178689198 := w20GeometryArithmetic7045_2
private theorem ug_w20_7045_row6 : pluckerUGFast 438 143 143 67 581 7 = (451606640, 47532212427) := w20GeometryArithmetic7045_3
private theorem w20_7045_row6 : rowCheck 3101 3200 1 ⟨322,438,143,143,67,7,54702⟩ = true :=
  rowCheck_of_vals stats_w20_7045_row6 rank_w20_7045_row6 ug_w20_7045_row6 (by decide +kernel)

private theorem stats_w20_7045_row7 : triStatsFast 497 162 162 78 = (2800155, 805477680, 294223650) := by decide +kernel
private theorem rank_w20_7045_row7 : triRankFastB 366 497 162 162 78 = 296228280 := w20GeometryArithmetic7045_4
private theorem ug_w20_7045_row7 : pluckerUGFast 497 162 162 78 659 9 = (738337383, 88959119148) := w20GeometryArithmetic7045_5
private theorem w20_7045_row7 : rowCheck 3101 3200 1 ⟨366,497,162,162,78,9,37365⟩ = true :=
  rowCheck_of_vals stats_w20_7045_row7 rank_w20_7045_row7 ug_w20_7045_row7 (by decide +kernel)

private theorem stats_w20_7045_row8 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w20_7045_row8 : triRankFastB 366 498 162 162 78 = 296230095 := w20GeometryArithmetic7045_6
private theorem ug_w20_7045_row8 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := w20GeometryArithmetic7045_7
private theorem w20_7045_row8 : rowCheck 3101 3200 1 ⟨366,498,162,162,78,9,34747⟩ = true :=
  rowCheck_of_vals stats_w20_7045_row8 rank_w20_7045_row8 ug_w20_7045_row8 (by decide +kernel)

private theorem stats_w20_7045_row9 : triStatsFast 499 162 162 78 = (2813585, 812172535, 295670930) := by decide +kernel
private theorem rank_w20_7045_row9 : triRankFastB 367 499 162 162 78 = 298150585 := w20GeometryArithmetic7045_8
private theorem ug_w20_7045_row9 : pluckerUGFast 499 162 162 78 661 3 = (788042692, 90359301752) := w20GeometryArithmetic7045_9
private theorem w20_7045_row9 : rowCheck 3101 3200 1 ⟨367,499,162,162,78,3,1962⟩ = true :=
  rowCheck_of_vals stats_w20_7045_row9 rank_w20_7045_row9 ug_w20_7045_row9 (by decide +kernel)

private theorem stats_w20_7045_row10 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem rank_w20_7045_row10 : triRankFastB 47 64 19 19 8 = 83879 := w20GeometryArithmetic7045_10
private theorem ug_w20_7045_row10 : pluckerUGFast 64 19 19 8 83 2 = (191962, 3331926) := w20GeometryArithmetic7045_11
private theorem w20_7045_row10 : rowCheck 3101 3200 2 ⟨47,64,19,19,8,2,98⟩ = true :=
  rowCheck_of_vals stats_w20_7045_row10 rank_w20_7045_row10 ug_w20_7045_row10 (by decide +kernel)

private theorem stats_w20_7045_stage0 : triStatsFast 196 63 63 28 = (172782, 19561080, 7003906) := by decide +kernel
private theorem rank_w20_7045_stage0 : triRankFastB 144 196 63 63 28 = 7216615 := w20GeometryArithmetic7045_12
private theorem ug_w20_7045_stage0 : pluckerUGFast 196 63 63 28 259 42 = (9860917, 766125833) := w20GeometryArithmetic7045_13
private theorem other_w20_7045_stage0 : pluckerUGFast 196 63 63 28 259 8 = (16360357, 858033845) := w20GeometryArithmetic7045_14
theorem w20_7045_stage0 : skewCheck 3101 3200 25000 8 ⟨144,196,63,63,28,42,128⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage0 rank_w20_7045_stage0 other_w20_7045_stage0 ug_w20_7045_stage0 (by decide +kernel)

private theorem stats_w20_7045_stage1 : triStatsFast 185 59 59 28 = (145232, 15504096, 5538130) := by decide +kernel
private theorem rank_w20_7045_stage1 : triRankFastB 136 185 59 59 28 = 5743219 := w20GeometryArithmetic7045_15
private theorem ug_w20_7045_stage1 : pluckerUGFast 185 59 59 28 244 36 = (8268108, 586658242) := w20GeometryArithmetic7045_16
private theorem other_w20_7045_stage1 : pluckerUGFast 185 59 59 28 244 12 = (11917525, 637490964) := w20GeometryArithmetic7045_17
theorem w20_7045_stage1 : skewCheck 3101 3200 25000 12 ⟨136,185,59,59,28,36,147⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage1 rank_w20_7045_stage1 other_w20_7045_stage1 ug_w20_7045_stage1 (by decide +kernel)

private theorem stats_w20_7045_stage2 : triStatsFast 191 59 59 27 = (150150, 16482004, 5718608) := by decide +kernel
private theorem rank_w20_7045_stage2 : triRankFastB 140 191 59 59 27 = 6121675 := w20GeometryArithmetic7045_18
private theorem ug_w20_7045_stage2 : pluckerUGFast 191 59 59 27 250 32 = (9514679, 666599279) := w20GeometryArithmetic7045_19
private theorem other_w20_7045_stage2 : pluckerUGFast 191 59 59 27 250 17 = (11780796, 699005777) := w20GeometryArithmetic7045_20
theorem w20_7045_stage2 : skewCheck 3101 3200 25000 17 ⟨140,191,59,59,27,32,164⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage2 rank_w20_7045_stage2 other_w20_7045_stage2 ug_w20_7045_stage2 (by decide +kernel)

private theorem stats_w20_7045_stage3 : triStatsFast 180 56 56 26 = (128061, 13259475, 4631535) := by decide +kernel
private theorem rank_w20_7045_stage3 : triRankFastB 132 180 56 56 26 = 4921590 := w20GeometryArithmetic7045_21
private theorem ug_w20_7045_stage3 : pluckerUGFast 180 56 56 26 236 28 = (7895250, 509144602) := w20GeometryArithmetic7045_22
private theorem other_w20_7045_stage3 : pluckerUGFast 180 56 56 26 236 19 = (9034852, 524854449) := w20GeometryArithmetic7045_23
theorem w20_7045_stage3 : skewCheck 3101 3200 25000 19 ⟨132,180,56,56,26,28,173⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage3 rank_w20_7045_stage3 other_w20_7045_stage3 ug_w20_7045_stage3 (by decide +kernel)

private theorem stats_w20_7045_stage4 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem rank_w20_7045_stage4 : triRankFastB 138 188 58 58 23 = 5571375 := w20GeometryArithmetic7045_24
private theorem ug_w20_7045_stage4 : pluckerUGFast 188 58 58 23 246 25 = (9468951, 610295285) := w20GeometryArithmetic7045_25
private theorem other_w20_7045_stage4 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := w20GeometryArithmetic7045_26
theorem w20_7045_stage4 : skewCheck 3101 3200 25000 23 ⟨138,188,58,58,23,25,181⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage4 rank_w20_7045_stage4 other_w20_7045_stage4 ug_w20_7045_stage4 (by decide +kernel)

private theorem stats_w20_7045_stage5 : triStatsFast 161 49 49 19 = (85250, 7871830, 2645410) := by decide +kernel
private theorem rank_w20_7045_stage5 : triRankFastB 118 161 49 49 19 = 2942511 := w20GeometryArithmetic7045_27
private theorem ug_w20_7045_stage5 : pluckerUGFast 161 49 49 19 210 20 = (5125824, 278992539) := w20GeometryArithmetic7045_28
private theorem other_w20_7045_stage5 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := w20GeometryArithmetic7045_29
theorem w20_7045_stage5 : skewCheck 3101 3200 25000 19 ⟨118,161,49,49,19,20,167⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage5 rank_w20_7045_stage5 other_w20_7045_stage5 ug_w20_7045_stage5 (by decide +kernel)

private theorem stats_w20_7045_stage6 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w20_7045_stage6 : triRankFastB 109 149 45 45 18 = 2161039 := w20GeometryArithmetic7045_30
private theorem ug_w20_7045_stage6 : pluckerUGFast 149 45 45 18 194 14 = (4100214, 193583388) := w20GeometryArithmetic7045_31
private theorem other_w20_7045_stage6 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := w20GeometryArithmetic7045_32
theorem w20_7045_stage6 : skewCheck 3101 3200 25000 18 ⟨109,149,45,45,18,14,134⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage6 rank_w20_7045_stage6 other_w20_7045_stage6 ug_w20_7045_stage6 (by decide +kernel)

private theorem stats_w20_7045_stage7 : triStatsFast 134 40 40 14 = (46575, 3570210, 1160995) := by decide +kernel
private theorem rank_w20_7045_stage7 : triRankFastB 98 134 40 40 14 = 1339040 := w20GeometryArithmetic7045_33
private theorem ug_w20_7045_stage7 : pluckerUGFast 134 40 40 14 174 13 = (2512688, 107958122) := w20GeometryArithmetic7045_34
private theorem other_w20_7045_stage7 : pluckerUGFast 134 40 40 14 174 14 = (2462270, 107590015) := w20GeometryArithmetic7045_35
theorem w20_7045_stage7 : skewCheck 3101 3200 25000 14 ⟨98,134,40,40,14,13,139⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage7 rank_w20_7045_stage7 other_w20_7045_stage7 ug_w20_7045_stage7 (by decide +kernel)

private theorem stats_w20_7045_stage8 : triStatsFast 125 37 37 13 = (37625, 2687650, 867825) := by decide +kernel
private theorem rank_w20_7045_stage8 : triRankFastB 91 125 37 37 13 = 1000436 := w20GeometryArithmetic7045_36
private theorem ug_w20_7045_stage8 : pluckerUGFast 125 37 37 13 162 12 = (1899811, 76169858) := w20GeometryArithmetic7045_37
private theorem other_w20_7045_stage8 : pluckerUGFast 125 37 37 13 162 13 = (1858734, 75883285) := w20GeometryArithmetic7045_38
theorem w20_7045_stage8 : skewCheck 3101 3200 25000 13 ⟨91,125,37,37,13,12,142⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage8 rank_w20_7045_stage8 other_w20_7045_stage8 ug_w20_7045_stage8 (by decide +kernel)

private theorem stats_w20_7045_stage9 : triStatsFast 113 34 34 13 = (29876, 1933239, 640549) := by decide +kernel
private theorem rank_w20_7045_stage9 : triRankFastB 83 113 34 34 13 = 731308 := w20GeometryArithmetic7045_39
private theorem ug_w20_7045_stage9 : pluckerUGFast 113 34 34 13 147 8 = (1469326, 49896268) := w20GeometryArithmetic7045_40
private theorem other_w20_7045_stage9 : pluckerUGFast 113 34 34 13 147 13 = (1296173, 48885145) := w20GeometryArithmetic7045_41
theorem w20_7045_stage9 : skewCheck 3101 3200 25000 13 ⟨83,113,34,34,13,8,114⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage9 rank_w20_7045_stage9 other_w20_7045_stage9 ug_w20_7045_stage9 (by decide +kernel)

private theorem stats_w20_7045_stage10 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w20_7045_stage10 : triRankFastB 82 112 34 34 15 = 738150 := w20GeometryArithmetic7045_42
private theorem ug_w20_7045_stage10 : pluckerUGFast 112 34 34 15 146 8 = (1495252, 50273984) := w20GeometryArithmetic7045_43
private theorem other_w20_7045_stage10 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := w20GeometryArithmetic7045_44
theorem w20_7045_stage10 : skewCheck 3101 3200 25000 15 ⟨82,112,34,34,15,8,124⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage10 rank_w20_7045_stage10 other_w20_7045_stage10 ug_w20_7045_stage10 (by decide +kernel)

private theorem stats_w20_7045_stage11 : triStatsFast 104 31 31 13 = (23807, 1416317, 470729) := by decide +kernel
private theorem rank_w20_7045_stage11 : triRankFastB 76 104 31 31 13 = 531072 := w20GeometryArithmetic7045_45
private theorem ug_w20_7045_stage11 : pluckerUGFast 104 31 31 13 135 8 = (1058057, 33704907) := w20GeometryArithmetic7045_46
private theorem other_w20_7045_stage11 : pluckerUGFast 104 31 31 13 135 13 = (925884, 32919210) := w20GeometryArithmetic7045_47
theorem w20_7045_stage11 : skewCheck 3101 3200 25000 13 ⟨76,104,31,31,13,8,134⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage11 rank_w20_7045_stage11 other_w20_7045_stage11 ug_w20_7045_stage11 (by decide +kernel)

private theorem stats_w20_7045_stage12 : triStatsFast 104 30 30 13 = (22680, 1344021, 435792) := by decide +kernel
private theorem rank_w20_7045_stage12 : triRankFastB 76 104 30 30 13 = 508731 := w20GeometryArithmetic7045_48
private theorem ug_w20_7045_stage12 : pluckerUGFast 104 30 30 13 134 7 = (1035894, 32434345) := w20GeometryArithmetic7045_49
private theorem other_w20_7045_stage12 : pluckerUGFast 104 30 30 13 134 13 = (881977, 31561075) := w20GeometryArithmetic7045_50
theorem w20_7045_stage12 : skewCheck 3101 3200 25000 13 ⟨76,104,30,30,13,7,126⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage12 rank_w20_7045_stage12 other_w20_7045_stage12 ug_w20_7045_stage12 (by decide +kernel)

private theorem stats_w20_7045_stage13 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w20_7045_stage13 : triRankFastB 71 97 29 29 12 = 408222 := w20GeometryArithmetic7045_51
private theorem ug_w20_7045_stage13 : pluckerUGFast 97 29 29 12 126 6 = (849358, 24254321) := w20GeometryArithmetic7045_52
private theorem other_w20_7045_stage13 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := w20GeometryArithmetic7045_53
theorem w20_7045_stage13 : skewCheck 3101 3200 25000 12 ⟨71,97,29,29,12,6,117⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage13 rank_w20_7045_stage13 other_w20_7045_stage13 ug_w20_7045_stage13 (by decide +kernel)

private theorem stats_w20_7045_stage14 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w20_7045_stage14 : triRankFastB 72 98 29 29 13 = 428781 := w20GeometryArithmetic7045_54
private theorem ug_w20_7045_stage14 : pluckerUGFast 98 29 29 13 127 6 = (884161, 25518213) := w20GeometryArithmetic7045_55
private theorem other_w20_7045_stage14 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := w20GeometryArithmetic7045_56
theorem w20_7045_stage14 : skewCheck 3101 3200 25000 13 ⟨72,98,29,29,13,6,125⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage14 rank_w20_7045_stage14 other_w20_7045_stage14 ug_w20_7045_stage14 (by decide +kernel)

private theorem stats_w20_7045_stage15 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w20_7045_stage15 : triRankFastB 68 93 28 28 12 = 352998 := w20GeometryArithmetic7045_57
private theorem ug_w20_7045_stage15 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := w20GeometryArithmetic7045_58
private theorem other_w20_7045_stage15 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := w20GeometryArithmetic7045_59
theorem w20_7045_stage15 : skewCheck 3101 3200 25000 12 ⟨68,93,28,28,12,5,113⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage15 rank_w20_7045_stage15 other_w20_7045_stage15 ug_w20_7045_stage15 (by decide +kernel)

private theorem stats_w20_7045_stage16 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w20_7045_stage16 : triRankFastB 72 98 29 29 13 = 428781 := w20GeometryArithmetic7045_54
private theorem ug_w20_7045_stage16 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := w20GeometryArithmetic7045_60
private theorem other_w20_7045_stage16 : pluckerUGFast 98 29 29 13 127 14 = (703195, 24483808) := w20GeometryArithmetic7045_61
theorem w20_7045_stage16 : skewCheck 3101 3200 25000 14 ⟨72,98,29,29,13,5,119⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage16 rank_w20_7045_stage16 other_w20_7045_stage16 ug_w20_7045_stage16 (by decide +kernel)

private theorem stats_w20_7045_stage17 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w20_7045_stage17 : triRankFastB 66 90 27 27 12 = 313894 := w20GeometryArithmetic7045_62
private theorem ug_w20_7045_stage17 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := w20GeometryArithmetic7045_63
private theorem other_w20_7045_stage17 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := w20GeometryArithmetic7045_64
theorem w20_7045_stage17 : skewCheck 3101 3200 25000 12 ⟨66,90,27,27,12,5,125⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage17 rank_w20_7045_stage17 other_w20_7045_stage17 ug_w20_7045_stage17 (by decide +kernel)

private theorem stats_w20_7045_stage18 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w20_7045_stage18 : triRankFastB 72 98 29 29 13 = 428781 := w20GeometryArithmetic7045_54
private theorem ug_w20_7045_stage18 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := w20GeometryArithmetic7045_60
private theorem other_w20_7045_stage18 : pluckerUGFast 98 29 29 13 127 15 = (684753, 24315561) := w20GeometryArithmetic7045_65
theorem w20_7045_stage18 : skewCheck 3101 3200 25000 15 ⟨72,98,29,29,13,5,130⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage18 rank_w20_7045_stage18 other_w20_7045_stage18 ug_w20_7045_stage18 (by decide +kernel)

private theorem stats_w20_7045_stage19 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w20_7045_stage19 : triRankFastB 66 90 26 26 11 = 293531 := w20GeometryArithmetic7045_66
private theorem ug_w20_7045_stage19 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := w20GeometryArithmetic7045_67
private theorem other_w20_7045_stage19 : pluckerUGFast 90 26 26 11 116 12 = (494194, 15594302) := w20GeometryArithmetic7045_68
theorem w20_7045_stage19 : skewCheck 3101 3200 25000 12 ⟨66,90,26,26,11,5,137⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage19 rank_w20_7045_stage19 other_w20_7045_stage19 ug_w20_7045_stage19 (by decide +kernel)

private theorem stats_w20_7045_stage20 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w20_7045_stage20 : triRankFastB 72 98 29 29 13 = 428781 := w20GeometryArithmetic7045_54
private theorem ug_w20_7045_stage20 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := w20GeometryArithmetic7045_60
private theorem other_w20_7045_stage20 : pluckerUGFast 98 29 29 13 127 16 = (666763, 24135405) := w20GeometryArithmetic7045_69
theorem w20_7045_stage20 : skewCheck 3101 3200 25000 16 ⟨72,98,29,29,13,5,143⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage20 rank_w20_7045_stage20 other_w20_7045_stage20 ug_w20_7045_stage20 (by decide +kernel)

private theorem stats_w20_7045_stage21 : triStatsFast 94 28 28 13 = (18144, 975576, 326697) := by decide +kernel
private theorem rank_w20_7045_stage21 : triRankFastB 69 94 28 28 13 = 370051 := w20GeometryArithmetic7045_70
private theorem ug_w20_7045_stage21 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := w20GeometryArithmetic7045_71
private theorem other_w20_7045_stage21 : pluckerUGFast 94 28 28 13 122 15 = (582591, 20081562) := w20GeometryArithmetic7045_72
theorem w20_7045_stage21 : skewCheck 3101 3200 25000 15 ⟨69,94,28,28,13,5,149⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage21 rank_w20_7045_stage21 other_w20_7045_stage21 ug_w20_7045_stage21 (by decide +kernel)

private theorem stats_w20_7045_stage22 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w20_7045_stage22 : triRankFastB 66 90 26 26 11 = 293531 := w20GeometryArithmetic7045_66
private theorem ug_w20_7045_stage22 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := w20GeometryArithmetic7045_67
private theorem other_w20_7045_stage22 : pluckerUGFast 90 26 26 11 116 13 = (480138, 15484954) := w20GeometryArithmetic7045_73
theorem w20_7045_stage22 : skewCheck 3101 3200 25000 13 ⟨66,90,26,26,11,5,155⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage22 rank_w20_7045_stage22 other_w20_7045_stage22 ug_w20_7045_stage22 (by decide +kernel)

private theorem stats_w20_7045_stage23 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w20_7045_stage23 : triRankFastB 65 89 26 26 11 = 283355 := w20GeometryArithmetic7045_74
private theorem ug_w20_7045_stage23 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w20GeometryArithmetic7045_75
private theorem other_w20_7045_stage23 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := w20GeometryArithmetic7045_76
theorem w20_7045_stage23 : skewCheck 3101 3200 25000 13 ⟨65,89,26,26,11,5,159⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage23 rank_w20_7045_stage23 other_w20_7045_stage23 ug_w20_7045_stage23 (by decide +kernel)

private theorem stats_w20_7045_stage24 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w20_7045_stage24 : triRankFastB 71 97 29 29 12 = 408222 := w20GeometryArithmetic7045_51
private theorem ug_w20_7045_stage24 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := w20GeometryArithmetic7045_77
private theorem other_w20_7045_stage24 : pluckerUGFast 97 29 29 12 126 17 = (621820, 22734559) := w20GeometryArithmetic7045_78
theorem w20_7045_stage24 : skewCheck 3101 3200 25000 17 ⟨71,97,29,29,12,5,167⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage24 rank_w20_7045_stage24 other_w20_7045_stage24 ug_w20_7045_stage24 (by decide +kernel)

private theorem stats_w20_7045_stage25 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w20_7045_stage25 : triRankFastB 61 83 24 24 10 = 216039 := w20GeometryArithmetic7045_79
private theorem ug_w20_7045_stage25 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := w20GeometryArithmetic7045_80
private theorem other_w20_7045_stage25 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := w20GeometryArithmetic7045_81
theorem w20_7045_stage25 : skewCheck 3101 3200 25000 11 ⟨61,83,24,24,10,4,138⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage25 rank_w20_7045_stage25 other_w20_7045_stage25 ug_w20_7045_stage25 (by decide +kernel)

private theorem stats_w20_7045_stage26 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w20_7045_stage26 : triRankFastB 66 90 26 26 11 = 293531 := w20GeometryArithmetic7045_66
private theorem ug_w20_7045_stage26 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := w20GeometryArithmetic7045_82
private theorem other_w20_7045_stage26 : pluckerUGFast 90 26 26 11 116 14 = (466475, 15366545) := w20GeometryArithmetic7045_83
theorem w20_7045_stage26 : skewCheck 3101 3200 25000 14 ⟨66,90,26,26,11,4,142⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage26 rank_w20_7045_stage26 other_w20_7045_stage26 ug_w20_7045_stage26 (by decide +kernel)

private theorem stats_w20_7045_stage27 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w20_7045_stage27 : triRankFastB 63 86 25 25 11 = 250403 := w20GeometryArithmetic7045_84
private theorem ug_w20_7045_stage27 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w20GeometryArithmetic7045_85
private theorem other_w20_7045_stage27 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := w20GeometryArithmetic7045_86
theorem w20_7045_stage27 : skewCheck 3101 3200 25000 13 ⟨63,86,25,25,11,4,148⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage27 rank_w20_7045_stage27 other_w20_7045_stage27 ug_w20_7045_stage27 (by decide +kernel)

private theorem stats_w20_7045_stage28 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w20_7045_stage28 : triRankFastB 61 84 24 24 10 = 216040 := w20GeometryArithmetic7045_87
private theorem ug_w20_7045_stage28 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := w20GeometryArithmetic7045_88
private theorem other_w20_7045_stage28 : pluckerUGFast 84 24 24 10 108 12 = (362366, 10908618) := w20GeometryArithmetic7045_89
theorem w20_7045_stage28 : skewCheck 3101 3200 25000 12 ⟨61,84,24,24,10,4,157⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage28 rank_w20_7045_stage28 other_w20_7045_stage28 ug_w20_7045_stage28 (by decide +kernel)

private theorem stats_w20_7045_stage29 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w20_7045_stage29 : triRankFastB 66 90 26 26 11 = 293531 := w20GeometryArithmetic7045_66
private theorem ug_w20_7045_stage29 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := w20GeometryArithmetic7045_82
private theorem other_w20_7045_stage29 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := w20GeometryArithmetic7045_90
theorem w20_7045_stage29 : skewCheck 3101 3200 25000 15 ⟨66,90,26,26,11,4,161⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage29 rank_w20_7045_stage29 other_w20_7045_stage29 ug_w20_7045_stage29 (by decide +kernel)

private theorem stats_w20_7045_stage30 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w20_7045_stage30 : triRankFastB 65 89 26 26 11 = 283355 := w20GeometryArithmetic7045_74
private theorem ug_w20_7045_stage30 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := w20GeometryArithmetic7045_91
private theorem other_w20_7045_stage30 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := w20GeometryArithmetic7045_92
theorem w20_7045_stage30 : skewCheck 3101 3200 25000 15 ⟨65,89,26,26,11,4,165⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage30 rank_w20_7045_stage30 other_w20_7045_stage30 ug_w20_7045_stage30 (by decide +kernel)

private theorem stats_w20_7045_stage31 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w20_7045_stage31 : triRankFastB 63 86 25 25 11 = 250403 := w20GeometryArithmetic7045_84
private theorem ug_w20_7045_stage31 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w20GeometryArithmetic7045_85
private theorem other_w20_7045_stage31 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := w20GeometryArithmetic7045_93
theorem w20_7045_stage31 : skewCheck 3101 3200 25000 14 ⟨63,86,25,25,11,4,172⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage31 rank_w20_7045_stage31 other_w20_7045_stage31 ug_w20_7045_stage31 (by decide +kernel)

private theorem stats_w20_7045_stage32 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w20_7045_stage32 : triRankFastB 66 90 26 26 11 = 293531 := w20GeometryArithmetic7045_66
private theorem ug_w20_7045_stage32 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := w20GeometryArithmetic7045_82
private theorem other_w20_7045_stage32 : pluckerUGFast 90 26 26 11 116 16 = (440054, 15100493) := w20GeometryArithmetic7045_94
theorem w20_7045_stage32 : skewCheck 3101 3200 25000 16 ⟨66,90,26,26,11,4,186⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage32 rank_w20_7045_stage32 other_w20_7045_stage32 ug_w20_7045_stage32 (by decide +kernel)

private theorem stats_w20_7045_stage33 : triStatsFast 88 25 25 11 = (13770, 689190, 220476) := by decide +kernel
private theorem rank_w20_7045_stage33 : triRankFastB 64 88 25 25 11 = 259674 := w20GeometryArithmetic7045_95
private theorem ug_w20_7045_stage33 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := w20GeometryArithmetic7045_96
private theorem other_w20_7045_stage33 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := w20GeometryArithmetic7045_97
theorem w20_7045_stage33 : skewCheck 3101 3200 25000 15 ⟨64,88,25,25,11,4,191⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage33 rank_w20_7045_stage33 other_w20_7045_stage33 ug_w20_7045_stage33 (by decide +kernel)

private theorem stats_w20_7045_stage34 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w20_7045_stage34 : triRankFastB 136 185 58 58 28 = 5598378 := w20GeometryArithmetic7045_98
private theorem ug_w20_7045_stage34 : pluckerUGFast 185 58 58 28 243 30 = (8780118, 588471946) := w20GeometryArithmetic7045_99
private theorem other_w20_7045_stage34 : pluckerUGFast 185 58 58 28 243 16 = (10812062, 615523638) := w20GeometryArithmetic7045_100
theorem w20_7045_stage34 : skewCheck 3101 3200 25000 16 ⟨136,185,58,58,28,30,153⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage34 rank_w20_7045_stage34 other_w20_7045_stage34 ug_w20_7045_stage34 (by decide +kernel)

private theorem stats_w20_7045_stage35 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w20_7045_stage35 : triRankFastB 136 185 58 58 28 = 5598378 := w20GeometryArithmetic7045_98
private theorem ug_w20_7045_stage35 : pluckerUGFast 185 58 58 28 243 41 = (7452707, 556029462) := w20GeometryArithmetic7045_101
private theorem other_w20_7045_stage35 : pluckerUGFast 185 58 58 28 243 7 = (12727095, 628391483) := w20GeometryArithmetic7045_102
theorem w20_7045_stage35 : skewCheck 3101 3200 25000 7 ⟨136,185,58,58,28,41,125⟩ = true :=
  skewCheck_of_vals stats_w20_7045_stage35 rank_w20_7045_stage35 other_w20_7045_stage35 ug_w20_7045_stage35 (by decide +kernel)

theorem w20_7045_window_dimensions : windowCheck win704520 = true :=
  windowCheck_of_rows (W := win704520) (by decide) (by decide) (by decide) w20_7045_row0 w20_7045_row0 w20_7045_row0 w20_7045_row0 w20_7045_row0 w20_7045_row0 w20_7045_row6 w20_7045_row7 w20_7045_row8 w20_7045_row9 w20_7045_row10 w20_7045_row10

#print axioms w20_7045_window_dimensions

end Koala7000.MiddleBanks
