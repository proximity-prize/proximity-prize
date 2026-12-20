import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W23PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704523 : WindowCert :=
  { lo := 3350, hi := 3439
    ones := ![
    ⟨196,266,87,87,42,1,133597⟩,
    ⟨196,266,87,87,42,1,133597⟩,
    ⟨196,266,87,87,42,1,133597⟩,
    ⟨196,266,87,87,42,1,133597⟩,
    ⟨196,267,86,86,41,1,303096⟩,
    ⟨196,267,86,86,41,1,303096⟩,
    ⟨317,432,140,140,67,6,25264⟩,
    ⟨357,484,162,162,77,8,72275⟩,
    ⟨373,507,166,166,78,9,2274654⟩,
    ⟨389,528,174,174,82,4,2453⟩]
    h0 := ⟨44,60,18,18,8,2,95⟩
    h1 := ⟨44,60,18,18,8,2,95⟩
    mI := 0
    skI := ⟨44,214,69,69,33,4,1⟩
    mT := 0
    skT := ⟨44,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨44,229,73,73,35,6,1⟩
  }

private theorem stats_w23_7045_row0 : triStatsFast 266 87 87 42 = (442083, 68085727, 24901085) := by decide +kernel
private theorem rank_w23_7045_row0 : triRankFastB 196 266 87 87 42 = 25107222 := w23GeometryArithmetic7045_0
private theorem ug_w23_7045_row0 : pluckerUGFast 266 87 87 42 353 1 = (66817356, 4052382374) := w23GeometryArithmetic7045_1
private theorem w23_7045_row0 : rowCheck 3350 3439 1 ⟨196,266,87,87,42,1,133597⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row0 rank_w23_7045_row0 ug_w23_7045_row0 (by decide +kernel)

private theorem stats_w23_7045_row4 : triStatsFast 267 86 86 41 = (434700, 67066321, 24202367) := by decide +kernel
private theorem rank_w23_7045_row4 : triRankFastB 196 267 86 86 41 = 24629307 := w23GeometryArithmetic7045_2
private theorem ug_w23_7045_row4 : pluckerUGFast 267 86 86 41 353 1 = (65819181, 4025677971) := w23GeometryArithmetic7045_3
private theorem w23_7045_row4 : rowCheck 3350 3439 1 ⟨196,267,86,86,41,1,303096⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row4 rank_w23_7045_row4 ug_w23_7045_row4 (by decide +kernel)

private theorem stats_w23_7045_row6 : triStatsFast 432 140 140 67 = (1826616, 456363402, 165801306) := by decide +kernel
private theorem rank_w23_7045_row6 : triRankFastB 317 432 140 140 67 = 166795140 := w23GeometryArithmetic7045_4
private theorem ug_w23_7045_row6 : pluckerUGFast 432 140 140 67 572 6 = (426512405, 43971981447) := w23GeometryArithmetic7045_5
private theorem w23_7045_row6 : rowCheck 3350 3439 1 ⟨317,432,140,140,67,6,25264⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row6 rank_w23_7045_row6 ug_w23_7045_row6 (by decide +kernel)

private theorem stats_w23_7045_row7 : triStatsFast 484 162 162 77 = (2710032, 761816939, 284366706) := by decide +kernel
private theorem rank_w23_7045_row7 : triRankFastB 357 484 162 162 77 = 278947695 := w23GeometryArithmetic7045_6
private theorem ug_w23_7045_row7 : pluckerUGFast 484 162 162 77 646 8 = (703383392, 81306283398) := w23GeometryArithmetic7045_7
private theorem w23_7045_row7 : rowCheck 3350 3439 1 ⟨357,484,162,162,77,8,72275⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row7 rank_w23_7045_row7 ug_w23_7045_row7 (by decide +kernel)

private theorem stats_w23_7045_row8 : triStatsFast 507 166 166 78 = (2988175, 877363335, 321342770) := by decide +kernel
private theorem rank_w23_7045_row8 : triRankFastB 373 507 166 166 78 = 321464024 := w23GeometryArithmetic7045_8
private theorem ug_w23_7045_row8 : pluckerUGFast 507 166 166 78 673 9 = (805503285, 98715067700) := w23GeometryArithmetic7045_9
private theorem w23_7045_row8 : rowCheck 3350 3439 1 ⟨373,507,166,166,78,9,2274654⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row8 rank_w23_7045_row8 ug_w23_7045_row8 (by decide +kernel)

private theorem stats_w23_7045_row9 : triStatsFast 528 174 174 82 = (3411798, 1044131119, 384601084) := by decide +kernel
private theorem rank_w23_7045_row9 : triRankFastB 389 528 174 174 82 = 383033832 := w23GeometryArithmetic7045_10
private theorem ug_w23_7045_row9 : pluckerUGFast 528 174 174 82 702 4 = (1005401097, 122290147893) := w23GeometryArithmetic7045_11
private theorem w23_7045_row9 : rowCheck 3350 3439 1 ⟨389,528,174,174,82,4,2453⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row9 rank_w23_7045_row9 ug_w23_7045_row9 (by decide +kernel)

private theorem stats_w23_7045_row10 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem rank_w23_7045_row10 : triRankFastB 44 60 18 18 8 = 67274 := w23GeometryArithmetic7045_12
private theorem ug_w23_7045_row10 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := w23GeometryArithmetic7045_13
private theorem w23_7045_row10 : rowCheck 3350 3439 2 ⟨44,60,18,18,8,2,95⟩ = true :=
  rowCheck_of_vals stats_w23_7045_row10 rank_w23_7045_row10 ug_w23_7045_row10 (by decide +kernel)

private theorem stats_w23_7045_stage0 : triStatsFast 214 69 69 32 = (226347, 27991370, 10085922) := by decide +kernel
private theorem rank_w23_7045_stage0 : triRankFastB 157 214 69 69 32 = 10275161 := w23GeometryArithmetic7045_14
private theorem ug_w23_7045_stage0 : pluckerUGFast 214 69 69 32 283 69 = (10075759, 1016098257) := w23GeometryArithmetic7045_15
private theorem other_w23_7045_stage0 : pluckerUGFast 214 69 69 32 283 4 = (25623332, 1346872191) := w23GeometryArithmetic7045_16
theorem w23_7045_stage0 : skewCheck 3350 3439 25000 4 ⟨157,214,69,69,32,69,139⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage0 rank_w23_7045_stage0 other_w23_7045_stage0 ug_w23_7045_stage0 (by decide +kernel)

private theorem stats_w23_7045_stage1 : triStatsFast 202 64 64 32 = (186219, 21688887, 7717776) := by decide +kernel
private theorem rank_w23_7045_stage1 : triRankFastB 148 202 64 64 32 = 7982139 := w23GeometryArithmetic7045_17
private theorem ug_w23_7045_stage1 : pluckerUGFast 202 64 64 32 266 47 = (10382010, 859910671) := w23GeometryArithmetic7045_18
private theorem other_w23_7045_stage1 : pluckerUGFast 202 64 64 32 266 9 = (17889368, 982661012) := w23GeometryArithmetic7045_19
theorem w23_7045_stage1 : skewCheck 3350 3439 25000 9 ⟨148,202,64,64,32,47,143⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage1 rank_w23_7045_stage1 other_w23_7045_stage1 ug_w23_7045_stage1 (by decide +kernel)

private theorem stats_w23_7045_stage2 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w23_7045_stage2 : triRankFastB 146 199 63 63 29 = 7497069 := w23GeometryArithmetic7045_20
private theorem ug_w23_7045_stage2 : pluckerUGFast 199 63 63 29 262 36 = (11251795, 838142517) := w23GeometryArithmetic7045_21
private theorem other_w23_7045_stage2 : pluckerUGFast 199 63 63 29 262 14 = (15327886, 896767959) := w23GeometryArithmetic7045_22
theorem w23_7045_stage2 : skewCheck 3350 3439 25000 14 ⟨146,199,63,63,29,36,147⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage2 rank_w23_7045_stage2 other_w23_7045_stage2 ug_w23_7045_stage2 (by decide +kernel)

private theorem stats_w23_7045_stage3 : triStatsFast 195 60 60 29 = (159360, 17851120, 6191590) := by decide +kernel
private theorem rank_w23_7045_stage3 : triRankFastB 143 195 60 60 29 = 6644070 := w23GeometryArithmetic7045_23
private theorem ug_w23_7045_stage3 : pluckerUGFast 195 60 60 29 255 34 = (10118376, 733494700) := w23GeometryArithmetic7045_24
private theorem other_w23_7045_stage3 : pluckerUGFast 195 60 60 29 255 18 = (12635867, 772285969) := w23GeometryArithmetic7045_25
theorem w23_7045_stage3 : skewCheck 3350 3439 25000 18 ⟨143,195,60,60,29,34,174⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage3 rank_w23_7045_stage3 other_w23_7045_stage3 ug_w23_7045_stage3 (by decide +kernel)

private theorem stats_w23_7045_stage4 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem rank_w23_7045_stage4 : triRankFastB 131 178 56 56 26 = 4834488 := w23GeometryArithmetic7045_26
private theorem ug_w23_7045_stage4 : pluckerUGFast 178 56 56 26 234 25 = (8019372, 495361096) := w23GeometryArithmetic7045_27
private theorem other_w23_7045_stage4 : pluckerUGFast 178 56 56 26 234 19 = (8790679, 505150385) := w23GeometryArithmetic7045_28
theorem w23_7045_stage4 : skewCheck 3350 3439 25000 19 ⟨131,178,56,56,26,25,155⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage4 rank_w23_7045_stage4 other_w23_7045_stage4 ug_w23_7045_stage4 (by decide +kernel)

private theorem stats_w23_7045_stage5 : triStatsFast 182 55 55 21 = (119735, 12487475, 4165007) := by decide +kernel
private theorem rank_w23_7045_stage5 : triRankFastB 133 182 55 55 21 = 4642060 := w23GeometryArithmetic7045_29
private theorem ug_w23_7045_stage5 : pluckerUGFast 182 55 55 21 237 23 = (8086609, 499947944) := w23GeometryArithmetic7045_30
private theorem other_w23_7045_stage5 : pluckerUGFast 182 55 55 21 237 21 = (8326816, 502956532) := w23GeometryArithmetic7045_31
theorem w23_7045_stage5 : skewCheck 3350 3439 25000 21 ⟨133,182,55,55,21,23,167⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage5 rank_w23_7045_stage5 other_w23_7045_stage5 ug_w23_7045_stage5 (by decide +kernel)

private theorem stats_w23_7045_stage6 : triStatsFast 156 47 47 17 = (74493, 6655917, 2194755) := by decide +kernel
private theorem rank_w23_7045_stage6 : triRankFastB 114 156 47 47 17 = 2480775 := w23GeometryArithmetic7045_32
private theorem ug_w23_7045_stage6 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := w23GeometryArithmetic7045_33
private theorem other_w23_7045_stage6 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := w23GeometryArithmetic7045_33
theorem w23_7045_stage6 : skewCheck 3350 3439 25000 17 ⟨114,156,47,47,17,17,143⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage6 rank_w23_7045_stage6 other_w23_7045_stage6 ug_w23_7045_stage6 (by decide +kernel)

private theorem stats_w23_7045_stage7 : triStatsFast 140 42 42 16 = (55080, 4414509, 1460538) := by decide +kernel
private theorem rank_w23_7045_stage7 : triRankFastB 102 140 42 42 16 = 1636580 := w23GeometryArithmetic7045_34
private theorem ug_w23_7045_stage7 : pluckerUGFast 140 42 42 16 182 14 = (3077973, 138804251) := w23GeometryArithmetic7045_35
private theorem other_w23_7045_stage7 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := w23GeometryArithmetic7045_36
theorem w23_7045_stage7 : skewCheck 3350 3439 25000 16 ⟨102,140,42,42,16,14,134⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage7 rank_w23_7045_stage7 other_w23_7045_stage7 ug_w23_7045_stage7 (by decide +kernel)

private theorem stats_w23_7045_stage8 : triStatsFast 130 38 37 14 = (41907, 3107938, 999246) := by decide +kernel
private theorem rank_w23_7045_stage8 : triRankFastB 95 130 38 37 14 = 1171240 := w23GeometryArithmetic7045_37
private theorem ug_w23_7045_stage8 : pluckerUGFast 130 38 37 14 168 14 = (2130393, 91403348) := w23GeometryArithmetic7045_38
private theorem other_w23_7045_stage8 : pluckerUGFast 130 38 37 14 168 14 = (2130393, 91403348) := w23GeometryArithmetic7045_38
theorem w23_7045_stage8 : skewCheck 3350 3439 25000 14 ⟨95,130,38,37,14,14,146⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage8 rank_w23_7045_stage8 other_w23_7045_stage8 ug_w23_7045_stage8 (by decide +kernel)

private theorem stats_w23_7045_stage9 : triStatsFast 119 36 36 13 = (34272, 2336852, 771694) := by decide +kernel
private theorem rank_w23_7045_stage9 : triRankFastB 87 119 36 36 13 = 873065 := w23GeometryArithmetic7045_39
private theorem ug_w23_7045_stage9 : pluckerUGFast 119 36 36 13 155 11 = (1665412, 62767383) := w23GeometryArithmetic7045_40
private theorem other_w23_7045_stage9 : pluckerUGFast 119 36 36 13 155 13 = (1590244, 62270748) := w23GeometryArithmetic7045_41
theorem w23_7045_stage9 : skewCheck 3350 3439 25000 13 ⟨87,119,36,36,13,11,128⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage9 rank_w23_7045_stage9 other_w23_7045_stage9 ug_w23_7045_stage9 (by decide +kernel)

private theorem stats_w23_7045_stage10 : triStatsFast 113 34 34 13 = (29876, 1933239, 640549) := by decide +kernel
private theorem rank_w23_7045_stage10 : triRankFastB 83 113 34 34 13 = 731308 := w23GeometryArithmetic7045_42
private theorem ug_w23_7045_stage10 : pluckerUGFast 113 34 34 13 147 8 = (1469326, 49896268) := w23GeometryArithmetic7045_43
private theorem other_w23_7045_stage10 : pluckerUGFast 113 34 34 13 147 13 = (1296173, 48885145) := w23GeometryArithmetic7045_44
theorem w23_7045_stage10 : skewCheck 3350 3439 25000 13 ⟨83,113,34,34,13,8,107⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage10 rank_w23_7045_stage10 other_w23_7045_stage10 ug_w23_7045_stage10 (by decide +kernel)

private theorem stats_w23_7045_stage11 : triStatsFast 108 32 32 12 = (25389, 1567202, 510874) := by decide +kernel
private theorem rank_w23_7045_stage11 : triRankFastB 79 108 32 32 12 = 590222 := w23GeometryArithmetic7045_45
private theorem ug_w23_7045_stage11 : pluckerUGFast 108 32 32 12 140 7 = (1215032, 38989866) := w23GeometryArithmetic7045_46
private theorem other_w23_7045_stage11 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := w23GeometryArithmetic7045_47
theorem w23_7045_stage11 : skewCheck 3350 3439 25000 12 ⟨79,108,32,32,12,7,102⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage11 rank_w23_7045_stage11 other_w23_7045_stage11 ug_w23_7045_stage11 (by decide +kernel)

private theorem stats_w23_7045_stage12 : triStatsFast 104 31 31 13 = (23807, 1416317, 470729) := by decide +kernel
private theorem rank_w23_7045_stage12 : triRankFastB 76 104 31 31 13 = 531072 := w23GeometryArithmetic7045_48
private theorem ug_w23_7045_stage12 : pluckerUGFast 104 31 31 13 135 7 = (1089616, 33844800) := w23GeometryArithmetic7045_49
private theorem other_w23_7045_stage12 : pluckerUGFast 104 31 31 13 135 13 = (925884, 32919210) := w23GeometryArithmetic7045_50
theorem w23_7045_stage12 : skewCheck 3350 3439 25000 13 ⟨76,104,31,31,13,7,110⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage12 rank_w23_7045_stage12 other_w23_7045_stage12 ug_w23_7045_stage12 (by decide +kernel)

private theorem stats_w23_7045_stage13 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w23_7045_stage13 : triRankFastB 72 99 29 29 12 = 421680 := w23GeometryArithmetic7045_51
private theorem ug_w23_7045_stage13 : pluckerUGFast 99 29 29 12 128 7 = (862149, 25857852) := w23GeometryArithmetic7045_52
private theorem other_w23_7045_stage13 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := w23GeometryArithmetic7045_53
theorem w23_7045_stage13 : skewCheck 3350 3439 25000 12 ⟨72,99,29,29,12,7,118⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage13 rank_w23_7045_stage13 other_w23_7045_stage13 ug_w23_7045_stage13 (by decide +kernel)

private theorem stats_w23_7045_stage14 : triStatsFast 104 30 30 13 = (22680, 1344021, 435792) := by decide +kernel
private theorem rank_w23_7045_stage14 : triRankFastB 76 104 30 30 13 = 508731 := w23GeometryArithmetic7045_54
private theorem ug_w23_7045_stage14 : pluckerUGFast 104 30 30 13 134 7 = (1035894, 32434345) := w23GeometryArithmetic7045_55
private theorem other_w23_7045_stage14 : pluckerUGFast 104 30 30 13 134 14 = (860283, 31385604) := w23GeometryArithmetic7045_56
theorem w23_7045_stage14 : skewCheck 3350 3439 25000 14 ⟨76,104,30,30,13,7,125⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage14 rank_w23_7045_stage14 other_w23_7045_stage14 ug_w23_7045_stage14 (by decide +kernel)

private theorem stats_w23_7045_stage15 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w23_7045_stage15 : triRankFastB 68 93 28 28 12 = 352998 := w23GeometryArithmetic7045_57
private theorem ug_w23_7045_stage15 : pluckerUGFast 93 28 28 12 121 6 = (731251, 20146951) := w23GeometryArithmetic7045_58
private theorem other_w23_7045_stage15 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := w23GeometryArithmetic7045_59
theorem w23_7045_stage15 : skewCheck 3350 3439 25000 12 ⟨68,93,28,28,12,6,117⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage15 rank_w23_7045_stage15 other_w23_7045_stage15 ug_w23_7045_stage15 (by decide +kernel)

private theorem stats_w23_7045_stage16 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w23_7045_stage16 : triRankFastB 72 99 29 29 12 = 421680 := w23GeometryArithmetic7045_51
private theorem ug_w23_7045_stage16 : pluckerUGFast 99 29 29 12 128 6 = (889758, 25964660) := w23GeometryArithmetic7045_60
private theorem other_w23_7045_stage16 : pluckerUGFast 99 29 29 12 128 14 = (710242, 24946368) := w23GeometryArithmetic7045_61
theorem w23_7045_stage16 : skewCheck 3350 3439 25000 14 ⟨72,99,29,29,12,6,125⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage16 rank_w23_7045_stage16 other_w23_7045_stage16 ug_w23_7045_stage16 (by decide +kernel)

private theorem stats_w23_7045_stage17 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w23_7045_stage17 : triRankFastB 66 90 27 27 12 = 313894 := w23GeometryArithmetic7045_62
private theorem ug_w23_7045_stage17 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := w23GeometryArithmetic7045_63
private theorem other_w23_7045_stage17 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := w23GeometryArithmetic7045_64
theorem w23_7045_stage17 : skewCheck 3350 3439 25000 12 ⟨66,90,27,27,12,5,111⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage17 rank_w23_7045_stage17 other_w23_7045_stage17 ug_w23_7045_stage17 (by decide +kernel)

private theorem stats_w23_7045_stage18 : triStatsFast 88 25 25 11 = (13770, 689190, 220476) := by decide +kernel
private theorem rank_w23_7045_stage18 : triRankFastB 64 88 25 25 11 = 259674 := w23GeometryArithmetic7045_65
private theorem ug_w23_7045_stage18 : pluckerUGFast 88 25 25 11 113 5 = (550360, 14264168) := w23GeometryArithmetic7045_66
private theorem other_w23_7045_stage18 : pluckerUGFast 88 25 25 11 113 11 = (453975, 13824600) := w23GeometryArithmetic7045_67
theorem w23_7045_stage18 : skewCheck 3350 3439 25000 11 ⟨64,88,25,25,11,5,119⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage18 rank_w23_7045_stage18 other_w23_7045_stage18 ug_w23_7045_stage18 (by decide +kernel)

private theorem stats_w23_7045_stage19 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w23_7045_stage19 : triRankFastB 61 84 24 24 10 = 216040 := w23GeometryArithmetic7045_68
private theorem ug_w23_7045_stage19 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := w23GeometryArithmetic7045_69
private theorem other_w23_7045_stage19 : pluckerUGFast 84 24 24 10 108 10 = (385482, 11064408) := w23GeometryArithmetic7045_70
theorem w23_7045_stage19 : skewCheck 3350 3439 25000 10 ⟨61,84,24,24,10,5,124⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage19 rank_w23_7045_stage19 other_w23_7045_stage19 ug_w23_7045_stage19 (by decide +kernel)

private theorem stats_w23_7045_stage20 : triStatsFast 86 26 26 12 = (14430, 711100, 240864) := by decide +kernel
private theorem rank_w23_7045_stage20 : triRankFastB 63 86 26 26 12 = 267640 := w23GeometryArithmetic7045_71
private theorem ug_w23_7045_stage20 : pluckerUGFast 86 26 26 12 112 5 = (563846, 14117229) := w23GeometryArithmetic7045_72
private theorem other_w23_7045_stage20 : pluckerUGFast 86 26 26 12 112 12 = (447116, 13549000) := w23GeometryArithmetic7045_73
theorem w23_7045_stage20 : skewCheck 3350 3439 25000 12 ⟨63,86,26,26,12,5,128⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage20 rank_w23_7045_stage20 other_w23_7045_stage20 ug_w23_7045_stage20 (by decide +kernel)

private theorem stats_w23_7045_stage21 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w23_7045_stage21 : triRankFastB 65 89 26 26 11 = 283355 := w23GeometryArithmetic7045_74
private theorem ug_w23_7045_stage21 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w23GeometryArithmetic7045_75
private theorem other_w23_7045_stage21 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := w23GeometryArithmetic7045_76
theorem w23_7045_stage21 : skewCheck 3350 3439 25000 13 ⟨65,89,26,26,11,5,136⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage21 rank_w23_7045_stage21 other_w23_7045_stage21 ug_w23_7045_stage21 (by decide +kernel)

private theorem stats_w23_7045_stage22 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w23_7045_stage22 : triRankFastB 61 84 24 24 10 = 216040 := w23GeometryArithmetic7045_68
private theorem ug_w23_7045_stage22 : pluckerUGFast 84 24 24 10 108 5 = (456002, 11364737) := w23GeometryArithmetic7045_69
private theorem other_w23_7045_stage22 : pluckerUGFast 84 24 24 10 108 11 = (373684, 10989375) := w23GeometryArithmetic7045_77
theorem w23_7045_stage22 : skewCheck 3350 3439 25000 11 ⟨61,84,24,24,10,5,142⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage22 rank_w23_7045_stage22 other_w23_7045_stage22 ug_w23_7045_stage22 (by decide +kernel)

private theorem stats_w23_7045_stage23 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w23_7045_stage23 : triRankFastB 61 83 24 24 10 = 216039 := w23GeometryArithmetic7045_78
private theorem ug_w23_7045_stage23 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := w23GeometryArithmetic7045_79
private theorem other_w23_7045_stage23 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := w23GeometryArithmetic7045_80
theorem w23_7045_stage23 : skewCheck 3350 3439 25000 11 ⟨61,83,24,24,10,4,118⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage23 rank_w23_7045_stage23 other_w23_7045_stage23 ug_w23_7045_stage23 (by decide +kernel)

private theorem stats_w23_7045_stage24 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w23_7045_stage24 : triRankFastB 65 89 26 26 11 = 283355 := w23GeometryArithmetic7045_74
private theorem ug_w23_7045_stage24 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := w23GeometryArithmetic7045_75
private theorem other_w23_7045_stage24 : pluckerUGFast 89 26 26 11 115 14 = (453200, 14786657) := w23GeometryArithmetic7045_81
theorem w23_7045_stage24 : skewCheck 3350 3439 25000 14 ⟨65,89,26,26,11,5,154⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage24 rank_w23_7045_stage24 other_w23_7045_stage24 ug_w23_7045_stage24 (by decide +kernel)

private theorem stats_w23_7045_stage25 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w23_7045_stage25 : triRankFastB 63 86 25 25 11 = 250403 := w23GeometryArithmetic7045_82
private theorem ug_w23_7045_stage25 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w23GeometryArithmetic7045_83
private theorem other_w23_7045_stage25 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := w23GeometryArithmetic7045_84
theorem w23_7045_stage25 : skewCheck 3350 3439 25000 13 ⟨63,86,25,25,11,4,127⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage25 rank_w23_7045_stage25 other_w23_7045_stage25 ug_w23_7045_stage25 (by decide +kernel)

private theorem stats_w23_7045_stage26 : triStatsFast 82 24 24 11 = (11928, 558250, 183702) := by decide +kernel
private theorem rank_w23_7045_stage26 : triRankFastB 60 82 24 24 11 = 211685 := w23GeometryArithmetic7045_85
private theorem ug_w23_7045_stage26 : pluckerUGFast 82 24 24 11 106 4 = (457668, 10729764) := w23GeometryArithmetic7045_86
private theorem other_w23_7045_stage26 : pluckerUGFast 82 24 24 11 106 12 = (346652, 10219625) := w23GeometryArithmetic7045_87
theorem w23_7045_stage26 : skewCheck 3350 3439 25000 12 ⟨60,82,24,24,11,4,133⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage26 rank_w23_7045_stage26 other_w23_7045_stage26 ug_w23_7045_stage26 (by decide +kernel)

private theorem stats_w23_7045_stage27 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w23_7045_stage27 : triRankFastB 66 90 26 26 11 = 293531 := w23GeometryArithmetic7045_88
private theorem ug_w23_7045_stage27 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := w23GeometryArithmetic7045_89
private theorem other_w23_7045_stage27 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := w23GeometryArithmetic7045_90
theorem w23_7045_stage27 : skewCheck 3350 3439 25000 15 ⟨66,90,26,26,11,4,138⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage27 rank_w23_7045_stage27 other_w23_7045_stage27 ug_w23_7045_stage27 (by decide +kernel)

private theorem stats_w23_7045_stage28 : triStatsFast 86 25 25 12 = (13559, 665028, 218218) := by decide +kernel
private theorem rank_w23_7045_stage28 : triRankFastB 63 86 25 25 12 = 253161 := w23GeometryArithmetic7045_91
private theorem ug_w23_7045_stage28 : pluckerUGFast 86 25 25 12 111 4 = (549288, 13420609) := w23GeometryArithmetic7045_92
private theorem other_w23_7045_stage28 : pluckerUGFast 86 25 25 12 111 14 = (395726, 12625822) := w23GeometryArithmetic7045_93
theorem w23_7045_stage28 : skewCheck 3350 3439 25000 14 ⟨63,86,25,25,12,4,143⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage28 rank_w23_7045_stage28 other_w23_7045_stage28 ug_w23_7045_stage28 (by decide +kernel)

private theorem stats_w23_7045_stage29 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w23_7045_stage29 : triRankFastB 63 86 25 25 11 = 250403 := w23GeometryArithmetic7045_82
private theorem ug_w23_7045_stage29 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w23GeometryArithmetic7045_83
private theorem other_w23_7045_stage29 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := w23GeometryArithmetic7045_94
theorem w23_7045_stage29 : skewCheck 3350 3439 25000 14 ⟨63,86,25,25,11,4,144⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage29 rank_w23_7045_stage29 other_w23_7045_stage29 ug_w23_7045_stage29 (by decide +kernel)

private theorem stats_w23_7045_stage30 : triStatsFast 82 23 23 10 = (11011, 512743, 161909) := by decide +kernel
private theorem rank_w23_7045_stage30 : triRankFastB 60 82 23 23 10 = 196834 := w23GeometryArithmetic7045_95
private theorem ug_w23_7045_stage30 : pluckerUGFast 82 23 23 10 105 4 = (421054, 9981669) := w23GeometryArithmetic7045_96
private theorem other_w23_7045_stage30 : pluckerUGFast 82 23 23 10 105 12 = (320701, 9521844) := w23GeometryArithmetic7045_97
theorem w23_7045_stage30 : skewCheck 3350 3439 25000 12 ⟨60,82,23,23,10,4,151⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage30 rank_w23_7045_stage30 other_w23_7045_stage30 ug_w23_7045_stage30 (by decide +kernel)

private theorem stats_w23_7045_stage31 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w23_7045_stage31 : triRankFastB 61 83 24 24 10 = 216039 := w23GeometryArithmetic7045_78
private theorem ug_w23_7045_stage31 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := w23GeometryArithmetic7045_79
private theorem other_w23_7045_stage31 : pluckerUGFast 83 24 24 10 107 13 = (340783, 10385901) := w23GeometryArithmetic7045_98
theorem w23_7045_stage31 : skewCheck 3350 3439 25000 13 ⟨61,83,24,24,10,4,154⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage31 rank_w23_7045_stage31 other_w23_7045_stage31 ug_w23_7045_stage31 (by decide +kernel)

private theorem stats_w23_7045_stage32 : triStatsFast 88 25 25 11 = (13770, 689190, 220476) := by decide +kernel
private theorem rank_w23_7045_stage32 : triRankFastB 64 88 25 25 11 = 259674 := w23GeometryArithmetic7045_65
private theorem ug_w23_7045_stage32 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := w23GeometryArithmetic7045_99
private theorem other_w23_7045_stage32 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := w23GeometryArithmetic7045_100
theorem w23_7045_stage32 : skewCheck 3350 3439 25000 15 ⟨64,88,25,25,11,4,158⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage32 rank_w23_7045_stage32 other_w23_7045_stage32 ug_w23_7045_stage32 (by decide +kernel)

private theorem stats_w23_7045_stage33 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w23_7045_stage33 : triRankFastB 63 86 25 25 11 = 250403 := w23GeometryArithmetic7045_82
private theorem ug_w23_7045_stage33 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := w23GeometryArithmetic7045_83
private theorem other_w23_7045_stage33 : pluckerUGFast 86 25 25 11 111 15 = (379975, 12380608) := w23GeometryArithmetic7045_101
theorem w23_7045_stage33 : skewCheck 3350 3439 25000 15 ⟨63,86,25,25,11,4,165⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage33 rank_w23_7045_stage33 other_w23_7045_stage33 ug_w23_7045_stage33 (by decide +kernel)

private theorem stats_w23_7045_stage34 : triStatsFast 78 23 23 10 = (10395, 463155, 152625) := by decide +kernel
private theorem rank_w23_7045_stage34 : triRankFastB 57 78 23 23 10 = 174888 := w23GeometryArithmetic7045_102
private theorem ug_w23_7045_stage34 : pluckerUGFast 78 23 23 10 101 3 = (393967, 8500426) := w23GeometryArithmetic7045_103
private theorem other_w23_7045_stage34 : pluckerUGFast 78 23 23 10 101 12 = (282213, 8023450) := w23GeometryArithmetic7045_104
theorem w23_7045_stage34 : skewCheck 3350 3439 25000 12 ⟨57,78,23,23,10,3,128⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage34 rank_w23_7045_stage34 other_w23_7045_stage34 ug_w23_7045_stage34 (by decide +kernel)

private theorem stats_w23_7045_stage35 : triStatsFast 84 24 24 10 = (12045, 575795, 183975) := by decide +kernel
private theorem rank_w23_7045_stage35 : triRankFastB 61 84 24 24 10 = 216040 := w23GeometryArithmetic7045_68
private theorem ug_w23_7045_stage35 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := w23GeometryArithmetic7045_105
private theorem other_w23_7045_stage35 : pluckerUGFast 84 24 24 10 108 14 = (340782, 10726725) := w23GeometryArithmetic7045_106
theorem w23_7045_stage35 : skewCheck 3350 3439 25000 14 ⟨61,84,24,24,10,4,176⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage35 rank_w23_7045_stage35 other_w23_7045_stage35 ug_w23_7045_stage35 (by decide +kernel)

private theorem stats_w23_7045_stage36 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w23_7045_stage36 : triRankFastB 61 83 24 24 10 = 216039 := w23GeometryArithmetic7045_78
private theorem ug_w23_7045_stage36 : pluckerUGFast 83 24 24 10 107 3 = (481904, 11023584) := w23GeometryArithmetic7045_107
private theorem other_w23_7045_stage36 : pluckerUGFast 83 24 24 10 107 14 = (330270, 10292037) := w23GeometryArithmetic7045_108
theorem w23_7045_stage36 : skewCheck 3350 3439 25000 14 ⟨61,83,24,24,10,3,136⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage36 rank_w23_7045_stage36 other_w23_7045_stage36 ug_w23_7045_stage36 (by decide +kernel)

private theorem stats_w23_7045_stage37 : triStatsFast 203 64 64 31 = (187136, 21889744, 7753056) := by decide +kernel
private theorem rank_w23_7045_stage37 : triRankFastB 149 203 64 64 31 = 8102121 := w23GeometryArithmetic7045_109
private theorem ug_w23_7045_stage37 : pluckerUGFast 203 64 64 31 267 55 = (9350027, 829129767) := w23GeometryArithmetic7045_110
private theorem other_w23_7045_stage37 : pluckerUGFast 203 64 64 31 267 9 = (18071884, 998249211) := w23GeometryArithmetic7045_111
theorem w23_7045_stage37 : skewCheck 3350 3439 25000 9 ⟨149,203,64,64,31,55,167⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage37 rank_w23_7045_stage37 other_w23_7045_stage37 ug_w23_7045_stage37 (by decide +kernel)

private theorem stats_w23_7045_stage38 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w23_7045_stage38 : triRankFastB 135 184 58 58 27 = 5483949 := w23GeometryArithmetic7045_112
private theorem ug_w23_7045_stage38 : pluckerUGFast 184 58 58 27 242 35 = (8017931, 562464922) := w23GeometryArithmetic7045_113
private theorem other_w23_7045_stage38 : pluckerUGFast 184 58 58 27 242 12 = (11385504, 608280737) := w23GeometryArithmetic7045_114
theorem w23_7045_stage38 : skewCheck 3350 3439 25000 12 ⟨135,184,58,58,27,35,143⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage38 rank_w23_7045_stage38 other_w23_7045_stage38 ug_w23_7045_stage38 (by decide +kernel)

private theorem stats_w23_7045_stage39 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem rank_w23_7045_stage39 : triRankFastB 138 188 59 59 28 = 5943739 := w23GeometryArithmetic7045_115
private theorem ug_w23_7045_stage39 : pluckerUGFast 188 59 59 28 247 31 = (9288911, 635733435) := w23GeometryArithmetic7045_116
private theorem other_w23_7045_stage39 : pluckerUGFast 188 59 59 28 247 17 = (11389038, 665081967) := w23GeometryArithmetic7045_117
theorem w23_7045_stage39 : skewCheck 3350 3439 25000 17 ⟨138,188,59,59,28,31,159⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage39 rank_w23_7045_stage39 other_w23_7045_stage39 ug_w23_7045_stage39 (by decide +kernel)

private theorem stats_w23_7045_stage40 : triStatsFast 214 69 69 33 = (227069, 28081076, 10134652) := by decide +kernel
private theorem rank_w23_7045_stage40 : triRankFastB 157 214 69 69 33 = 10307675 := w23GeometryArithmetic7045_118
private theorem ug_w23_7045_stage40 : pluckerUGFast 214 69 69 33 283 69 = (10103708, 1018974545) := w23GeometryArithmetic7045_119
private theorem other_w23_7045_stage40 : pluckerUGFast 214 69 69 33 283 4 = (25706056, 1351008512) := w23GeometryArithmetic7045_120
theorem w23_7045_stage40 : skewCheck 3350 3439 25000 4 ⟨157,214,69,69,33,69,139⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage40 rank_w23_7045_stage40 other_w23_7045_stage40 ug_w23_7045_stage40 (by decide +kernel)

private theorem stats_w23_7045_stage41 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w23_7045_stage41 : triRankFastB 136 185 58 58 28 = 5598378 := w23GeometryArithmetic7045_121
private theorem ug_w23_7045_stage41 : pluckerUGFast 185 58 58 28 243 34 = (8283981, 578057578) := w23GeometryArithmetic7045_122
private theorem other_w23_7045_stage41 : pluckerUGFast 185 58 58 28 243 12 = (11566517, 621557588) := w23GeometryArithmetic7045_123
theorem w23_7045_stage41 : skewCheck 3350 3439 25000 12 ⟨136,185,58,58,28,34,139⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage41 rank_w23_7045_stage41 other_w23_7045_stage41 ug_w23_7045_stage41 (by decide +kernel)

private theorem stats_w23_7045_stage42 : triStatsFast 173 54 54 26 = (115101, 11458944, 4020156) := by decide +kernel
private theorem rank_w23_7045_stage42 : triRankFastB 127 173 54 54 26 = 4260603 := w23GeometryArithmetic7045_124
private theorem ug_w23_7045_stage42 : pluckerUGFast 173 54 54 26 227 26 = (6915355, 424174574) := w23GeometryArithmetic7045_125
private theorem other_w23_7045_stage42 : pluckerUGFast 173 54 54 26 227 18 = (7838583, 436016355) := w23GeometryArithmetic7045_126
theorem w23_7045_stage42 : skewCheck 3350 3439 25000 18 ⟨127,173,54,54,26,26,161⟩ = true :=
  skewCheck_of_vals stats_w23_7045_stage42 rank_w23_7045_stage42 other_w23_7045_stage42 ug_w23_7045_stage42 (by decide +kernel)

theorem w23_7045_window_dimensions : windowCheck win704523 = true :=
  windowCheck_of_rows (W := win704523) (by decide) (by decide) (by decide) w23_7045_row0 w23_7045_row0 w23_7045_row0 w23_7045_row0 w23_7045_row4 w23_7045_row4 w23_7045_row6 w23_7045_row7 w23_7045_row8 w23_7045_row9 w23_7045_row10 w23_7045_row10

#print axioms w23_7045_window_dimensions

end Koala7000.MiddleBanks
