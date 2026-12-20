import ProximityPrize.SubmissionLower.W14LaterDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704642 : WindowCert :=
  { lo := 2101, hi := 2170
    ones := ![
    ⟨204,277,89,89,42,2,40384⟩,
    ⟨204,277,89,89,42,2,40384⟩,
    ⟨204,277,89,89,42,2,40384⟩,
    ⟨204,277,89,89,42,2,40384⟩,
    ⟨202,275,89,89,41,2,98925⟩,
    ⟨202,275,89,89,41,2,98925⟩,
    ⟨300,408,131,131,62,7,4231⟩,
    ⟨300,408,131,131,62,7,4231⟩,
    ⟨300,408,131,131,62,9,52249⟩,
    ⟨285,387,127,127,59,2,1230⟩]
    h0 := ⟨64,87,27,27,12,3,128⟩
    h1 := ⟨64,87,27,27,12,3,128⟩
    mI := 0
    skI := ⟨86,204,65,65,31,5,2⟩
    mT := 0
    skT := ⟨86,265,86,86,42,6,3⟩
    mU := 0
    skU := ⟨86,265,86,86,42,6,3⟩
  }

private theorem stats_w142_7045_row0 : triStatsFast 277 89 89 42 = (481944, 77115512, 27760886) := by decide +kernel
private theorem rank_w142_7045_row0 : triRankFastB 204 277 89 89 42 = 28553563 := w14LaterGeometryArithmetic7045_0
private theorem ug_w142_7045_row0 : pluckerUGFast 277 89 89 42 366 2 = (74405389, 4802235344) := w14LaterGeometryArithmetic7045_1
private theorem w142_7045_row0 : rowCheck 2101 2170 1 ⟨204,277,89,89,42,2,40384⟩ = true :=
  rowCheck_of_vals stats_w142_7045_row0 rank_w142_7045_row0 ug_w142_7045_row0 (by decide +kernel)

private theorem stats_w142_7045_row4 : triStatsFast 275 89 89 41 = (476427, 75752236, 27396859) := by decide +kernel
private theorem rank_w142_7045_row4 : triRankFastB 202 275 89 89 41 = 27816858 := w14LaterGeometryArithmetic7045_2
private theorem ug_w142_7045_row4 : pluckerUGFast 275 89 89 41 364 2 = (73069716, 4673766557) := w14LaterGeometryArithmetic7045_3
private theorem w142_7045_row4 : rowCheck 2101 2170 1 ⟨202,275,89,89,41,2,98925⟩ = true :=
  rowCheck_of_vals stats_w142_7045_row4 rank_w142_7045_row4 ug_w142_7045_row4 (by decide +kernel)

private theorem stats_w142_7045_row6 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w142_7045_row6 : triRankFastB 300 408 131 131 62 = 131516244 := w14LaterGeometryArithmetic7045_4
private theorem ug_w142_7045_row6 : pluckerUGFast 408 131 131 62 539 7 = (328712868, 32574332933) := w14LaterGeometryArithmetic7045_5
private theorem w142_7045_row6 : rowCheck 2101 2170 1 ⟨300,408,131,131,62,7,4231⟩ = true :=
  rowCheck_of_vals stats_w142_7045_row6 rank_w142_7045_row6 ug_w142_7045_row6 (by decide +kernel)

private theorem stats_w142_7045_row8 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w142_7045_row8 : triRankFastB 300 408 131 131 62 = 131516244 := w14LaterGeometryArithmetic7045_4
private theorem ug_w142_7045_row8 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := w14LaterGeometryArithmetic7045_6
private theorem w142_7045_row8 : rowCheck 2101 2170 1 ⟨300,408,131,131,62,9,52249⟩ = true :=
  rowCheck_of_vals stats_w142_7045_row8 rank_w142_7045_row8 ug_w142_7045_row8 (by decide +kernel)

private theorem stats_w142_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w142_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := w14LaterGeometryArithmetic7045_7
private theorem ug_w142_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := w14LaterGeometryArithmetic7045_8
private theorem w142_7045_row9 : rowCheck 2101 2170 1 ⟨285,387,127,127,59,2,1230⟩ = true :=
  rowCheck_of_vals stats_w142_7045_row9 rank_w142_7045_row9 ug_w142_7045_row9 (by decide +kernel)

private theorem stats_w142_7045_row10 : triStatsFast 87 27 27 12 = (15496, 775008, 267722) := by decide +kernel
private theorem rank_w142_7045_row10 : triRankFastB 64 87 27 27 12 = 292256 := w14LaterGeometryArithmetic7045_9
private theorem ug_w142_7045_row10 : pluckerUGFast 87 27 27 12 114 3 = (667735, 15584868) := w14LaterGeometryArithmetic7045_10
private theorem w142_7045_row10 : rowCheck 2101 2170 2 ⟨64,87,27,27,12,3,128⟩ = true :=
  rowCheck_of_vals stats_w142_7045_row10 rank_w142_7045_row10 ug_w142_7045_row10 (by decide +kernel)

private theorem stats_w142_7045_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w142_7045_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := w14LaterGeometryArithmetic7045_11
private theorem ug_w142_7045_stage0 : pluckerUGFast 204 65 65 31 269 61 = (8868952, 824518436) := w14LaterGeometryArithmetic7045_12
private theorem other_w142_7045_stage0 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := w14LaterGeometryArithmetic7045_13
theorem w142_7045_stage0 : skewCheck 2101 2170 25000 4 ⟨150,204,65,65,31,61,137⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage0 rank_w142_7045_stage0 other_w142_7045_stage0 ug_w142_7045_stage0 (by decide +kernel)

private theorem stats_w142_7045_stage1 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w142_7045_stage1 : triRankFastB 135 184 58 58 27 = 5483949 := w14LaterGeometryArithmetic7045_14
private theorem ug_w142_7045_stage1 : pluckerUGFast 184 58 58 27 242 38 = (7662797, 553406675) := w14LaterGeometryArithmetic7045_15
private theorem other_w142_7045_stage1 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := w14LaterGeometryArithmetic7045_16
theorem w142_7045_stage1 : skewCheck 2101 2170 25000 8 ⟨135,184,58,58,27,38,135⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage1 rank_w142_7045_stage1 other_w142_7045_stage1 ug_w142_7045_stage1 (by decide +kernel)

private theorem stats_w142_7045_stage2 : triStatsFast 180 56 56 26 = (128061, 13259475, 4631535) := by decide +kernel
private theorem rank_w142_7045_stage2 : triRankFastB 132 180 56 56 26 = 4921590 := w14LaterGeometryArithmetic7045_17
private theorem ug_w142_7045_stage2 : pluckerUGFast 180 56 56 26 236 25 = (8252543, 514938866) := w14LaterGeometryArithmetic7045_18
private theorem other_w142_7045_stage2 : pluckerUGFast 180 56 56 26 236 12 = (10148243, 534537144) := w14LaterGeometryArithmetic7045_19
theorem w142_7045_stage2 : skewCheck 2101 2170 25000 12 ⟨132,180,56,56,26,25,128⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage2 rank_w142_7045_stage2 other_w142_7045_stage2 ug_w142_7045_stage2 (by decide +kernel)

private theorem stats_w142_7045_stage3 : triStatsFast 173 54 54 25 = (114660, 11414845, 3996785) := by decide +kernel
private theorem rank_w142_7045_stage3 : triRankFastB 127 173 54 54 25 = 4244395 := w14LaterGeometryArithmetic7045_20
private theorem ug_w142_7045_stage3 : pluckerUGFast 173 54 54 25 227 25 = (6997849, 424310485) := w14LaterGeometryArithmetic7045_21
private theorem other_w142_7045_stage3 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := w14LaterGeometryArithmetic7045_22
theorem w142_7045_stage3 : skewCheck 2101 2170 25000 15 ⟨127,173,54,54,25,25,155⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage3 rank_w142_7045_stage3 other_w142_7045_stage3 ug_w142_7045_stage3 (by decide +kernel)

private theorem stats_w142_7045_stage4 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem rank_w142_7045_stage4 : triRankFastB 134 183 56 56 25 = 5068101 := w14LaterGeometryArithmetic7045_23
private theorem ug_w142_7045_stage4 : pluckerUGFast 183 56 56 25 239 25 = (8560572, 542162550) := w14LaterGeometryArithmetic7045_24
private theorem other_w142_7045_stage4 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := w14LaterGeometryArithmetic7045_25
theorem w142_7045_stage4 : skewCheck 2101 2170 25000 20 ⟨134,183,56,56,25,25,181⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage4 rank_w142_7045_stage4 other_w142_7045_stage4 ug_w142_7045_stage4 (by decide +kernel)

private theorem stats_w142_7045_stage5 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem rank_w142_7045_stage5 : triRankFastB 131 179 54 54 21 = 4380029 := w14LaterGeometryArithmetic7045_26
private theorem ug_w142_7045_stage5 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := w14LaterGeometryArithmetic7045_27
private theorem other_w142_7045_stage5 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := w14LaterGeometryArithmetic7045_28
theorem w142_7045_stage5 : skewCheck 2101 2170 25000 21 ⟨131,179,54,54,21,22,199⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage5 rank_w142_7045_stage5 other_w142_7045_stage5 ug_w142_7045_stage5 (by decide +kernel)

private theorem stats_w142_7045_stage6 : triStatsFast 164 50 50 20 = (91140, 8574755, 2898350) := by decide +kernel
private theorem rank_w142_7045_stage6 : triRankFastB 120 164 50 50 20 = 3189966 := w14LaterGeometryArithmetic7045_29
private theorem ug_w142_7045_stage6 : pluckerUGFast 164 50 50 20 214 15 = (6104661, 314346905) := w14LaterGeometryArithmetic7045_30
private theorem other_w142_7045_stage6 : pluckerUGFast 164 50 50 20 214 20 = (5613470, 309560386) := w14LaterGeometryArithmetic7045_31
theorem w142_7045_stage6 : skewCheck 2101 2170 25000 20 ⟨120,164,50,50,20,15,158⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage6 rank_w142_7045_stage6 other_w142_7045_stage6 ug_w142_7045_stage6 (by decide +kernel)

private theorem stats_w142_7045_stage7 : triStatsFast 153 47 47 19 = (75690, 6649700, 2264320) := by decide +kernel
private theorem rank_w142_7045_stage7 : triRankFastB 112 153 47 47 19 = 2471961 := w14LaterGeometryArithmetic7045_32
private theorem ug_w142_7045_stage7 : pluckerUGFast 153 47 47 19 200 14 = (4732334, 227121769) := w14LaterGeometryArithmetic7045_33
private theorem other_w142_7045_stage7 : pluckerUGFast 153 47 47 19 200 19 = (4324726, 223364588) := w14LaterGeometryArithmetic7045_34
theorem w142_7045_stage7 : skewCheck 2101 2170 25000 19 ⟨112,153,47,47,19,14,164⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage7 rank_w142_7045_stage7 other_w142_7045_stage7 ug_w142_7045_stage7 (by decide +kernel)

private theorem stats_w142_7045_stage8 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w142_7045_stage8 : triRankFastB 109 149 45 45 18 = 2161039 := w14LaterGeometryArithmetic7045_35
private theorem ug_w142_7045_stage8 : pluckerUGFast 149 45 45 18 194 11 = (4349174, 195309869) := w14LaterGeometryArithmetic7045_36
private theorem other_w142_7045_stage8 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := w14LaterGeometryArithmetic7045_37
theorem w142_7045_stage8 : skewCheck 2101 2170 25000 18 ⟨109,149,45,45,18,11,143⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage8 rank_w142_7045_stage8 other_w142_7045_stage8 ug_w142_7045_stage8 (by decide +kernel)

private theorem stats_w142_7045_stage9 : triStatsFast 135 41 41 16 = (51051, 3951480, 1325235) := by decide +kernel
private theorem rank_w142_7045_stage9 : triRankFastB 99 135 41 41 16 = 1482141 := w14LaterGeometryArithmetic7045_38
private theorem ug_w142_7045_stage9 : pluckerUGFast 135 41 41 16 176 11 = (2901698, 120410265) := w14LaterGeometryArithmetic7045_39
private theorem other_w142_7045_stage9 : pluckerUGFast 135 41 41 16 176 16 = (2616844, 118274984) := w14LaterGeometryArithmetic7045_40
theorem w142_7045_stage9 : skewCheck 2101 2170 25000 16 ⟨99,135,41,41,16,11,167⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage9 rank_w142_7045_stage9 other_w142_7045_stage9 ug_w142_7045_stage9 (by decide +kernel)

private theorem stats_w142_7045_stage10 : triStatsFast 132 40 40 16 = (48025, 3633750, 1220192) := by decide +kernel
private theorem rank_w142_7045_stage10 : triRankFastB 97 132 40 40 16 = 1370468 := w14LaterGeometryArithmetic7045_41
private theorem ug_w142_7045_stage10 : pluckerUGFast 132 40 40 16 172 10 = (2715223, 108643556) := w14LaterGeometryArithmetic7045_42
private theorem other_w142_7045_stage10 : pluckerUGFast 132 40 40 16 172 16 = (2389699, 106287747) := w14LaterGeometryArithmetic7045_43
theorem w142_7045_stage10 : skewCheck 2101 2170 25000 16 ⟨97,132,40,40,16,10,161⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage10 rank_w142_7045_stage10 other_w142_7045_stage10 ug_w142_7045_stage10 (by decide +kernel)

private theorem stats_w142_7045_stage11 : triStatsFast 130 39 39 16 = (45492, 3385856, 1130704) := by decide +kernel
private theorem rank_w142_7045_stage11 : triRankFastB 95 130 39 39 16 = 1264246 := w14LaterGeometryArithmetic7045_44
private theorem ug_w142_7045_stage11 : pluckerUGFast 130 39 39 16 169 8 = (2646747, 100623527) := w14LaterGeometryArithmetic7045_45
private theorem other_w142_7045_stage11 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := w14LaterGeometryArithmetic7045_46
theorem w142_7045_stage11 : skewCheck 2101 2170 25000 16 ⟨95,130,39,39,16,8,141⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage11 rank_w142_7045_stage11 other_w142_7045_stage11 ug_w142_7045_stage11 (by decide +kernel)

private theorem stats_w142_7045_stage12 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem rank_w142_7045_stage12 : triRankFastB 93 127 38 38 15 = 1142870 := w14LaterGeometryArithmetic7045_47
private theorem ug_w142_7045_stage12 : pluckerUGFast 127 38 38 15 165 11 = (2204577, 87531792) := w14LaterGeometryArithmetic7045_48
private theorem other_w142_7045_stage12 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := w14LaterGeometryArithmetic7045_49
theorem w142_7045_stage12 : skewCheck 2101 2170 25000 15 ⟨93,127,38,38,15,11,199⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage12 rank_w142_7045_stage12 other_w142_7045_stage12 ug_w142_7045_stage12 (by decide +kernel)

private theorem stats_w142_7045_stage13 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem rank_w142_7045_stage13 : triRankFastB 94 128 40 40 19 = 1317771 := w14LaterGeometryArithmetic7045_50
private theorem ug_w142_7045_stage13 : pluckerUGFast 128 40 40 19 168 8 = (2746595, 101990067) := w14LaterGeometryArithmetic7045_51
private theorem other_w142_7045_stage13 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := w14LaterGeometryArithmetic7045_52
theorem w142_7045_stage13 : skewCheck 2101 2170 25000 19 ⟨94,128,40,40,19,8,160⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage13 rank_w142_7045_stage13 other_w142_7045_stage13 ug_w142_7045_stage13 (by decide +kernel)

private theorem stats_w142_7045_stage14 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem rank_w142_7045_stage14 : triRankFastB 89 121 37 37 17 = 1024395 := w14LaterGeometryArithmetic7045_53
private theorem ug_w142_7045_stage14 : pluckerUGFast 121 37 37 17 158 6 = (2209768, 75149793) := w14LaterGeometryArithmetic7045_54
private theorem other_w142_7045_stage14 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := w14LaterGeometryArithmetic7045_55
theorem w142_7045_stage14 : skewCheck 2101 2170 25000 17 ⟨89,121,37,37,17,6,139⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage14 rank_w142_7045_stage14 other_w142_7045_stage14 ug_w142_7045_stage14 (by decide +kernel)

private theorem stats_w142_7045_stage15 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w142_7045_stage15 : triRankFastB 85 116 35 35 15 = 834270 := w14LaterGeometryArithmetic7045_56
private theorem ug_w142_7045_stage15 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := w14LaterGeometryArithmetic7045_57
private theorem other_w142_7045_stage15 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := w14LaterGeometryArithmetic7045_58
theorem w142_7045_stage15 : skewCheck 2101 2170 25000 15 ⟨85,116,35,35,15,6,144⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage15 rank_w142_7045_stage15 other_w142_7045_stage15 ug_w142_7045_stage15 (by decide +kernel)

private theorem stats_w142_7045_stage16 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w142_7045_stage16 : triRankFastB 82 112 34 34 15 = 738150 := w14LaterGeometryArithmetic7045_59
private theorem ug_w142_7045_stage16 : pluckerUGFast 112 34 34 15 146 6 = (1584264, 50649198) := w14LaterGeometryArithmetic7045_60
private theorem other_w142_7045_stage16 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := w14LaterGeometryArithmetic7045_61
theorem w142_7045_stage16 : skewCheck 2101 2170 25000 15 ⟨82,112,34,34,15,6,160⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage16 rank_w142_7045_stage16 other_w142_7045_stage16 ug_w142_7045_stage16 (by decide +kernel)

private theorem stats_w142_7045_stage17 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem rank_w142_7045_stage17 : triRankFastB 84 115 35 35 17 = 825920 := w14LaterGeometryArithmetic7045_62
private theorem ug_w142_7045_stage17 : pluckerUGFast 115 35 35 17 150 5 = (1848071, 58709470) := w14LaterGeometryArithmetic7045_63
private theorem other_w142_7045_stage17 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := w14LaterGeometryArithmetic7045_64
theorem w142_7045_stage17 : skewCheck 2101 2170 25000 17 ⟨84,115,35,35,17,5,147⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage17 rank_w142_7045_stage17 other_w142_7045_stage17 ug_w142_7045_stage17 (by decide +kernel)

private theorem stats_w142_7045_stage18 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem rank_w142_7045_stage18 : triRankFastB 80 109 33 33 15 = 668974 := w14LaterGeometryArithmetic7045_65
private theorem ug_w142_7045_stage18 : pluckerUGFast 109 33 33 15 142 5 = (1465296, 44573955) := w14LaterGeometryArithmetic7045_66
private theorem other_w142_7045_stage18 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := w14LaterGeometryArithmetic7045_67
theorem w142_7045_stage18 : skewCheck 2101 2170 25000 15 ⟨80,109,33,33,15,5,154⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage18 rank_w142_7045_stage18 other_w142_7045_stage18 ug_w142_7045_stage18 (by decide +kernel)

private theorem stats_w142_7045_stage19 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w142_7045_stage19 : triRankFastB 77 105 32 32 14 = 580040 := w14LaterGeometryArithmetic7045_68
private theorem ug_w142_7045_stage19 : pluckerUGFast 105 32 32 14 137 5 = (1267074, 37299830) := w14LaterGeometryArithmetic7045_69
private theorem other_w142_7045_stage19 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := w14LaterGeometryArithmetic7045_70
theorem w142_7045_stage19 : skewCheck 2101 2170 25000 14 ⟨77,105,32,32,14,5,164⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage19 rank_w142_7045_stage19 other_w142_7045_stage19 ug_w142_7045_stage19 (by decide +kernel)

private theorem stats_w142_7045_stage20 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem rank_w142_7045_stage20 : triRankFastB 76 104 31 31 14 = 538946 := w14LaterGeometryArithmetic7045_71
private theorem ug_w142_7045_stage20 : pluckerUGFast 104 31 31 14 135 5 = (1178199, 34611192) := w14LaterGeometryArithmetic7045_72
private theorem other_w142_7045_stage20 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := w14LaterGeometryArithmetic7045_73
theorem w142_7045_stage20 : skewCheck 2101 2170 25000 14 ⟨76,104,31,31,14,5,182⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage20 rank_w142_7045_stage20 other_w142_7045_stage20 ug_w142_7045_stage20 (by decide +kernel)

private theorem stats_w142_7045_stage21 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w142_7045_stage21 : triRankFastB 74 101 30 30 13 = 478236 := w14LaterGeometryArithmetic7045_74
private theorem ug_w142_7045_stage21 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := w14LaterGeometryArithmetic7045_75
private theorem other_w142_7045_stage21 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := w14LaterGeometryArithmetic7045_76
theorem w142_7045_stage21 : skewCheck 2101 2170 25000 13 ⟨74,101,30,30,13,5,196⟩ = true :=
  skewCheck_of_vals stats_w142_7045_stage21 rank_w142_7045_stage21 other_w142_7045_stage21 ug_w142_7045_stage21 (by decide +kernel)

theorem w142_7045_window_dimensions : windowCheck win704642 = true :=
  windowCheck_of_rows (W := win704642) (by decide) (by decide) (by decide) w142_7045_row0 w142_7045_row0 w142_7045_row0 w142_7045_row0 w142_7045_row4 w142_7045_row4 w142_7045_row6 w142_7045_row6 w142_7045_row8 w142_7045_row9 w142_7045_row10 w142_7045_row10

#print axioms w142_7045_window_dimensions

end Koala7000.MiddleBanks
