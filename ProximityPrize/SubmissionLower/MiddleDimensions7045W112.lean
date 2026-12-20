import ProximityPrize.SubmissionLower.MiddleSharedDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704612 : WindowCert :=
  { lo := 1261, hi := 1357
    ones := ![
    ⟨204,277,89,89,42,3,8790⟩,
    ⟨204,277,89,89,42,3,8790⟩,
    ⟨204,277,89,89,42,3,8790⟩,
    ⟨204,277,89,89,42,3,8790⟩,
    ⟨204,277,89,89,42,3,8790⟩,
    ⟨204,277,89,89,42,3,8790⟩,
    ⟨300,408,131,131,62,9,1466⟩,
    ⟨299,407,132,132,62,9,1419⟩,
    ⟨300,408,132,132,62,10,1662⟩,
    ⟨285,387,126,126,59,2,681⟩]
    h0 := ⟨86,117,37,37,17,5,203⟩
    h1 := ⟨86,117,37,37,17,5,203⟩
    mI := 0
    skI := ⟨86,199,63,63,30,5,3⟩
    mT := 0
    skT := ⟨86,265,86,86,42,6,3⟩
    mU := 0
    skU := ⟨86,265,86,86,42,6,3⟩
  }

private theorem stats_w112_7045_row0 : triStatsFast 277 89 89 42 = (481944, 77115512, 27760886) := by decide +kernel
private theorem rank_w112_7045_row0 : triRankFastB 204 277 89 89 42 = 28553563 := commonGeometryArithmetic7045_49
private theorem ug_w112_7045_row0 : pluckerUGFast 277 89 89 42 366 3 = (73137565, 4799644502) := commonGeometryArithmetic7045_50
private theorem w112_7045_row0 : rowCheck 1261 1357 1 ⟨204,277,89,89,42,3,8790⟩ = true :=
  rowCheck_of_vals stats_w112_7045_row0 rank_w112_7045_row0 ug_w112_7045_row0 (by decide +kernel)

private theorem stats_w112_7045_row6 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w112_7045_row6 : triRankFastB 300 408 131 131 62 = 131516244 := commonGeometryArithmetic7045_30
private theorem ug_w112_7045_row6 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := commonGeometryArithmetic7045_31
private theorem w112_7045_row6 : rowCheck 1261 1357 1 ⟨300,408,131,131,62,9,1466⟩ = true :=
  rowCheck_of_vals stats_w112_7045_row6 rank_w112_7045_row6 ug_w112_7045_row6 (by decide +kernel)

private theorem stats_w112_7045_row7 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w112_7045_row7 : triRankFastB 299 407 132 132 62 = 131972697 := commonGeometryArithmetic7045_2
private theorem ug_w112_7045_row7 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := commonGeometryArithmetic7045_3
private theorem w112_7045_row7 : rowCheck 1261 1357 1 ⟨299,407,132,132,62,9,1419⟩ = true :=
  rowCheck_of_vals stats_w112_7045_row7 rank_w112_7045_row7 ug_w112_7045_row7 (by decide +kernel)

private theorem stats_w112_7045_row8 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w112_7045_row8 : triRankFastB 300 408 132 132 62 = 133019379 := commonGeometryArithmetic7045_4
private theorem ug_w112_7045_row8 : pluckerUGFast 408 132 132 62 540 10 = (322634677, 32885128200) := commonGeometryArithmetic7045_51
private theorem w112_7045_row8 : rowCheck 1261 1357 1 ⟨300,408,132,132,62,10,1662⟩ = true :=
  rowCheck_of_vals stats_w112_7045_row8 rank_w112_7045_row8 ug_w112_7045_row8 (by decide +kernel)

private theorem stats_w112_7045_row9 : triStatsFast 387 126 126 59 = (1326000, 296952260, 108162770) := by decide +kernel
private theorem rank_w112_7045_row9 : triRankFastB 285 387 126 126 59 = 109342746 := commonGeometryArithmetic7045_32
private theorem ug_w112_7045_row9 : pluckerUGFast 387 126 126 59 513 2 = (289347805, 25652792174) := commonGeometryArithmetic7045_33
private theorem w112_7045_row9 : rowCheck 1261 1357 1 ⟨285,387,126,126,59,2,681⟩ = true :=
  rowCheck_of_vals stats_w112_7045_row9 rank_w112_7045_row9 ug_w112_7045_row9 (by decide +kernel)

private theorem stats_w112_7045_row10 : triStatsFast 117 37 37 17 = (37611, 2536128, 895047) := by decide +kernel
private theorem rank_w112_7045_row10 : triRankFastB 86 117 37 37 17 = 945564 := commonGeometryArithmetic7045_52
private theorem ug_w112_7045_row10 : pluckerUGFast 117 37 37 17 154 5 = (2112877, 67379148) := commonGeometryArithmetic7045_53
private theorem w112_7045_row10 : rowCheck 1261 1357 2 ⟨86,117,37,37,17,5,203⟩ = true :=
  rowCheck_of_vals stats_w112_7045_row10 rank_w112_7045_row10 ug_w112_7045_row10 (by decide +kernel)

private theorem stats_w112_7045_stage0 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w112_7045_stage0 : triRankFastB 146 199 63 63 29 = 7497069 := commonGeometryArithmetic7045_54
private theorem ug_w112_7045_stage0 : pluckerUGFast 199 63 63 29 262 50 = (9205210, 774741803) := commonGeometryArithmetic7045_55
private theorem other_w112_7045_stage0 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := commonGeometryArithmetic7045_56
theorem w112_7045_stage0 : skewCheck 1261 1357 25000 9 ⟨146,199,63,63,29,50,203⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage0 rank_w112_7045_stage0 other_w112_7045_stage0 ug_w112_7045_stage0 (by decide +kernel)

private theorem stats_w112_7045_stage1 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w112_7045_stage1 : triRankFastB 146 199 63 63 30 = 7525391 := commonGeometryArithmetic7045_10
private theorem ug_w112_7045_stage1 : pluckerUGFast 199 63 63 30 262 40 = (10682568, 825282844) := commonGeometryArithmetic7045_57
private theorem other_w112_7045_stage1 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := commonGeometryArithmetic7045_58
theorem w112_7045_stage1 : skewCheck 1261 1357 25000 14 ⟨146,199,63,63,30,40,203⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage1 rank_w112_7045_stage1 other_w112_7045_stage1 ug_w112_7045_stage1 (by decide +kernel)

private theorem stats_w112_7045_stage2 : triStatsFast 190 60 60 27 = (153272, 16783046, 5925290) := by decide +kernel
private theorem rank_w112_7045_stage2 : triRankFastB 140 190 60 60 27 = 6269179 := commonGeometryArithmetic7045_59
private theorem ug_w112_7045_stage2 : pluckerUGFast 190 60 60 27 250 29 = (10046806, 677754858) := commonGeometryArithmetic7045_60
private theorem other_w112_7045_stage2 : pluckerUGFast 190 60 60 27 250 18 = (11775418, 701129810) := commonGeometryArithmetic7045_61
theorem w112_7045_stage2 : skewCheck 1261 1357 25000 18 ⟨140,190,60,60,27,29,205⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage2 rank_w112_7045_stage2 other_w112_7045_stage2 ug_w112_7045_stage2 (by decide +kernel)

private theorem stats_w112_7045_stage3 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem rank_w112_7045_stage3 : triRankFastB 139 189 60 60 28 = 6196489 := commonGeometryArithmetic7045_40
private theorem ug_w112_7045_stage3 : pluckerUGFast 189 60 60 28 249 25 = (10538419, 678112142) := commonGeometryArithmetic7045_62
private theorem other_w112_7045_stage3 : pluckerUGFast 189 60 60 28 249 21 = (11167880, 686444721) := commonGeometryArithmetic7045_63
theorem w112_7045_stage3 : skewCheck 1261 1357 25000 21 ⟨139,189,60,60,28,25,203⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage3 rank_w112_7045_stage3 other_w112_7045_stage3 ug_w112_7045_stage3 (by decide +kernel)

private theorem stats_w112_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w112_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := commonGeometryArithmetic7045_64
private theorem ug_w112_7045_stage4 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := commonGeometryArithmetic7045_65
private theorem other_w112_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := commonGeometryArithmetic7045_66
theorem w112_7045_stage4 : skewCheck 1261 1357 25000 21 ⟨135,184,57,57,26,22,206⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage4 rank_w112_7045_stage4 other_w112_7045_stage4 ug_w112_7045_stage4 (by decide +kernel)

private theorem stats_w112_7045_stage5 : triStatsFast 183 57 57 24 = (132175, 13914500, 4822775) := by decide +kernel
private theorem rank_w112_7045_stage5 : triRankFastB 134 183 57 57 24 = 5146020 := commonGeometryArithmetic7045_67
private theorem ug_w112_7045_stage5 : pluckerUGFast 183 57 57 24 240 18 = (9682043, 562057267) := commonGeometryArithmetic7045_68
private theorem other_w112_7045_stage5 : pluckerUGFast 183 57 57 24 240 24 = (8849751, 552210099) := commonGeometryArithmetic7045_69
theorem w112_7045_stage5 : skewCheck 1261 1357 25000 24 ⟨134,183,57,57,24,18,208⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage5 rank_w112_7045_stage5 other_w112_7045_stage5 ug_w112_7045_stage5 (by decide +kernel)

private theorem stats_w112_7045_stage6 : triStatsFast 162 50 50 24 = (93150, 8671500, 3011700) := by decide +kernel
private theorem rank_w112_7045_stage6 : triRankFastB 119 162 50 50 24 = 3241634 := commonGeometryArithmetic7045_70
private theorem ug_w112_7045_stage6 : pluckerUGFast 162 50 50 24 212 10 = (6750887, 316615591) := commonGeometryArithmetic7045_71
private theorem other_w112_7045_stage6 : pluckerUGFast 162 50 50 24 212 26 = (5105036, 299860231) := commonGeometryArithmetic7045_72
theorem w112_7045_stage6 : skewCheck 1261 1357 25000 26 ⟨119,162,50,50,24,10,215⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage6 rank_w112_7045_stage6 other_w112_7045_stage6 ug_w112_7045_stage6 (by decide +kernel)

private theorem stats_w112_7045_stage7 : triStatsFast 159 50 50 23 = (90720, 8308216, 2924732) := by decide +kernel
private theorem rank_w112_7045_stage7 : triRankFastB 117 159 50 50 23 = 3101631 := commonGeometryArithmetic7045_25
private theorem ug_w112_7045_stage7 : pluckerUGFast 159 50 50 23 209 8 = (6722054, 297552812) := commonGeometryArithmetic7045_73
private theorem other_w112_7045_stage7 : pluckerUGFast 159 50 50 23 209 28 = (4679046, 276875865) := commonGeometryArithmetic7045_27
theorem w112_7045_stage7 : skewCheck 1261 1357 25000 28 ⟨117,159,50,50,23,8,206⟩ = true :=
  skewCheck_of_vals stats_w112_7045_stage7 rank_w112_7045_stage7 other_w112_7045_stage7 ug_w112_7045_stage7 (by decide +kernel)

theorem w112_7045_window_dimensions : windowCheck win704612 = true :=
  windowCheck_of_rows (W := win704612) (by decide) (by decide) (by decide) w112_7045_row0 w112_7045_row0 w112_7045_row0 w112_7045_row0 w112_7045_row0 w112_7045_row0 w112_7045_row6 w112_7045_row7 w112_7045_row8 w112_7045_row9 w112_7045_row10 w112_7045_row10

#print axioms w112_7045_window_dimensions

end Koala7000.MiddleBanks
