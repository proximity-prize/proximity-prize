import ProximityPrize.SubmissionLower.MiddleSharedDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704613 : WindowCert :=
  { lo := 1358, hi := 1418
    ones := ![
    ⟨204,277,89,89,42,3,13658⟩,
    ⟨204,277,89,89,42,3,13658⟩,
    ⟨204,277,89,89,42,3,13658⟩,
    ⟨204,277,89,89,42,3,13658⟩,
    ⟨204,277,89,89,42,3,13658⟩,
    ⟨204,277,89,89,42,3,13658⟩,
    ⟨300,408,131,131,62,9,1650⟩,
    ⟨299,407,132,132,62,9,1594⟩,
    ⟨300,408,132,132,62,10,1907⟩,
    ⟨285,387,126,126,59,2,718⟩]
    h0 := ⟨86,117,37,37,17,5,183⟩
    h1 := ⟨86,117,37,37,17,5,183⟩
    mI := 0
    skI := ⟨86,199,63,63,30,5,3⟩
    mT := 0
    skT := ⟨86,265,86,86,42,6,3⟩
    mU := 0
    skU := ⟨86,265,86,86,42,6,3⟩
  }

private theorem stats_w113_7045_row0 : triStatsFast 277 89 89 42 = (481944, 77115512, 27760886) := by decide +kernel
private theorem rank_w113_7045_row0 : triRankFastB 204 277 89 89 42 = 28553563 := commonGeometryArithmetic7045_49
private theorem ug_w113_7045_row0 : pluckerUGFast 277 89 89 42 366 3 = (73137565, 4799644502) := commonGeometryArithmetic7045_50
private theorem w113_7045_row0 : rowCheck 1358 1418 1 ⟨204,277,89,89,42,3,13658⟩ = true :=
  rowCheck_of_vals stats_w113_7045_row0 rank_w113_7045_row0 ug_w113_7045_row0 (by decide +kernel)

private theorem stats_w113_7045_row6 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w113_7045_row6 : triRankFastB 300 408 131 131 62 = 131516244 := commonGeometryArithmetic7045_30
private theorem ug_w113_7045_row6 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := commonGeometryArithmetic7045_31
private theorem w113_7045_row6 : rowCheck 1358 1418 1 ⟨300,408,131,131,62,9,1650⟩ = true :=
  rowCheck_of_vals stats_w113_7045_row6 rank_w113_7045_row6 ug_w113_7045_row6 (by decide +kernel)

private theorem stats_w113_7045_row7 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w113_7045_row7 : triRankFastB 299 407 132 132 62 = 131972697 := commonGeometryArithmetic7045_2
private theorem ug_w113_7045_row7 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := commonGeometryArithmetic7045_3
private theorem w113_7045_row7 : rowCheck 1358 1418 1 ⟨299,407,132,132,62,9,1594⟩ = true :=
  rowCheck_of_vals stats_w113_7045_row7 rank_w113_7045_row7 ug_w113_7045_row7 (by decide +kernel)

private theorem stats_w113_7045_row8 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w113_7045_row8 : triRankFastB 300 408 132 132 62 = 133019379 := commonGeometryArithmetic7045_4
private theorem ug_w113_7045_row8 : pluckerUGFast 408 132 132 62 540 10 = (322634677, 32885128200) := commonGeometryArithmetic7045_51
private theorem w113_7045_row8 : rowCheck 1358 1418 1 ⟨300,408,132,132,62,10,1907⟩ = true :=
  rowCheck_of_vals stats_w113_7045_row8 rank_w113_7045_row8 ug_w113_7045_row8 (by decide +kernel)

private theorem stats_w113_7045_row9 : triStatsFast 387 126 126 59 = (1326000, 296952260, 108162770) := by decide +kernel
private theorem rank_w113_7045_row9 : triRankFastB 285 387 126 126 59 = 109342746 := commonGeometryArithmetic7045_32
private theorem ug_w113_7045_row9 : pluckerUGFast 387 126 126 59 513 2 = (289347805, 25652792174) := commonGeometryArithmetic7045_33
private theorem w113_7045_row9 : rowCheck 1358 1418 1 ⟨285,387,126,126,59,2,718⟩ = true :=
  rowCheck_of_vals stats_w113_7045_row9 rank_w113_7045_row9 ug_w113_7045_row9 (by decide +kernel)

private theorem stats_w113_7045_row10 : triStatsFast 117 37 37 17 = (37611, 2536128, 895047) := by decide +kernel
private theorem rank_w113_7045_row10 : triRankFastB 86 117 37 37 17 = 945564 := commonGeometryArithmetic7045_52
private theorem ug_w113_7045_row10 : pluckerUGFast 117 37 37 17 154 5 = (2112877, 67379148) := commonGeometryArithmetic7045_53
private theorem w113_7045_row10 : rowCheck 1358 1418 2 ⟨86,117,37,37,17,5,183⟩ = true :=
  rowCheck_of_vals stats_w113_7045_row10 rank_w113_7045_row10 ug_w113_7045_row10 (by decide +kernel)

private theorem stats_w113_7045_stage0 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w113_7045_stage0 : triRankFastB 146 199 63 63 29 = 7497069 := commonGeometryArithmetic7045_54
private theorem ug_w113_7045_stage0 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := commonGeometryArithmetic7045_74
private theorem other_w113_7045_stage0 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := commonGeometryArithmetic7045_56
theorem w113_7045_stage0 : skewCheck 1358 1418 25000 9 ⟨146,199,63,63,29,46,183⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage0 rank_w113_7045_stage0 other_w113_7045_stage0 ug_w113_7045_stage0 (by decide +kernel)

private theorem stats_w113_7045_stage1 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w113_7045_stage1 : triRankFastB 146 199 63 63 30 = 7525391 := commonGeometryArithmetic7045_10
private theorem ug_w113_7045_stage1 : pluckerUGFast 199 63 63 30 262 37 = (11136937, 837348373) := commonGeometryArithmetic7045_75
private theorem other_w113_7045_stage1 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := commonGeometryArithmetic7045_58
theorem w113_7045_stage1 : skewCheck 1358 1418 25000 14 ⟨146,199,63,63,30,37,183⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage1 rank_w113_7045_stage1 other_w113_7045_stage1 ug_w113_7045_stage1 (by decide +kernel)

private theorem stats_w113_7045_stage2 : triStatsFast 189 59 59 28 = (148944, 16200096, 5683362) := by decide +kernel
private theorem rank_w113_7045_stage2 : triRankFastB 139 189 59 59 28 = 6045355 := commonGeometryArithmetic7045_76
private theorem ug_w113_7045_stage2 : pluckerUGFast 189 59 59 28 248 26 = (10107570, 659770873) := commonGeometryArithmetic7045_77
private theorem other_w113_7045_stage2 : pluckerUGFast 189 59 59 28 248 18 = (11358012, 675464446) := commonGeometryArithmetic7045_78
theorem w113_7045_stage2 : skewCheck 1358 1418 25000 18 ⟨139,189,59,59,28,26,183⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage2 rank_w113_7045_stage2 other_w113_7045_stage2 ug_w113_7045_stage2 (by decide +kernel)

private theorem stats_w113_7045_stage3 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem rank_w113_7045_stage3 : triRankFastB 139 189 60 60 28 = 6196489 := commonGeometryArithmetic7045_40
private theorem ug_w113_7045_stage3 : pluckerUGFast 189 60 60 28 249 23 = (10846295, 682413166) := commonGeometryArithmetic7045_41
private theorem other_w113_7045_stage3 : pluckerUGFast 189 60 60 28 249 21 = (11167880, 686444721) := commonGeometryArithmetic7045_63
theorem w113_7045_stage3 : skewCheck 1358 1418 25000 21 ⟨139,189,60,60,28,23,183⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage3 rank_w113_7045_stage3 other_w113_7045_stage3 ug_w113_7045_stage3 (by decide +kernel)

private theorem stats_w113_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w113_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := commonGeometryArithmetic7045_64
private theorem ug_w113_7045_stage4 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := commonGeometryArithmetic7045_65
private theorem other_w113_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := commonGeometryArithmetic7045_66
theorem w113_7045_stage4 : skewCheck 1358 1418 25000 21 ⟨135,184,57,57,26,22,197⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage4 rank_w113_7045_stage4 other_w113_7045_stage4 ug_w113_7045_stage4 (by decide +kernel)

private theorem stats_w113_7045_stage5 : triStatsFast 188 59 59 25 = (145145, 15712515, 5485545) := by decide +kernel
private theorem rank_w113_7045_stage5 : triRankFastB 138 188 59 59 25 = 5829951 := commonGeometryArithmetic7045_43
private theorem ug_w113_7045_stage5 : pluckerUGFast 188 59 59 25 247 19 = (10838582, 649217940) := commonGeometryArithmetic7045_44
private theorem other_w113_7045_stage5 : pluckerUGFast 188 59 59 25 247 25 = (9931037, 637927474) := commonGeometryArithmetic7045_45
theorem w113_7045_stage5 : skewCheck 1358 1418 25000 25 ⟨138,188,59,59,25,19,195⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage5 rank_w113_7045_stage5 other_w113_7045_stage5 ug_w113_7045_stage5 (by decide +kernel)

private theorem stats_w113_7045_stage6 : triStatsFast 182 56 56 24 = (127875, 13368025, 4594300) := by decide +kernel
private theorem rank_w113_7045_stage6 : triRankFastB 133 182 56 56 24 = 4938609 := commonGeometryArithmetic7045_79
private theorem ug_w113_7045_stage6 : pluckerUGFast 182 56 56 24 238 19 = (9155899, 537562361) := commonGeometryArithmetic7045_80
private theorem other_w113_7045_stage6 : pluckerUGFast 182 56 56 24 238 24 = (8498239, 529506678) := commonGeometryArithmetic7045_81
theorem w113_7045_stage6 : skewCheck 1358 1418 25000 24 ⟨133,182,56,56,24,19,217⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage6 rank_w113_7045_stage6 other_w113_7045_stage6 ug_w113_7045_stage6 (by decide +kernel)

private theorem stats_w113_7045_stage7 : triStatsFast 159 50 50 23 = (90720, 8308216, 2924732) := by decide +kernel
private theorem rank_w113_7045_stage7 : triRankFastB 117 159 50 50 23 = 3101631 := commonGeometryArithmetic7045_25
private theorem ug_w113_7045_stage7 : pluckerUGFast 159 50 50 23 209 9 = (6576697, 296781675) := commonGeometryArithmetic7045_82
private theorem other_w113_7045_stage7 : pluckerUGFast 159 50 50 23 209 28 = (4679046, 276875865) := commonGeometryArithmetic7045_27
theorem w113_7045_stage7 : skewCheck 1358 1418 25000 28 ⟨117,159,50,50,23,9,209⟩ = true :=
  skewCheck_of_vals stats_w113_7045_stage7 rank_w113_7045_stage7 other_w113_7045_stage7 ug_w113_7045_stage7 (by decide +kernel)

theorem w113_7045_window_dimensions : windowCheck win704613 = true :=
  windowCheck_of_rows (W := win704613) (by decide) (by decide) (by decide) w113_7045_row0 w113_7045_row0 w113_7045_row0 w113_7045_row0 w113_7045_row0 w113_7045_row0 w113_7045_row6 w113_7045_row7 w113_7045_row8 w113_7045_row9 w113_7045_row10 w113_7045_row10

#print axioms w113_7045_window_dimensions

end Koala7000.MiddleBanks
