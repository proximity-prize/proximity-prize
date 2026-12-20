import ProximityPrize.SubmissionLower.MiddleSharedDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704605 : WindowCert :=
  { lo := 1131, hi := 1180
    ones := ![
    ⟨212,289,93,93,44,5,17065⟩,
    ⟨212,289,93,93,44,5,17065⟩,
    ⟨212,289,93,93,44,5,17065⟩,
    ⟨212,289,93,93,44,5,17065⟩,
    ⟨212,289,93,93,44,5,17065⟩,
    ⟨212,289,93,93,44,5,17065⟩,
    ⟨300,408,131,131,62,9,1055⟩,
    ⟨299,407,132,132,62,9,1026⟩,
    ⟨299,407,132,132,62,9,1026⟩,
    ⟨285,387,126,126,59,2,577⟩]
    h0 := ⟨106,144,46,46,21,5,150⟩
    h1 := ⟨106,144,46,46,21,5,150⟩
    mI := 0
    skI := ⟨106,202,63,63,30,4,4⟩
    mT := 0
    skT := ⟨106,278,94,94,44,6,5⟩
    mU := 0
    skU := ⟨106,278,94,94,44,6,5⟩
  }

private theorem stats_w105_7045_row0 : triStatsFast 289 93 93 44 = (547875, 91482000, 32985045) := by decide +kernel
private theorem rank_w105_7045_row0 : triRankFastB 212 289 93 93 44 = 33536550 := commonGeometryArithmetic7045_28
private theorem ug_w105_7045_row0 : pluckerUGFast 289 93 93 44 382 5 = (84216421, 5927031005) := commonGeometryArithmetic7045_29
private theorem w105_7045_row0 : rowCheck 1131 1180 1 ⟨212,289,93,93,44,5,17065⟩ = true :=
  rowCheck_of_vals stats_w105_7045_row0 rank_w105_7045_row0 ug_w105_7045_row0 (by decide +kernel)

private theorem stats_w105_7045_row6 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w105_7045_row6 : triRankFastB 300 408 131 131 62 = 131516244 := commonGeometryArithmetic7045_30
private theorem ug_w105_7045_row6 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := commonGeometryArithmetic7045_31
private theorem w105_7045_row6 : rowCheck 1131 1180 1 ⟨300,408,131,131,62,9,1055⟩ = true :=
  rowCheck_of_vals stats_w105_7045_row6 rank_w105_7045_row6 ug_w105_7045_row6 (by decide +kernel)

private theorem stats_w105_7045_row7 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w105_7045_row7 : triRankFastB 299 407 132 132 62 = 131972697 := commonGeometryArithmetic7045_2
private theorem ug_w105_7045_row7 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := commonGeometryArithmetic7045_3
private theorem w105_7045_row7 : rowCheck 1131 1180 1 ⟨299,407,132,132,62,9,1026⟩ = true :=
  rowCheck_of_vals stats_w105_7045_row7 rank_w105_7045_row7 ug_w105_7045_row7 (by decide +kernel)

private theorem stats_w105_7045_row9 : triStatsFast 387 126 126 59 = (1326000, 296952260, 108162770) := by decide +kernel
private theorem rank_w105_7045_row9 : triRankFastB 285 387 126 126 59 = 109342746 := commonGeometryArithmetic7045_32
private theorem ug_w105_7045_row9 : pluckerUGFast 387 126 126 59 513 2 = (289347805, 25652792174) := commonGeometryArithmetic7045_33
private theorem w105_7045_row9 : rowCheck 1131 1180 1 ⟨285,387,126,126,59,2,577⟩ = true :=
  rowCheck_of_vals stats_w105_7045_row9 rank_w105_7045_row9 ug_w105_7045_row9 (by decide +kernel)

private theorem stats_w105_7045_row10 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem rank_w105_7045_row10 : triRankFastB 106 144 46 46 21 = 2158447 := commonGeometryArithmetic7045_34
private theorem ug_w105_7045_row10 : pluckerUGFast 144 46 46 21 190 5 = (4973672, 188712672) := commonGeometryArithmetic7045_35
private theorem w105_7045_row10 : rowCheck 1131 1180 2 ⟨106,144,46,46,21,5,150⟩ = true :=
  rowCheck_of_vals stats_w105_7045_row10 rank_w105_7045_row10 ug_w105_7045_row10 (by decide +kernel)

private theorem stats_w105_7045_stage0 : triStatsFast 202 63 63 28 = (179046, 20810748, 7264558) := by decide +kernel
private theorem rank_w105_7045_stage0 : triRankFastB 148 202 63 63 28 = 7697021 := commonGeometryArithmetic7045_36
private theorem ug_w105_7045_stage0 : pluckerUGFast 202 63 63 28 265 37 = (11500358, 875220032) := commonGeometryArithmetic7045_37
private theorem other_w105_7045_stage0 : pluckerUGFast 202 63 63 28 265 14 = (15783073, 938178826) := commonGeometryArithmetic7045_38
theorem w105_7045_stage0 : skewCheck 1131 1180 25000 14 ⟨148,202,63,63,28,37,189⟩ = true :=
  skewCheck_of_vals stats_w105_7045_stage0 rank_w105_7045_stage0 other_w105_7045_stage0 ug_w105_7045_stage0 (by decide +kernel)

private theorem stats_w105_7045_stage1 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w105_7045_stage1 : triRankFastB 146 199 63 63 30 = 7525391 := commonGeometryArithmetic7045_10
private theorem ug_w105_7045_stage1 : pluckerUGFast 199 63 63 30 262 36 = (11290508, 841115469) := commonGeometryArithmetic7045_11
private theorem other_w105_7045_stage1 : pluckerUGFast 199 63 63 30 262 17 = (14681610, 893892078) := commonGeometryArithmetic7045_39
theorem w105_7045_stage1 : skewCheck 1131 1180 25000 17 ⟨146,199,63,63,30,36,218⟩ = true :=
  skewCheck_of_vals stats_w105_7045_stage1 rank_w105_7045_stage1 other_w105_7045_stage1 ug_w105_7045_stage1 (by decide +kernel)

private theorem stats_w105_7045_stage2 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem rank_w105_7045_stage2 : triRankFastB 139 189 60 60 28 = 6196489 := commonGeometryArithmetic7045_40
private theorem ug_w105_7045_stage2 : pluckerUGFast 189 60 60 28 249 23 = (10846295, 682413166) := commonGeometryArithmetic7045_41
private theorem other_w105_7045_stage2 : pluckerUGFast 189 60 60 28 249 20 = (11335185, 688375704) := commonGeometryArithmetic7045_42
theorem w105_7045_stage2 : skewCheck 1131 1180 25000 20 ⟨139,189,60,60,28,23,188⟩ = true :=
  skewCheck_of_vals stats_w105_7045_stage2 rank_w105_7045_stage2 other_w105_7045_stage2 ug_w105_7045_stage2 (by decide +kernel)

private theorem stats_w105_7045_stage3 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem rank_w105_7045_stage3 : triRankFastB 139 189 60 60 27 = 6164459 := commonGeometryArithmetic7045_16
private theorem ug_w105_7045_stage3 : pluckerUGFast 189 60 60 27 249 23 = (10793326, 679013445) := commonGeometryArithmetic7045_17
private theorem other_w105_7045_stage3 : pluckerUGFast 189 60 60 27 249 22 = (10951155, 681036276) := commonGeometryArithmetic7045_18
theorem w105_7045_stage3 : skewCheck 1131 1180 25000 22 ⟨139,189,60,60,27,23,209⟩ = true :=
  skewCheck_of_vals stats_w105_7045_stage3 rank_w105_7045_stage3 other_w105_7045_stage3 ug_w105_7045_stage3 (by decide +kernel)

private theorem stats_w105_7045_stage4 : triStatsFast 188 59 59 25 = (145145, 15712515, 5485545) := by decide +kernel
private theorem rank_w105_7045_stage4 : triRankFastB 138 188 59 59 25 = 5829951 := commonGeometryArithmetic7045_43
private theorem ug_w105_7045_stage4 : pluckerUGFast 188 59 59 25 247 19 = (10838582, 649217940) := commonGeometryArithmetic7045_44
private theorem other_w105_7045_stage4 : pluckerUGFast 188 59 59 25 247 25 = (9931037, 637927474) := commonGeometryArithmetic7045_45
theorem w105_7045_stage4 : skewCheck 1131 1180 25000 25 ⟨138,188,59,59,25,19,218⟩ = true :=
  skewCheck_of_vals stats_w105_7045_stage4 rank_w105_7045_stage4 other_w105_7045_stage4 ug_w105_7045_stage4 (by decide +kernel)

private theorem stats_w105_7045_stage5 : triStatsFast 184 57 57 27 = (135842, 14370174, 5007436) := by decide +kernel
private theorem rank_w105_7045_stage5 : triRankFastB 135 184 57 57 27 = 5345963 := commonGeometryArithmetic7045_46
private theorem ug_w105_7045_stage5 : pluckerUGFast 184 57 57 27 241 15 = (10500116, 588835157) := commonGeometryArithmetic7045_47
private theorem other_w105_7045_stage5 : pluckerUGFast 184 57 57 27 241 30 = (8390470, 561460899) := commonGeometryArithmetic7045_48
theorem w105_7045_stage5 : skewCheck 1131 1180 25000 30 ⟨135,184,57,57,27,15,235⟩ = true :=
  skewCheck_of_vals stats_w105_7045_stage5 rank_w105_7045_stage5 other_w105_7045_stage5 ug_w105_7045_stage5 (by decide +kernel)

theorem w105_7045_window_dimensions : windowCheck win704605 = true :=
  windowCheck_of_rows (W := win704605) (by decide) (by decide) (by decide) w105_7045_row0 w105_7045_row0 w105_7045_row0 w105_7045_row0 w105_7045_row0 w105_7045_row0 w105_7045_row6 w105_7045_row7 w105_7045_row7 w105_7045_row9 w105_7045_row10 w105_7045_row10

#print axioms w105_7045_window_dimensions

end Koala7000.MiddleBanks
