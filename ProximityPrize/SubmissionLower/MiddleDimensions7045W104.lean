import ProximityPrize.SubmissionLower.MiddleSharedDimension7045PartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704604 : WindowCert :=
  { lo := 1081, hi := 1130
    ones := ![
    ⟨216,294,95,94,44,6,57705⟩,
    ⟨216,294,95,94,44,6,57705⟩,
    ⟨216,294,95,94,44,6,57705⟩,
    ⟨216,294,95,94,44,6,57705⟩,
    ⟨216,294,95,94,44,6,57705⟩,
    ⟨216,294,95,94,44,6,57705⟩,
    ⟨299,407,132,132,62,9,938⟩,
    ⟨300,408,132,132,62,9,937⟩,
    ⟨300,408,132,132,62,9,937⟩,
    ⟨285,387,127,127,59,2,545⟩]
    h0 := ⟨96,131,42,42,19,5,184⟩
    h1 := ⟨96,131,42,42,19,5,184⟩
    mI := 0
    skI := ⟨97,204,65,65,30,4,5⟩
    mT := 0
    skT := ⟨97,278,94,94,44,6,4⟩
    mU := 0
    skU := ⟨97,278,94,94,44,6,4⟩
  }

private theorem stats_w104_7045_row0 : triStatsFast 294 95 94 44 = (578950, 98390080, 35553110) := by decide +kernel
private theorem rank_w104_7045_row0 : triRankFastB 216 294 95 94 44 = 36157058 := commonGeometryArithmetic7045_0
private theorem ug_w104_7045_row0 : pluckerUGFast 294 95 94 44 389 6 = (89328362, 6471663093) := commonGeometryArithmetic7045_1
private theorem w104_7045_row0 : rowCheck 1081 1130 1 ⟨216,294,95,94,44,6,57705⟩ = true :=
  rowCheck_of_vals stats_w104_7045_row0 rank_w104_7045_row0 ug_w104_7045_row0 (by decide +kernel)

private theorem stats_w104_7045_row6 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w104_7045_row6 : triRankFastB 299 407 132 132 62 = 131972697 := commonGeometryArithmetic7045_2
private theorem ug_w104_7045_row6 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := commonGeometryArithmetic7045_3
private theorem w104_7045_row6 : rowCheck 1081 1130 1 ⟨299,407,132,132,62,9,938⟩ = true :=
  rowCheck_of_vals stats_w104_7045_row6 rank_w104_7045_row6 ug_w104_7045_row6 (by decide +kernel)

private theorem stats_w104_7045_row7 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w104_7045_row7 : triRankFastB 300 408 132 132 62 = 133019379 := commonGeometryArithmetic7045_4
private theorem ug_w104_7045_row7 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := commonGeometryArithmetic7045_5
private theorem w104_7045_row7 : rowCheck 1081 1130 1 ⟨300,408,132,132,62,9,937⟩ = true :=
  rowCheck_of_vals stats_w104_7045_row7 rank_w104_7045_row7 ug_w104_7045_row7 (by decide +kernel)

private theorem stats_w104_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w104_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := commonGeometryArithmetic7045_6
private theorem ug_w104_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := commonGeometryArithmetic7045_7
private theorem w104_7045_row9 : rowCheck 1081 1130 1 ⟨285,387,127,127,59,2,545⟩ = true :=
  rowCheck_of_vals stats_w104_7045_row9 rank_w104_7045_row9 ug_w104_7045_row9 (by decide +kernel)

private theorem stats_w104_7045_row10 : triStatsFast 131 42 42 19 = (53280, 4029800, 1438450) := by decide +kernel
private theorem rank_w104_7045_row10 : triRankFastB 96 131 42 42 19 = 1483954 := commonGeometryArithmetic7045_8
private theorem ug_w104_7045_row10 : pluckerUGFast 131 42 42 19 173 5 = (3411874, 119263221) := commonGeometryArithmetic7045_9
private theorem w104_7045_row10 : rowCheck 1081 1130 2 ⟨96,131,42,42,19,5,184⟩ = true :=
  rowCheck_of_vals stats_w104_7045_row10 rank_w104_7045_row10 ug_w104_7045_row10 (by decide +kernel)

private theorem stats_w104_7045_stage0 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w104_7045_stage0 : triRankFastB 146 199 63 63 30 = 7525391 := commonGeometryArithmetic7045_10
private theorem ug_w104_7045_stage0 : pluckerUGFast 199 63 63 30 262 36 = (11290508, 841115469) := commonGeometryArithmetic7045_11
private theorem other_w104_7045_stage0 : pluckerUGFast 199 63 63 30 262 16 = (14907670, 896014143) := commonGeometryArithmetic7045_12
theorem w104_7045_stage0 : skewCheck 1081 1130 25000 16 ⟨146,199,63,63,30,36,210⟩ = true :=
  skewCheck_of_vals stats_w104_7045_stage0 rank_w104_7045_stage0 other_w104_7045_stage0 ug_w104_7045_stage0 (by decide +kernel)

private theorem stats_w104_7045_stage1 : triStatsFast 195 62 62 28 = (167475, 18837385, 6691895) := by decide +kernel
private theorem rank_w104_7045_stage1 : triRankFastB 143 195 62 62 28 = 6942369 := commonGeometryArithmetic7045_13
private theorem ug_w104_7045_stage1 : pluckerUGFast 195 62 62 28 257 27 = (11697682, 786051752) := commonGeometryArithmetic7045_14
private theorem other_w104_7045_stage1 : pluckerUGFast 195 62 62 28 257 19 = (13102748, 804426478) := commonGeometryArithmetic7045_15
theorem w104_7045_stage1 : skewCheck 1081 1130 25000 19 ⟨143,195,62,62,28,27,193⟩ = true :=
  skewCheck_of_vals stats_w104_7045_stage1 rank_w104_7045_stage1 other_w104_7045_stage1 ug_w104_7045_stage1 (by decide +kernel)

private theorem stats_w104_7045_stage2 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem rank_w104_7045_stage2 : triRankFastB 139 189 60 60 27 = 6164459 := commonGeometryArithmetic7045_16
private theorem ug_w104_7045_stage2 : pluckerUGFast 189 60 60 27 249 23 = (10793326, 679013445) := commonGeometryArithmetic7045_17
private theorem other_w104_7045_stage2 : pluckerUGFast 189 60 60 27 249 22 = (10951155, 681036276) := commonGeometryArithmetic7045_18
theorem w104_7045_stage2 : skewCheck 1081 1130 25000 22 ⟨139,189,60,60,27,23,215⟩ = true :=
  skewCheck_of_vals stats_w104_7045_stage2 rank_w104_7045_stage2 other_w104_7045_stage2 ug_w104_7045_stage2 (by decide +kernel)

private theorem stats_w104_7045_stage3 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem rank_w104_7045_stage3 : triRankFastB 150 204 65 65 30 = 8395095 := commonGeometryArithmetic7045_19
private theorem ug_w104_7045_stage3 : pluckerUGFast 204 65 65 30 269 22 = (15289844, 1005361261) := commonGeometryArithmetic7045_20
private theorem other_w104_7045_stage3 : pluckerUGFast 204 65 65 30 269 30 = (13738319, 982003836) := commonGeometryArithmetic7045_21
theorem w104_7045_stage3 : skewCheck 1081 1130 25000 30 ⟨150,204,65,65,30,22,213⟩ = true :=
  skewCheck_of_vals stats_w104_7045_stage3 rank_w104_7045_stage3 other_w104_7045_stage3 ug_w104_7045_stage3 (by decide +kernel)

private theorem stats_w104_7045_stage4 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem rank_w104_7045_stage4 : triRankFastB 135 184 58 58 26 = 5453679 := commonGeometryArithmetic7045_22
private theorem ug_w104_7045_stage4 : pluckerUGFast 184 58 58 26 242 13 = (11126408, 603543998) := commonGeometryArithmetic7045_23
private theorem other_w104_7045_stage4 : pluckerUGFast 184 58 58 26 242 31 = (8461211, 570162868) := commonGeometryArithmetic7045_24
theorem w104_7045_stage4 : skewCheck 1081 1130 25000 31 ⟨135,184,58,58,26,13,214⟩ = true :=
  skewCheck_of_vals stats_w104_7045_stage4 rank_w104_7045_stage4 other_w104_7045_stage4 ug_w104_7045_stage4 (by decide +kernel)

private theorem stats_w104_7045_stage5 : triStatsFast 159 50 50 23 = (90720, 8308216, 2924732) := by decide +kernel
private theorem rank_w104_7045_stage5 : triRankFastB 117 159 50 50 23 = 3101631 := commonGeometryArithmetic7045_25
private theorem ug_w104_7045_stage5 : pluckerUGFast 159 50 50 23 209 6 = (7040616, 299025458) := commonGeometryArithmetic7045_26
private theorem other_w104_7045_stage5 : pluckerUGFast 159 50 50 23 209 28 = (4679046, 276875865) := commonGeometryArithmetic7045_27
theorem w104_7045_stage5 : skewCheck 1081 1130 25000 28 ⟨117,159,50,50,23,6,200⟩ = true :=
  skewCheck_of_vals stats_w104_7045_stage5 rank_w104_7045_stage5 other_w104_7045_stage5 ug_w104_7045_stage5 (by decide +kernel)

theorem w104_7045_window_dimensions : windowCheck win704604 = true :=
  windowCheck_of_rows (W := win704604) (by decide) (by decide) (by decide) w104_7045_row0 w104_7045_row0 w104_7045_row0 w104_7045_row0 w104_7045_row0 w104_7045_row0 w104_7045_row6 w104_7045_row7 w104_7045_row7 w104_7045_row9 w104_7045_row10 w104_7045_row10

#print axioms w104_7045_window_dimensions

end Koala7000.MiddleBanks
