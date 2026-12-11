import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bBudgets

open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000)

private theorem w17_rect_kill_8K60_s0 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 1144 25 2 23913097986534 = (27, 619750434666413, false) := by
  decide +kernel

private theorem w17_rect_kill_8K60_s1 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 1144 25 27 619750434666413 = (52, 1164582064488221, false) := by
  decide +kernel

private theorem w17_rect_kill_8K60_s2 :
    w17RectKillLoop 9199 10667 4667 1390 symCount8000 1144 1450 52 1164582064488221 = (1438539339133550, true) := by
  decide +kernel

theorem w17_rect_kill_8K60 :
    checkW17RectKill 9199 10667 4667 1390 symCount8000 layerNeed8000 60 1144 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 9199 10667 4667 1390 symCount8000 1144 1500 2 symCount8000 = (1438539339133550, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K60_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K60_s1]
    exact w17_rect_kill_8K60_s2
  rw [hloop]; decide

private theorem w17_rect_kill_8K30_s0 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 2 23913097986534 = (27, 621336683663732, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s1 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 27 621336683663732 = (52, 1208432758438437, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s2 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 52 1208432758438437 = (77, 1737024472233932, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s3 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 767 25 77 1737024472233932 = (102, 2089891752281785, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s4 :
    w17RectKillLoop 9199 10667 4667 1390 symCount8000 767 1400 102 2089891752281785 = (2155004022550494, true) := by
  decide +kernel

theorem w17_rect_kill_8K30 :
    checkW17RectKill 9199 10667 4667 1390 symCount8000 layerNeed8000 30 767 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 9199 10667 4667 1390 symCount8000 767 1500 2 symCount8000 = (2155004022550494, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s1]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s2]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s3]
    exact w17_rect_kill_8K30_s4
  rw [hloop]; decide

private theorem w17_rect_kill_24K22_s0 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 2 1911342284634230 = (27, 49694746608245242, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s1 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 27 49694746608245242 = (52, 97474251040501312, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s2 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 52 97474251040501312 = (77, 145231678031323833, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s3 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 77 145231678031323833 = (102, 192921006841915154, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s4 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 102 192921006841915154 = (127, 240454882032383993, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s5 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 127 240454882032383993 = (152, 287691118409548373, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s6 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 152 287691118409548373 = (177, 334419213109514524, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s7 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 177 334419213109514524 = (202, 380346840850631448, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s8 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 202 380346840850631448 = (227, 425086379556447226, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s9 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 227 425086379556447226 = (252, 468141397075122813, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s10 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 252 468141397075122813 = (277, 508893185793228416, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s11 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 277 508893185793228416 = (302, 546587218230472458, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s12 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 302 546587218230472458 = (327, 580319987353236711, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s13 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 327 580319987353236711 = (352, 609077307180990165, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s14 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 352 609077307180990165 = (377, 631877448233098240, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s15 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 377 631877448233098240 = (402, 647713893052938988, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s16 :
    w17RectKillStep 28799 32160 13920 4320 symCount24000 601 25 402 647713893052938988 = (427, 655841151515675708, false) := by
  decide +kernel

private theorem w17_rect_kill_24K22_s17 :
    w17RectKillLoop 28799 32160 13920 4320 symCount24000 601 1075 427 655841151515675708 = (656995654678193658, true) := by
  decide +kernel

theorem w17_rect_kill_24K22 :
    checkW17RectKill 28799 32160 13920 4320 symCount24000 layerNeed24000 22 601 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 28799 32160 13920 4320 symCount24000 601 1500 2 symCount24000 = (656995654678193658, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s1]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s2]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s3]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s4]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s5]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s6]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s7]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s8]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s9]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s10]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s11]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s12]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s13]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s14]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s15]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_24K22_s16]
    exact w17_rect_kill_24K22_s17
  rw [hloop]; decide

private def treeAnchorRow4_60_c0 : RungNoAncTree :=
  (.splitJ 12 (.splitB 44 (.splitJ 7 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.leaf 0 1 1 1)) (.splitB 45 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeAnchorRow4_60_c0_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 3 22 1 13 treeAnchorRow4_60_c0 = true := by
  decide +kernel

private def treeAnchorRow4_60_c1 : RungNoAncTree :=
  (.splitT 5 (.splitB 48 (.leaf 0 1 1 1) (.splitJ 27 (.leaf 0 1 1 1) (.leaf 0 1 1 1))) (.splitB 47 (.leaf 0 1 1 1) (.splitJ 27 (.leaf 0 1 1 1) (.leaf 0 1 1 1))))

private theorem treeAnchorRow4_60_c1_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 5 88 23 32 1 13 treeAnchorRow4_60_c1 = true := by
  decide +kernel

private def treeAnchorRow4_60_c2 : RungNoAncTree :=
  (.splitB 50 (.leaf 0 1 1 1) (.splitT 4 (.splitJ 37 (.leaf 0 1 1 1) (.leaf 0 1 1 1)) (.splitJ 37 (.leaf 0 1 1 1) (.leaf 0 1 1 1))))

private theorem treeAnchorRow4_60_c2_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 10 88 33 41 1 7 treeAnchorRow4_60_c2 = true := by
  decide +kernel

private def treeAnchorRow4_60_c3 : RungNoAncTree :=
  (.splitB 49 (.leaf 0 1 1 1) (.splitJ 37 (.leaf 0 1 1 1) (.leaf 0 1 1 1)))

private theorem treeAnchorRow4_60_c3_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 10 88 33 41 8 13 treeAnchorRow4_60_c3 = true := by
  decide +kernel

private def treeAnchorRow4_60_n4 : RungNoAncTree :=
  .splitT 7 treeAnchorRow4_60_c2 treeAnchorRow4_60_c3

private theorem treeAnchorRow4_60_n4_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 5 88 33 41 1 13 treeAnchorRow4_60_n4 = true := by
  unfold checkRungZeroAncTree treeAnchorRow4_60_n4; dsimp only
  rw [show max 33 (3 * 1) = 33 by rfl, show min 88 (375 - 7 * 33) = 88 by rfl,
      show min 41 ((375 - max 5 1) / 7) = 41 by rfl, show min 13 (41 / 3) = 13 by rfl,
      show max 5 (max 1 ((33 - 13 + 1) / 2)) = 10 by rfl]
  rw [treeAnchorRow4_60_c2_ok, treeAnchorRow4_60_c3_ok]; rfl

private def treeAnchorRow4_60_n5 : RungNoAncTree :=
  .splitJ 32 treeAnchorRow4_60_c1 treeAnchorRow4_60_n4

private theorem treeAnchorRow4_60_n5_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 23 41 1 13 treeAnchorRow4_60_n5 = true := by
  unfold checkRungZeroAncTree treeAnchorRow4_60_n5; dsimp only
  rw [show max 23 (3 * 1) = 23 by rfl, show min 88 (375 - 7 * 23) = 88 by rfl,
      show min 41 ((375 - max 1 1) / 7) = 41 by rfl, show min 13 (41 / 3) = 13 by rfl,
      show max 1 (max 1 ((23 - 13 + 1) / 2)) = 5 by rfl]
  rw [treeAnchorRow4_60_c1_ok, treeAnchorRow4_60_n4_ok]; rfl

private def treeAnchorRow4_60_n6 : RungNoAncTree :=
  .splitJ 22 treeAnchorRow4_60_c0 treeAnchorRow4_60_n5

private theorem treeAnchorRow4_60_n6_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 3 41 1 13 treeAnchorRow4_60_n6 = true := by
  unfold checkRungZeroAncTree treeAnchorRow4_60_n6; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 88 (375 - 7 * 3) = 88 by rfl,
      show min 41 ((375 - max 1 1) / 7) = 41 by rfl, show min 13 (41 / 3) = 13 by rfl,
      show max 1 (max 1 ((3 - 13 + 1) / 2)) = 1 by rfl]
  rw [treeAnchorRow4_60_c0_ok, treeAnchorRow4_60_n5_ok]; rfl

def treeAnchorRow4_60 : RungNoAncTree := treeAnchorRow4_60_n6

theorem treeAnchorRow4_60_ok :
    checkRungZeroAncTree 375 30000000000 1 60 (10667, 4667, 0) 61 true 1 88 3 41 1 13 treeAnchorRow4_60 = true :=
  treeAnchorRow4_60_n6_ok

end Koala6978.Jet4.Subcase2bBudgets
