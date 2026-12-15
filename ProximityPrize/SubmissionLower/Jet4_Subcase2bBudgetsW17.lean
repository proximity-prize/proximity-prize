import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bBudgets

open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000)

private theorem w17_rect_kill_8K60_s0 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 1221 25 2 23913097986534 = (27, 619159279439312, false) := by
  decide +kernel

private theorem w17_rect_kill_8K60_s1 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 1221 25 27 619159279439312 = (52, 1148235481521180, false) := by
  decide +kernel

private theorem w17_rect_kill_8K60_s2 :
    w17RectKillLoop 9199 10667 4667 1390 symCount8000 1221 1450 52 1148235481521180 = (1346154382199185, true) := by
  decide +kernel

theorem w17_rect_kill_8K60 :
    checkW17RectKill 9199 10667 4667 1390 symCount8000 layerNeed8000 55 1221 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 9199 10667 4667 1390 symCount8000 1221 1500 2 symCount8000 = (1346154382199185, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K60_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K60_s1]
    exact w17_rect_kill_8K60_s2
  rw [hloop]; decide

private theorem w17_rect_kill_8K30_s0 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 801 25 2 23913097986534 = (27, 621260429343147, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s1 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 801 25 27 621260429343147 = (52, 1206326823266849, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s2 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 801 25 52 1206326823266849 = (77, 1721815864317759, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s3 :
    w17RectKillStep 9199 10667 4667 1390 symCount8000 801 25 77 1721815864317759 = (102, 2031653591877251, false) := by
  decide +kernel

private theorem w17_rect_kill_8K30_s4 :
    w17RectKillLoop 9199 10667 4667 1390 symCount8000 801 1400 102 2031653591877251 = (2062329604066638, true) := by
  decide +kernel

theorem w17_rect_kill_8K30 :
    checkW17RectKill 9199 10667 4667 1390 symCount8000 layerNeed8000 25 801 = true := by
  unfold checkW17RectKill
  have hloop : w17RectKillLoop 9199 10667 4667 1390 symCount8000 801 1500 2 symCount8000 = (2062329604066638, true) := by
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s0]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s1]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s2]
    rw [w17RectKillLoop_step_eq (n := 25) (by omega) w17_rect_kill_8K30_s3]
    exact w17_rect_kill_8K30_s4
  rw [hloop]; decide

end Koala6978.Jet4.Subcase2bBudgets
