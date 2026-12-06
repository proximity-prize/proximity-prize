import ProximityPrize.SubmissionLower.R6970Height2313CompactSeed_73
import ProximityPrize.SubmissionLower.R6970Height2313CompactRoute_73
import ProximityPrize.SubmissionLower.Bundle6970_79dae9e18d4fd12c_73
import ProximityPrize.SubmissionLower.Bundle6970_8633d2278e296fef_73
import ProximityPrize.SubmissionLower.R6970Height2313SmallGrade_73

section Pack_R6970Height2313Dispatch0680

set_option Elab.async false

section Z6969Source1224
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighPendingSeed10
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
def regions:Array Region:=#[⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 64⟩,⟨64,650,12,2,9,some 12⟩,⟨64,650,12,2,13,some 16⟩,⟨64,650,12,2,17,some 20⟩,⟨64,650,12,2,21,some 24⟩,⟨64,650,12,2,25,some 28⟩,⟨64,650,12,2,29,some 32⟩,⟨64,650,12,2,33,some 40⟩,⟨64,650,12,2,41,some 48⟩,⟨64,650,12,2,49,some 56⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (9:Fin 18) (atIndex j)
end Research6970.Height2313.Research6969.HighPendingSeed10
end Z6969Source1224

section Z6969Source1226
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch10Band0
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
theorem allDegrees (_ : _root_.Research6970.Height2313.Research6969.HighPendingSeed10.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (9 : Fin 18) 22 22 9 a 0 :=
  ExtendedJointBills.counted10 _ (by decide : 22 ≤ 27)
end Research6970.Height2313.Research6969.HighDispatch10Band0
end Z6969Source1226

section Z6969Source1227
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch10Band1
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
theorem allDegrees (_ : _root_.Research6970.Height2313.Research6969.HighPendingSeed10.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (9 : Fin 18) 23 24 9 a 0 :=
  ExtendedJointBills.counted10 _ (by decide : 24 ≤ 27)
end Research6970.Height2313.Research6969.HighDispatch10Band1
end Z6969Source1227

section Z6969Source1228
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch10Band2
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
theorem allDegrees (_ : _root_.Research6970.Height2313.Research6969.HighPendingSeed10.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (9 : Fin 18) 25 27 9 a 0 :=
  ExtendedJointBills.counted10 _ (by decide : 27 ≤ 27)
end Research6970.Height2313.Research6969.HighDispatch10Band2
end Z6969Source1228

section Z6969Source1231
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch10Band3
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem pack_R6970Height2313Dispatch0680_tail1_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 28 32 9 1 0:=
  NormalRoute.tailOfRun [128, 1024] ⟨
    entire CompressedReceipts.cell1463 CompressedReceipts.checked1463,
    entire CompressedReceipts.cell1464 CompressedReceipts.checked1464,
    entire CompressedReceipts.cell1465 CompressedReceipts.checked1465⟩
private theorem pack_R6970Height2313Dispatch0680_tail2_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 28 32 9 2 0:=
  NormalRoute.tailOfRun [8, 12, 16, 20, 24, 28, 40, 128, 512] ⟨
    entire CompressedReceipts.cell1466 CompressedReceipts.checked1466,
    needed ⟨0,by decide⟩,
    needed ⟨1,by decide⟩,
    needed ⟨2,by decide⟩,
    needed ⟨3,by decide⟩,
    needed ⟨4,by decide⟩,
    entire CompressedReceipts.cell1467 CompressedReceipts.checked1467,
    entire CompressedReceipts.cell1468 CompressedReceipts.checked1468,
    entire CompressedReceipts.cell1469 CompressedReceipts.checked1469,
    entire CompressedReceipts.cell1470 CompressedReceipts.checked1470⟩
private theorem pack_R6970Height2313Dispatch0680_tail3_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 28 32 9 3 0:=
  NormalRoute.tailOfRun [3, 12, 16, 20, 24, 48, 256, 1024] ⟨
    entire CompressedReceipts.cell1471 CompressedReceipts.checked1471,
    PaidRows.c1472,
    entire CompressedReceipts.cell1473 CompressedReceipts.checked1473,
    entire CompressedReceipts.cell1474 CompressedReceipts.checked1474,
    entire CompressedReceipts.cell1475 CompressedReceipts.checked1475,
    entire CompressedReceipts.cell1476 CompressedReceipts.checked1476,
    entire CompressedReceipts.cell1477 CompressedReceipts.checked1477,
    entire CompressedReceipts.cell1478 CompressedReceipts.checked1478,
    entire CompressedReceipts.cell1479 CompressedReceipts.checked1479⟩
private theorem pack_R6970Height2313Dispatch0680_tail4_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 28 32 9 4 0:=
  NormalRoute.tailOfRun [3, 32, 128, 512, 1024] ⟨
    entire CompressedReceipts.cell1480 CompressedReceipts.checked1480,
    PaidRows.c1481,
    entire CompressedReceipts.cell1482 CompressedReceipts.checked1482,
    entire CompressedReceipts.cell1483 CompressedReceipts.checked1483,
    entire CompressedReceipts.cell1484 CompressedReceipts.checked1484,
    entire CompressedReceipts.cell1485 CompressedReceipts.checked1485⟩
theorem allDegrees (needed:_root_.Research6970.Height2313.Research6969.HighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (9:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact pack_R6970Height2313Dispatch0680_tail1_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail2_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail3_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail4_0 needed
end Research6970.Height2313.Research6969.HighDispatch10Band3
end Z6969Source1231

section Z6969Source1233
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch10Band4
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem pack_R6970Height2313Dispatch0680_tail1_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 33 40 9 1 0:=
  NormalRoute.tailOfRun [128] ⟨
    entire CompressedReceipts.cell1486 CompressedReceipts.checked1486,
    entire CompressedReceipts.cell1487 CompressedReceipts.checked1487⟩
private theorem pack_R6970Height2313Dispatch0680_tail2_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 33 40 9 2 0:=
  NormalRoute.tailOfRun [8, 12, 16, 20, 24, 28, 40, 64, 128] ⟨
    entire CompressedReceipts.cell1488 CompressedReceipts.checked1488,
    needed ⟨5,by decide⟩,
    needed ⟨6,by decide⟩,
    needed ⟨7,by decide⟩,
    needed ⟨8,by decide⟩,
    needed ⟨9,by decide⟩,
    entire CompressedReceipts.cell1489 CompressedReceipts.checked1489,
    entire CompressedReceipts.cell1490 CompressedReceipts.checked1490,
    entire CompressedReceipts.cell1491 CompressedReceipts.checked1491,
    PaidRows.c1492⟩
private theorem pack_R6970Height2313Dispatch0680_tail3_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 33 40 9 3 0:=
  NormalRoute.tailOfRun [3, 12, 16, 20, 24, 32, 64, 128, 512] ⟨
    entire CompressedReceipts.cell1493 CompressedReceipts.checked1493,
    PaidRows.c1494,
    entire CompressedReceipts.cell1495 CompressedReceipts.checked1495,
    entire CompressedReceipts.cell1496 CompressedReceipts.checked1496,
    entire CompressedReceipts.cell1497 CompressedReceipts.checked1497,
    entire CompressedReceipts.cell1498 CompressedReceipts.checked1498,
    entire CompressedReceipts.cell1499 CompressedReceipts.checked1499,
    entire CompressedReceipts.cell1500 CompressedReceipts.checked1500,
    entire CompressedReceipts.cell1501 CompressedReceipts.checked1501,
    entire CompressedReceipts.cell1502 CompressedReceipts.checked1502⟩
private theorem pack_R6970Height2313Dispatch0680_tail4_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 33 40 9 4 0:=
  NormalRoute.tailOfRun [3, 20, 48, 128, 512] ⟨
    entire CompressedReceipts.cell1503 CompressedReceipts.checked1503,
    entire CompressedReceipts.cell1504 CompressedReceipts.checked1504,
    PaidRows.c1505,
    entire CompressedReceipts.cell1506 CompressedReceipts.checked1506,
    entire CompressedReceipts.cell1507 CompressedReceipts.checked1507,
    entire CompressedReceipts.cell1508 CompressedReceipts.checked1508⟩
theorem allDegrees (needed:_root_.Research6970.Height2313.Research6969.HighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (9:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact pack_R6970Height2313Dispatch0680_tail1_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail2_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail3_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail4_0 needed
end Research6970.Height2313.Research6969.HighDispatch10Band4
end Z6969Source1233

section Z6969Source1234
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch10Band5
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem pack_R6970Height2313Dispatch0680_tail1_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 41 49 9 1 0:=
  NormalRoute.tailOfRun [128] ⟨
    entire CompressedReceipts.cell1509 CompressedReceipts.checked1509,
    entire CompressedReceipts.cell1510 CompressedReceipts.checked1510⟩
private theorem pack_R6970Height2313Dispatch0680_tail2_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 41 49 9 2 0:=
  NormalRoute.tailOfRun [8, 12, 16, 20, 24, 28, 40, 48, 64, 128] ⟨
    entire CompressedReceipts.cell1511 CompressedReceipts.checked1511,
    needed ⟨10,by decide⟩,
    needed ⟨11,by decide⟩,
    needed ⟨12,by decide⟩,
    needed ⟨13,by decide⟩,
    needed ⟨14,by decide⟩,
    entire CompressedReceipts.cell1512 CompressedReceipts.checked1512,
    entire CompressedReceipts.cell1513 CompressedReceipts.checked1513,
    entire CompressedReceipts.cell1514 CompressedReceipts.checked1514,
    entire CompressedReceipts.cell1515 CompressedReceipts.checked1515,
    entire CompressedReceipts.cell1516 CompressedReceipts.checked1516⟩
private theorem pack_R6970Height2313Dispatch0680_tail3_0 (needed:HighPendingSeed10.Required):Tail (9:Fin 18) 41 49 9 3 0:=
  NormalRoute.tailOfRun [3, 12, 16, 20, 24, 32, 40, 64, 128] ⟨
    entire CompressedReceipts.cell1517 CompressedReceipts.checked1517,
    PaidRows.c1518,
    entire CompressedReceipts.cell1519 CompressedReceipts.checked1519,
    entire CompressedReceipts.cell1520 CompressedReceipts.checked1520,
    entire CompressedReceipts.cell1521 CompressedReceipts.checked1521,
    entire CompressedReceipts.cell1522 CompressedReceipts.checked1522,
    entire CompressedReceipts.cell1523 CompressedReceipts.checked1523,
    entire CompressedReceipts.cell1524 CompressedReceipts.checked1524,
    entire CompressedReceipts.cell1525 CompressedReceipts.checked1525,
    entire CompressedReceipts.cell1526 CompressedReceipts.checked1526⟩
theorem allDegrees (needed:_root_.Research6970.Height2313.Research6969.HighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (9:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact pack_R6970Height2313Dispatch0680_tail1_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail2_0 needed
  · exact pack_R6970Height2313Dispatch0680_tail3_0 needed
end Research6970.Height2313.Research6969.HighDispatch10Band5
end Z6969Source1234
end Pack_R6970Height2313Dispatch0680

section Pack_R6970Height2313Dispatch0685

set_option Elab.async false

section Z6969Source1284
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighPendingSeed14
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
def regions:Array Region:=#[⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨64,628,12,2,13,some 16⟩,⟨64,628,12,2,17,some 20⟩,⟨64,628,12,2,21,some 24⟩,⟨64,628,12,2,25,some 28⟩,⟨64,628,12,2,29,some 32⟩,⟨64,628,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (13:Fin 18) (atIndex j)
end Research6970.Height2313.Research6969.HighPendingSeed14
end Z6969Source1284

section Z6969Source1286
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch14Band0
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
theorem allDegrees (_ : _root_.Research6970.Height2313.Research6969.HighPendingSeed14.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (13 : Fin 18) 22 22 9 a 0 :=
  ExtendedJointBills.counted14 _ (by decide : 22 ≤ 27)
end Research6970.Height2313.Research6969.HighDispatch14Band0
end Z6969Source1286

section Z6969Source1287
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch14Band1
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
theorem allDegrees (_ : _root_.Research6970.Height2313.Research6969.HighPendingSeed14.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (13 : Fin 18) 23 24 9 a 0 :=
  ExtendedJointBills.counted14 _ (by decide : 24 ≤ 27)
end Research6970.Height2313.Research6969.HighDispatch14Band1
end Z6969Source1287

section Z6969Source1288
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch14Band2
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
theorem allDegrees (_ : _root_.Research6970.Height2313.Research6969.HighPendingSeed14.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (13 : Fin 18) 25 27 9 a 0 :=
  ExtendedJointBills.counted14 _ (by decide : 27 ≤ 27)
end Research6970.Height2313.Research6969.HighDispatch14Band2
end Z6969Source1288

section Z6969Source1291
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch14Band3
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem pack_R6970Height2313Dispatch0685_tail1_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 28 32 9 1 0:=
  NormalRoute.tailOfRun [128, 1024] ⟨
    entire CompressedReceipts.cell2047 CompressedReceipts.checked2047,
    entire CompressedReceipts.cell2048 CompressedReceipts.checked2048,
    entire CompressedReceipts.cell2049 CompressedReceipts.checked2049⟩
private theorem pack_R6970Height2313Dispatch0685_tail2_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 28 32 9 2 0:=
  NormalRoute.tailOfRun [16, 20, 24, 28, 48, 256] ⟨
    PaidRows.c2050,
    needed ⟨0,by decide⟩,
    needed ⟨1,by decide⟩,
    entire CompressedReceipts.cell2051 CompressedReceipts.checked2051,
    entire CompressedReceipts.cell2052 CompressedReceipts.checked2052,
    entire CompressedReceipts.cell2053 CompressedReceipts.checked2053,
    entire CompressedReceipts.cell2054 CompressedReceipts.checked2054⟩
private theorem pack_R6970Height2313Dispatch0685_tail3_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 28 32 9 3 0:=
  NormalRoute.tailOfRun [8, 16, 24, 64, 256, 1024] ⟨
    PaidRows.c2055,
    entire CompressedReceipts.cell2056 CompressedReceipts.checked2056,
    entire CompressedReceipts.cell2057 CompressedReceipts.checked2057,
    entire CompressedReceipts.cell2058 CompressedReceipts.checked2058,
    entire CompressedReceipts.cell2059 CompressedReceipts.checked2059,
    entire CompressedReceipts.cell2060 CompressedReceipts.checked2060,
    entire CompressedReceipts.cell2061 CompressedReceipts.checked2061⟩
private theorem pack_R6970Height2313Dispatch0685_tail4_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 28 32 9 4 0:=
  NormalRoute.tailOfRun [3, 64, 256, 1024] ⟨
    entire CompressedReceipts.cell2062 CompressedReceipts.checked2062,
    PaidRows.c2063,
    entire CompressedReceipts.cell2064 CompressedReceipts.checked2064,
    entire CompressedReceipts.cell2065 CompressedReceipts.checked2065,
    entire CompressedReceipts.cell2066 CompressedReceipts.checked2066⟩
theorem allDegrees (needed:_root_.Research6970.Height2313.Research6969.HighPendingSeed14.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (13:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact pack_R6970Height2313Dispatch0685_tail1_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail2_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail3_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail4_0 needed
end Research6970.Height2313.Research6969.HighDispatch14Band3
end Z6969Source1291

section Z6969Source1293
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch14Band4
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem pack_R6970Height2313Dispatch0685_tail1_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 33 40 9 1 0:=
  NormalRoute.tailOfRun [128] ⟨
    entire CompressedReceipts.cell2067 CompressedReceipts.checked2067,
    entire CompressedReceipts.cell2068 CompressedReceipts.checked2068⟩
private theorem pack_R6970Height2313Dispatch0685_tail2_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 33 40 9 2 0:=
  NormalRoute.tailOfRun [16, 20, 24, 28, 48, 128] ⟨
    PaidRows.c2069,
    needed ⟨2,by decide⟩,
    needed ⟨3,by decide⟩,
    entire CompressedReceipts.cell2070 CompressedReceipts.checked2070,
    entire CompressedReceipts.cell2071 CompressedReceipts.checked2071,
    entire CompressedReceipts.cell2072 CompressedReceipts.checked2072,
    PaidRows.c2073⟩
private theorem pack_R6970Height2313Dispatch0685_tail3_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 33 40 9 3 0:=
  NormalRoute.tailOfRun [8, 16, 24, 32, 64, 256] ⟨
    PaidRows.c2074,
    entire CompressedReceipts.cell2075 CompressedReceipts.checked2075,
    entire CompressedReceipts.cell2076 CompressedReceipts.checked2076,
    entire CompressedReceipts.cell2077 CompressedReceipts.checked2077,
    entire CompressedReceipts.cell2078 CompressedReceipts.checked2078,
    entire CompressedReceipts.cell2079 CompressedReceipts.checked2079,
    entire CompressedReceipts.cell2080 CompressedReceipts.checked2080⟩
private theorem pack_R6970Height2313Dispatch0685_tail4_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 33 40 9 4 0:=
  NormalRoute.tailOfRun [3, 24, 64, 256] ⟨
    entire CompressedReceipts.cell2081 CompressedReceipts.checked2081,
    entire CompressedReceipts.cell2082 CompressedReceipts.checked2082,
    entire CompressedReceipts.cell2083 CompressedReceipts.checked2083,
    entire CompressedReceipts.cell2084 CompressedReceipts.checked2084,
    entire CompressedReceipts.cell2085 CompressedReceipts.checked2085⟩
theorem allDegrees (needed:_root_.Research6970.Height2313.Research6969.HighPendingSeed14.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (13:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact pack_R6970Height2313Dispatch0685_tail1_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail2_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail3_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail4_0 needed
end Research6970.Height2313.Research6969.HighDispatch14Band4
end Z6969Source1293

section Z6969Source1294
set_option autoImplicit true
namespace Research6970.Height2313.Research6969.HighDispatch14Band5
open _root_.Research6970.Height2313.Research6969
open _root_.Research6970.Height2313.Research6969.NormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem pack_R6970Height2313Dispatch0685_tail1_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 41 49 9 1 0:=
  NormalRoute.tailOfRun [128] ⟨
    entire CompressedReceipts.cell2086 CompressedReceipts.checked2086,
    entire CompressedReceipts.cell2087 CompressedReceipts.checked2087⟩
private theorem pack_R6970Height2313Dispatch0685_tail2_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 41 49 9 2 0:=
  NormalRoute.tailOfRun [16, 20, 24, 28, 40, 64, 128] ⟨
    PaidRows.c2088,
    needed ⟨4,by decide⟩,
    needed ⟨5,by decide⟩,
    entire CompressedReceipts.cell2089 CompressedReceipts.checked2089,
    entire CompressedReceipts.cell2090 CompressedReceipts.checked2090,
    entire CompressedReceipts.cell2091 CompressedReceipts.checked2091,
    entire CompressedReceipts.cell2092 CompressedReceipts.checked2092,
    entire CompressedReceipts.cell2093 CompressedReceipts.checked2093⟩
private theorem pack_R6970Height2313Dispatch0685_tail3_0 (needed:HighPendingSeed14.Required):Tail (13:Fin 18) 41 49 9 3 0:=
  NormalRoute.tailOfRun [8, 16, 24, 32, 48, 96] ⟨
    PaidRows.c2094,
    entire CompressedReceipts.cell2095 CompressedReceipts.checked2095,
    entire CompressedReceipts.cell2096 CompressedReceipts.checked2096,
    entire CompressedReceipts.cell2097 CompressedReceipts.checked2097,
    entire CompressedReceipts.cell2098 CompressedReceipts.checked2098,
    entire CompressedReceipts.cell2099 CompressedReceipts.checked2099,
    entire CompressedReceipts.cell2100 CompressedReceipts.checked2100⟩
theorem allDegrees (needed:_root_.Research6970.Height2313.Research6969.HighPendingSeed14.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (13:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact pack_R6970Height2313Dispatch0685_tail1_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail2_0 needed
  · exact pack_R6970Height2313Dispatch0685_tail3_0 needed
end Research6970.Height2313.Research6969.HighDispatch14Band5
end Z6969Source1294
end Pack_R6970Height2313Dispatch0685
