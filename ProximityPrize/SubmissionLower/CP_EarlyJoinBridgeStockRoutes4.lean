import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeWholeRows0_7c0c3157233c3fec
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeWholeRows6_7c9235fff5fe4af0
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeWholeSuffix

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band7
section Z6969Source1222
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (8:Fin 18) 64 654 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1393 checked1393) <|
      entire cell1394 checked1394
  · exact
      join (entire cell1395 checked1395) <|
      join (needed ⟨25,by decide⟩) <|
      join (needed ⟨26,by decide⟩) <|
      join (needed ⟨27,by decide⟩) <|
      join (needed ⟨28,by decide⟩) <|
      join (needed ⟨29,by decide⟩) <|
      join (needed ⟨30,by decide⟩) <|
      join (needed ⟨31,by decide⟩) <|
      join (needed ⟨32,by decide⟩) <|
      join (needed ⟨33,by decide⟩) <|
      join (needed ⟨34,by decide⟩) <|
      entire cell1396 checked1396
end Research6969.EarlyJoinBridgeHighDispatch9Band7
end Z6969Source1222

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed9
section Z6969Source1223
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed9
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed9.Required) (s:State (8:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (8:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 8+savedRescueGrade 8) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch9Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch9Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed9
end Z6969Source1223

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed10
section Z6969Source1224
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed10
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 64⟩,⟨64,650,12,2,9,some 12⟩,⟨64,650,12,2,13,some 16⟩,⟨64,650,12,2,17,some 20⟩,⟨64,650,12,2,21,some 24⟩,⟨64,650,12,2,25,some 28⟩,⟨64,650,12,2,29,some 32⟩,⟨64,650,12,2,33,some 40⟩,⟨64,650,12,2,41,some 48⟩,⟨64,650,12,2,49,some 56⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (9:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed10
end Z6969Source1224

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice10
section Z6969Source1225
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice10
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 27) : Done (9 : Fin 18) r := by
  apply small r 27 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (9 : Fin 18) = 10 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill10
end Research6969.EarlyJoinBridgeSharedGradeInvoice10
end Z6969Source1225

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band0
section Z6969Source1226
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed10.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (9 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice10.counted _ (by decide : 22 ≤ 27)
end Research6969.EarlyJoinBridgeHighDispatch10Band0
end Z6969Source1226

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band1
section Z6969Source1227
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed10.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (9 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice10.counted _ (by decide : 24 ≤ 27)
end Research6969.EarlyJoinBridgeHighDispatch10Band1
end Z6969Source1227

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band2
section Z6969Source1228
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band2
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed10.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (9 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice10.counted _ (by decide : 27 ≤ 27)
end Research6969.EarlyJoinBridgeHighDispatch10Band2
end Z6969Source1228

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band3
section Z6969Source1231
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (9:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1463 checked1463) <|
      join (entire cell1464 checked1464) <|
      entire cell1465 checked1465
  · exact
      join (entire cell1466 checked1466) <|
      join (needed ⟨0,by decide⟩) <|
      join (needed ⟨1,by decide⟩) <|
      join (needed ⟨2,by decide⟩) <|
      join (needed ⟨3,by decide⟩) <|
      join (needed ⟨4,by decide⟩) <|
      join (entire cell1467 checked1467) <|
      join (entire cell1468 checked1468) <|
      join (entire cell1469 checked1469) <|
      entire cell1470 checked1470
  · exact
      join (entire cell1471 checked1471) <|
      join (entire cell1472 checked1472) <|
      join (entire cell1473 checked1473) <|
      join (entire cell1474 checked1474) <|
      join (entire cell1475 checked1475) <|
      join (entire cell1476 checked1476) <|
      join (entire cell1477 checked1477) <|
      join (entire cell1478 checked1478) <|
      entire cell1479 checked1479
  · exact
      join (entire cell1480 checked1480) <|
      join (entire cell1481 checked1481) <|
      join (entire cell1482 checked1482) <|
      join (entire cell1483 checked1483) <|
      join (entire cell1484 checked1484) <|
      entire cell1485 checked1485
end Research6969.EarlyJoinBridgeHighDispatch10Band3
end Z6969Source1231

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band4
section Z6969Source1233
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (9:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1486 checked1486) <|
      entire cell1487 checked1487
  · exact
      join (entire cell1488 checked1488) <|
      join (needed ⟨5,by decide⟩) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (needed ⟨9,by decide⟩) <|
      join (entire cell1489 checked1489) <|
      join (entire cell1490 checked1490) <|
      join (entire cell1491 checked1491) <|
      entire cell1492 checked1492
  · exact
      join (entire cell1493 checked1493) <|
      join (entire cell1494 checked1494) <|
      join (entire cell1495 checked1495) <|
      join (entire cell1496 checked1496) <|
      join (entire cell1497 checked1497) <|
      join (entire cell1498 checked1498) <|
      join (entire cell1499 checked1499) <|
      join (entire cell1500 checked1500) <|
      join (entire cell1501 checked1501) <|
      entire cell1502 checked1502
  · exact
      join (entire cell1503 checked1503) <|
      join (entire cell1504 checked1504) <|
      join (entire cell1505 checked1505) <|
      join (entire cell1506 checked1506) <|
      join (entire cell1507 checked1507) <|
      entire cell1508 checked1508
end Research6969.EarlyJoinBridgeHighDispatch10Band4
end Z6969Source1233

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band5
section Z6969Source1234
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (9:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1509 checked1509) <|
      entire cell1510 checked1510
  · exact
      join (entire cell1511 checked1511) <|
      join (needed ⟨10,by decide⟩) <|
      join (needed ⟨11,by decide⟩) <|
      join (needed ⟨12,by decide⟩) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (entire cell1512 checked1512) <|
      join (entire cell1513 checked1513) <|
      join (entire cell1514 checked1514) <|
      join (entire cell1515 checked1515) <|
      entire cell1516 checked1516
  · exact
      join (entire cell1517 checked1517) <|
      join (entire cell1518 checked1518) <|
      join (entire cell1519 checked1519) <|
      join (entire cell1520 checked1520) <|
      join (entire cell1521 checked1521) <|
      join (entire cell1522 checked1522) <|
      join (entire cell1523 checked1523) <|
      join (entire cell1524 checked1524) <|
      join (entire cell1525 checked1525) <|
      entire cell1526 checked1526
end Research6969.EarlyJoinBridgeHighDispatch10Band5
end Z6969Source1234

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band6
section Z6969Source1236
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (9:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1528 EarlyJoinBridgeWholeRows.checked1528
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (9:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1527 EarlyJoinBridgeWholeRows.checked1527
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (9:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1533 EarlyJoinBridgeWholeRows.checked1533
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Done (9:Fin 18) ⟨50,63,10,2,49,some 64⟩:=needed ⟨20,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41:Done (9:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1532 EarlyJoinBridgeWholeRows.checked1532
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33:Done (9:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1531 EarlyJoinBridgeWholeRows.checked1531
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (9:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1530 EarlyJoinBridgeWholeRows.checked1530
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Done (9:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨19,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Done (9:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨18,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Done (9:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨17,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Done (9:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨16,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Done (9:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨15,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (9:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1529 EarlyJoinBridgeWholeRows.checked1529
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_129:Done (9:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1544 EarlyJoinBridgeWholeRows.checked1544
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (9:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1543 EarlyJoinBridgeWholeRows.checked1543
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (9:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (9:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1542 EarlyJoinBridgeWholeRows.checked1542
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33:Done (9:Fin 18) ⟨50,63,10,3,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1541 EarlyJoinBridgeWholeRows.checked1541
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 33:=join (leaf3_33) (tail3_41 needed)
private theorem leaf3_25:Done (9:Fin 18) ⟨50,63,10,3,25,some 32⟩:=
  EarlyJoinBridgeNormalRoute.splitSeed 31 (entire EarlyJoinBridgeWholeRows.cell1540 EarlyJoinBridgeWholeRows.checked1540) (entire EarlyJoinBridgeWholeRows.cell1540b EarlyJoinBridgeWholeRows.checked1540b)
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21:Done (9:Fin 18) ⟨50,63,10,3,21,some 24⟩:=entire EarlyJoinBridgeWholeRows.cell1539 EarlyJoinBridgeWholeRows.checked1539
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17:Done (9:Fin 18) ⟨50,63,10,3,17,some 20⟩:=entire EarlyJoinBridgeWholeRows.cell1538 EarlyJoinBridgeWholeRows.checked1538
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (9:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinBridgeWholeRows.cell1537 EarlyJoinBridgeWholeRows.checked1537
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_9:Done (9:Fin 18) ⟨50,63,10,3,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1536 EarlyJoinBridgeWholeRows.checked1536
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (9:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1535 EarlyJoinBridgeWholeRows.checked1535
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (9:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1534 EarlyJoinBridgeWholeRows.checked1534
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed10.Required):Tail (9:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (9:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch10Band6
end Z6969Source1236

-- Source: Research6969.EarlyJoinBridgeHighDispatch10Band7
section Z6969Source1237
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch10Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed10.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (9:Fin 18) 64 650 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1545 checked1545) <|
      entire cell1546 checked1546
  · exact
      join (entire cell1547 checked1547) <|
      join (needed ⟨21,by decide⟩) <|
      join (needed ⟨22,by decide⟩) <|
      join (needed ⟨23,by decide⟩) <|
      join (needed ⟨24,by decide⟩) <|
      join (needed ⟨25,by decide⟩) <|
      join (needed ⟨26,by decide⟩) <|
      join (needed ⟨27,by decide⟩) <|
      join (needed ⟨28,by decide⟩) <|
      join (needed ⟨29,by decide⟩) <|
      entire cell1548 checked1548
end Research6969.EarlyJoinBridgeHighDispatch10Band7
end Z6969Source1237

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed10
section Z6969Source1238
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed10
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed10.Required) (s:State (9:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (9:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 9+savedRescueGrade 9) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch10Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch10Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed10
end Z6969Source1238

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed11
section Z6969Source1239
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed11
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 64⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 24⟩,⟨64,654,12,2,25,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 40⟩,⟨64,654,12,2,41,some 48⟩,⟨64,654,12,2,49,some 56⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (10:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed11
end Z6969Source1239

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice11
section Z6969Source1240
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice11
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 28) : Done (10 : Fin 18) r := by
  apply small r 28 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (10 : Fin 18) = 11 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill11
end Research6969.EarlyJoinBridgeSharedGradeInvoice11
end Z6969Source1240

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band0
section Z6969Source1241
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed11.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (10 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice11.counted _ (by decide : 22 ≤ 28)
end Research6969.EarlyJoinBridgeHighDispatch11Band0
end Z6969Source1241

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band1
section Z6969Source1242
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed11.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (10 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice11.counted _ (by decide : 24 ≤ 28)
end Research6969.EarlyJoinBridgeHighDispatch11Band1
end Z6969Source1242

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band2
section Z6969Source1243
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band2
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed11.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (10 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice11.counted _ (by decide : 27 ≤ 28)
end Research6969.EarlyJoinBridgeHighDispatch11Band2
end Z6969Source1243

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band3
section Z6969Source1246
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (10:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1614 checked1614) <|
      join (entire cell1615 checked1615) <|
      entire cell1616 checked1616
  · exact
      join (entire cell1617 checked1617) <|
      join (needed ⟨0,by decide⟩) <|
      join (needed ⟨1,by decide⟩) <|
      join (needed ⟨2,by decide⟩) <|
      join (needed ⟨3,by decide⟩) <|
      join (entire cell1618 checked1618) <|
      join (entire cell1619 checked1619) <|
      join (entire cell1620 checked1620) <|
      entire cell1621 checked1621
  · exact
      join (entire cell1622 checked1622) <|
      join (entire cell1623 checked1623) <|
      join (entire cell1624 checked1624) <|
      join (entire cell1625 checked1625) <|
      join (entire cell1626 checked1626) <|
      join (entire cell1627 checked1627) <|
      join (entire cell1628 checked1628) <|
      join (entire cell1629 checked1629) <|
      entire cell1630 checked1630
  · exact
      join (entire cell1631 checked1631) <|
      join (entire cell1632 checked1632) <|
      join (entire cell1633 checked1633) <|
      join (entire cell1634 checked1634) <|
      join (entire cell1635 checked1635) <|
      entire cell1636 checked1636
end Research6969.EarlyJoinBridgeHighDispatch11Band3
end Z6969Source1246

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band4
section Z6969Source1247
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (10:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1637 checked1637) <|
      entire cell1638 checked1638
  · exact
      join (entire cell1639 checked1639) <|
      join (needed ⟨4,by decide⟩) <|
      join (needed ⟨5,by decide⟩) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (entire cell1640 checked1640) <|
      join (entire cell1641 checked1641) <|
      join (entire cell1642 checked1642) <|
      entire cell1643 checked1643
  · exact
      join (entire cell1644 checked1644) <|
      join (entire cell1645 checked1645) <|
      join (entire cell1646 checked1646) <|
      join (entire cell1647 checked1647) <|
      join (entire cell1648 checked1648) <|
      join (entire cell1649 checked1649) <|
      join (entire cell1650 checked1650) <|
      join (entire cell1651 checked1651) <|
      join (entire cell1652 checked1652) <|
      entire cell1653 checked1653
  · exact
      join (entire cell1654 checked1654) <|
      join (entire cell1655 checked1655) <|
      join (entire cell1656 checked1656) <|
      join (entire cell1657 checked1657) <|
      join (entire cell1658 checked1658) <|
      entire cell1659 checked1659
end Research6969.EarlyJoinBridgeHighDispatch11Band4
end Z6969Source1247

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band5
section Z6969Source1249
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (10:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1660 checked1660) <|
      entire cell1661 checked1661
  · exact
      join (entire cell1662 checked1662) <|
      join (needed ⟨8,by decide⟩) <|
      join (needed ⟨9,by decide⟩) <|
      join (needed ⟨10,by decide⟩) <|
      join (needed ⟨11,by decide⟩) <|
      join (entire cell1663 checked1663) <|
      join (entire cell1664 checked1664) <|
      join (entire cell1665 checked1665) <|
      join (entire cell1666 checked1666) <|
      entire cell1667 checked1667
  · exact
      join (entire cell1668 checked1668) <|
      join (entire cell1669 checked1669) <|
      join (entire cell1670 checked1670) <|
      join (entire cell1671 checked1671) <|
      join (entire cell1672 checked1672) <|
      join (entire cell1673 checked1673) <|
      join (entire cell1674 checked1674) <|
      join (entire cell1675 checked1675) <|
      join (entire cell1676 checked1676) <|
      entire cell1677 checked1677
end Research6969.EarlyJoinBridgeHighDispatch11Band5
end Z6969Source1249

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band6
section Z6969Source1250
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (10:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1679 EarlyJoinBridgeWholeRows.checked1679
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (10:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1678 EarlyJoinBridgeWholeRows.checked1678
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (10:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1683 EarlyJoinBridgeWholeRows.checked1683
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,49,some 64⟩:=needed ⟨16,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_33:Done (10:Fin 18) ⟨50,63,10,2,33,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1682 EarlyJoinBridgeWholeRows.checked1682
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29:Done (10:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1681 EarlyJoinBridgeWholeRows.checked1681
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨15,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨14,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨13,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨12,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_0:Done (10:Fin 18) ⟨50,63,10,2,0,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1680 EarlyJoinBridgeWholeRows.checked1680
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_13 needed)
private theorem leaf3_129:Done (10:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1693 EarlyJoinBridgeWholeRows.checked1693
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (10:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1692 EarlyJoinBridgeWholeRows.checked1692
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (10:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (10:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1691 EarlyJoinBridgeWholeRows.checked1691
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33:Done (10:Fin 18) ⟨50,63,10,3,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1690 EarlyJoinBridgeWholeRows.checked1690
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 33:=join (leaf3_33) (tail3_41 needed)
private theorem leaf3_25:Done (10:Fin 18) ⟨50,63,10,3,25,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1689 EarlyJoinBridgeWholeRows.checked1689
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21:Done (10:Fin 18) ⟨50,63,10,3,21,some 24⟩:=entire EarlyJoinBridgeWholeRows.cell1688 EarlyJoinBridgeWholeRows.checked1688
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17:Done (10:Fin 18) ⟨50,63,10,3,17,some 20⟩:=entire EarlyJoinBridgeWholeRows.cell1687 EarlyJoinBridgeWholeRows.checked1687
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (10:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinBridgeWholeRows.cell1686 EarlyJoinBridgeWholeRows.checked1686
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_4:Done (10:Fin 18) ⟨50,63,10,3,4,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1685 EarlyJoinBridgeWholeRows.checked1685
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_13 needed)
private theorem leaf3_0:Done (10:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1684 EarlyJoinBridgeWholeRows.checked1684
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (10:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch11Band6
end Z6969Source1250

-- Source: Research6969.EarlyJoinBridgeHighDispatch11Band7
section Z6969Source1253
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch11Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (10:Fin 18) 64 654 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1694 checked1694) <|
      entire cell1695 checked1695
  · exact
      join (entire cell1696 checked1696) <|
      join (needed ⟨17,by decide⟩) <|
      join (needed ⟨18,by decide⟩) <|
      join (needed ⟨19,by decide⟩) <|
      join (needed ⟨20,by decide⟩) <|
      join (needed ⟨21,by decide⟩) <|
      join (needed ⟨22,by decide⟩) <|
      join (needed ⟨23,by decide⟩) <|
      join (needed ⟨24,by decide⟩) <|
      join (needed ⟨25,by decide⟩) <|
      entire cell1697 checked1697
end Research6969.EarlyJoinBridgeHighDispatch11Band7
end Z6969Source1253

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed11
section Z6969Source1254
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed11
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed11.Required) (s:State (10:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (10:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 10+savedRescueGrade 10) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch11Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch11Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed11
end Z6969Source1254
