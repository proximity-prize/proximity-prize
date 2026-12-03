import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes8
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows19_e591767b2c4f911f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatchSeed10
section Z6969Source1238
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed10
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed10.Required) (s:State (9:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (9:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 9+savedRescueGrade 9) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch10Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch10Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed10
end Z6969Source1238

-- Source: Research6969.EarlyJoinHighPendingSeed11
section Z6969Source1239
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed11
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 64⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 24⟩,⟨64,654,12,2,25,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 40⟩,⟨64,654,12,2,41,some 48⟩,⟨64,654,12,2,49,some 56⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (10:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed11
end Z6969Source1239

-- Source: Research6969.EarlyJoinSharedGradeInvoice11
section Z6969Source1240
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice11
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 28) : Done (10 : Fin 18) r := by
  apply small r 28 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (10 : Fin 18) = 11 from rfl]
  exact EarlyJoinExtendedBills.bill11
end Research6969.EarlyJoinSharedGradeInvoice11
end Z6969Source1240

-- Source: Research6969.EarlyJoinHighDispatch11Band0
section Z6969Source1241
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed11.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (10 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice11.counted _ (by decide : 22 ≤ 28)
end Research6969.EarlyJoinHighDispatch11Band0
end Z6969Source1241

-- Source: Research6969.EarlyJoinHighDispatch11Band1
section Z6969Source1242
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed11.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (10 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice11.counted _ (by decide : 24 ≤ 28)
end Research6969.EarlyJoinHighDispatch11Band1
end Z6969Source1242

-- Source: Research6969.EarlyJoinHighDispatch11Band2
section Z6969Source1243
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band2
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed11.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (10 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinSharedGradeInvoice11.counted _ (by decide : 27 ≤ 28)
end Research6969.EarlyJoinHighDispatch11Band2
end Z6969Source1243

-- Source: Research6969.EarlyJoinHighDispatch11Band3
section Z6969Source1246
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch11Band3
end Z6969Source1246

-- Source: Research6969.EarlyJoinHighDispatch11Band4
section Z6969Source1247
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch11Band4
end Z6969Source1247

-- Source: Research6969.EarlyJoinHighDispatch11Band5
section Z6969Source1249
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch11Band5
end Z6969Source1249

-- Source: Research6969.EarlyJoinHighDispatch11Band6
section Z6969Source1250
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (10:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell1679 EarlyJoinWholeRows.checked1679
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (10:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1678 EarlyJoinWholeRows.checked1678
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (10:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell1683 EarlyJoinWholeRows.checked1683
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,49,some 64⟩:=needed ⟨16,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_33:Done (10:Fin 18) ⟨50,63,10,2,33,some 48⟩:=entire EarlyJoinWholeRows.cell1682 EarlyJoinWholeRows.checked1682
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29:Done (10:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell1681 EarlyJoinWholeRows.checked1681
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨15,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨14,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨13,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed11.Required):Done (10:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨12,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_0:Done (10:Fin 18) ⟨50,63,10,2,0,some 12⟩:=entire EarlyJoinWholeRows.cell1680 EarlyJoinWholeRows.checked1680
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_13 needed)
private theorem leaf3_129:Done (10:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinWholeRows.cell1693 EarlyJoinWholeRows.checked1693
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (10:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinWholeRows.cell1692 EarlyJoinWholeRows.checked1692
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (10:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (10:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinWholeRows.cell1691 EarlyJoinWholeRows.checked1691
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33:Done (10:Fin 18) ⟨50,63,10,3,33,some 40⟩:=entire EarlyJoinWholeRows.cell1690 EarlyJoinWholeRows.checked1690
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 33:=join (leaf3_33) (tail3_41 needed)
private theorem leaf3_25:Done (10:Fin 18) ⟨50,63,10,3,25,some 32⟩:=entire EarlyJoinWholeRows.cell1689 EarlyJoinWholeRows.checked1689
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21:Done (10:Fin 18) ⟨50,63,10,3,21,some 24⟩:=entire EarlyJoinWholeRows.cell1688 EarlyJoinWholeRows.checked1688
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17:Done (10:Fin 18) ⟨50,63,10,3,17,some 20⟩:=entire EarlyJoinWholeRows.cell1687 EarlyJoinWholeRows.checked1687
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (10:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinWholeRows.cell1686 EarlyJoinWholeRows.checked1686
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_4:Done (10:Fin 18) ⟨50,63,10,3,4,some 12⟩:=entire EarlyJoinWholeRows.cell1685 EarlyJoinWholeRows.checked1685
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_13 needed)
private theorem leaf3_0:Done (10:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1684 EarlyJoinWholeRows.checked1684
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed11.Required):Tail (10:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (10:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch11Band6
end Z6969Source1250

-- Source: Research6969.EarlyJoinHighDispatch11Band7
section Z6969Source1253
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch11Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed11.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinHighDispatch11Band7
end Z6969Source1253

-- Source: Research6969.EarlyJoinHighDispatchSeed11
section Z6969Source1254
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed11
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed11.Required) (s:State (10:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (10:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 10+savedRescueGrade 10) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch11Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch11Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed11
end Z6969Source1254
