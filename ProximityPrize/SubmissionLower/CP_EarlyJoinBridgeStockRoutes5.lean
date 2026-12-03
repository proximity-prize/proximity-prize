import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes4
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeWholeRows6_7c9235fff5fe4af0

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHighPendingSeed12
section Z6969Source1255
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed12
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 64⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 24⟩,⟨64,654,12,2,25,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 40⟩,⟨64,654,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (11:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed12
end Z6969Source1255

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice12
section Z6969Source1256
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice12
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 28) : Done (11 : Fin 18) r := by
  apply small r 28 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (11 : Fin 18) = 12 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill12
end Research6969.EarlyJoinBridgeSharedGradeInvoice12
end Z6969Source1256

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band0
section Z6969Source1257
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed12.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (11 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice12.counted _ (by decide : 22 ≤ 28)
end Research6969.EarlyJoinBridgeHighDispatch12Band0
end Z6969Source1257

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band1
section Z6969Source1258
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed12.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (11 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice12.counted _ (by decide : 24 ≤ 28)
end Research6969.EarlyJoinBridgeHighDispatch12Band1
end Z6969Source1258

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band2
section Z6969Source1259
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band2
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed12.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (11 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice12.counted _ (by decide : 27 ≤ 28)
end Research6969.EarlyJoinBridgeHighDispatch12Band2
end Z6969Source1259

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band3
section Z6969Source1261
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (11:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1762 checked1762) <|
      join (entire cell1763 checked1763) <|
      entire cell1764 checked1764
  · exact
      join (entire cell1765 checked1765) <|
      join (needed ⟨0,by decide⟩) <|
      join (needed ⟨1,by decide⟩) <|
      join (needed ⟨2,by decide⟩) <|
      join (entire cell1766 checked1766) <|
      join (entire cell1767 checked1767) <|
      join (entire cell1768 checked1768) <|
      join (entire cell1769 checked1769) <|
      entire cell1770 checked1770
  · exact
      join (entire cell1771 checked1771) <|
      join (entire cell1772 checked1772) <|
      join (entire cell1773 checked1773) <|
      join (entire cell1774 checked1774) <|
      join (entire cell1775 checked1775) <|
      join (entire cell1776 checked1776) <|
      join (entire cell1777 checked1777) <|
      entire cell1778 checked1778
  · exact
      join (entire cell1779 checked1779) <|
      join (entire cell1780 checked1780) <|
      join (entire cell1781 checked1781) <|
      join (entire cell1782 checked1782) <|
      entire cell1783 checked1783
end Research6969.EarlyJoinBridgeHighDispatch12Band3
end Z6969Source1261

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band4
section Z6969Source1263
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (11:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1784 checked1784) <|
      entire cell1785 checked1785
  · exact
      join (entire cell1786 checked1786) <|
      join (needed ⟨3,by decide⟩) <|
      join (needed ⟨4,by decide⟩) <|
      join (needed ⟨5,by decide⟩) <|
      join (entire cell1787 checked1787) <|
      join (entire cell1788 checked1788) <|
      join (entire cell1789 checked1789) <|
      join (entire cell1790 checked1790) <|
      entire cell1791 checked1791
  · exact
      join (entire cell1792 checked1792) <|
      join (entire cell1793 checked1793) <|
      join (entire cell1794 checked1794) <|
      join (entire cell1795 checked1795) <|
      join (entire cell1796 checked1796) <|
      join (entire cell1797 checked1797) <|
      join (entire cell1798 checked1798) <|
      join (entire cell1799 checked1799) <|
      entire cell1800 checked1800
  · exact
      join (entire cell1801 checked1801) <|
      join (entire cell1802 checked1802) <|
      join (entire cell1803 checked1803) <|
      join (entire cell1804 checked1804) <|
      join (entire cell1805 checked1805) <|
      entire cell1806 checked1806
end Research6969.EarlyJoinBridgeHighDispatch12Band4
end Z6969Source1263

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band5
section Z6969Source1264
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (11:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1807 checked1807) <|
      entire cell1808 checked1808
  · exact
      join (entire cell1809 checked1809) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (entire cell1810 checked1810) <|
      join (entire cell1811 checked1811) <|
      join (entire cell1812 checked1812) <|
      join (entire cell1813 checked1813) <|
      entire cell1814 checked1814
  · exact
      join (entire cell1815 checked1815) <|
      join (entire cell1816 checked1816) <|
      join (entire cell1817 checked1817) <|
      join (entire cell1818 checked1818) <|
      join (entire cell1819 checked1819) <|
      join (entire cell1820 checked1820) <|
      join (entire cell1821 checked1821) <|
      join (entire cell1822 checked1822) <|
      entire cell1823 checked1823
end Research6969.EarlyJoinBridgeHighDispatch12Band5
end Z6969Source1264

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band6
section Z6969Source1266
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (11:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1825 EarlyJoinBridgeWholeRows.checked1825
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (11:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1824 EarlyJoinBridgeWholeRows.checked1824
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (11:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1829 EarlyJoinBridgeWholeRows.checked1829
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,49,some 64⟩:=needed ⟨13,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41:Done (11:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1828 EarlyJoinBridgeWholeRows.checked1828
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_29:Done (11:Fin 18) ⟨50,63,10,2,29,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1827 EarlyJoinBridgeWholeRows.checked1827
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_41 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨12,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨11,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨10,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨9,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_0:Done (11:Fin 18) ⟨50,63,10,2,0,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1826 EarlyJoinBridgeWholeRows.checked1826
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_13 needed)
private theorem leaf3_129:Done (11:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1839 EarlyJoinBridgeWholeRows.checked1839
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (11:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1838 EarlyJoinBridgeWholeRows.checked1838
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (11:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (11:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1837 EarlyJoinBridgeWholeRows.checked1837
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33:Done (11:Fin 18) ⟨50,63,10,3,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1836 EarlyJoinBridgeWholeRows.checked1836
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 33:=join (leaf3_33) (tail3_41 needed)
private theorem leaf3_25:Done (11:Fin 18) ⟨50,63,10,3,25,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1835 EarlyJoinBridgeWholeRows.checked1835
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21:Done (11:Fin 18) ⟨50,63,10,3,21,some 24⟩:=entire EarlyJoinBridgeWholeRows.cell1834 EarlyJoinBridgeWholeRows.checked1834
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17:Done (11:Fin 18) ⟨50,63,10,3,17,some 20⟩:=entire EarlyJoinBridgeWholeRows.cell1833 EarlyJoinBridgeWholeRows.checked1833
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (11:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinBridgeWholeRows.cell1832 EarlyJoinBridgeWholeRows.checked1832
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_4:Done (11:Fin 18) ⟨50,63,10,3,4,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1831 EarlyJoinBridgeWholeRows.checked1831
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_13 needed)
private theorem leaf3_0:Done (11:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1830 EarlyJoinBridgeWholeRows.checked1830
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (11:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch12Band6
end Z6969Source1266

-- Source: Research6969.EarlyJoinBridgeHighDispatch12Band7
section Z6969Source1267
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch12Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (11:Fin 18) 64 654 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1840 checked1840) <|
      entire cell1841 checked1841
  · exact
      join (entire cell1842 checked1842) <|
      join (needed ⟨14,by decide⟩) <|
      join (needed ⟨15,by decide⟩) <|
      join (needed ⟨16,by decide⟩) <|
      join (needed ⟨17,by decide⟩) <|
      join (needed ⟨18,by decide⟩) <|
      join (needed ⟨19,by decide⟩) <|
      join (entire cell1843 checked1843) <|
      join (needed ⟨20,by decide⟩) <|
      entire cell1844 checked1844
end Research6969.EarlyJoinBridgeHighDispatch12Band7
end Z6969Source1267

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed12
section Z6969Source1268
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed12
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed12.Required) (s:State (11:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (11:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 11+savedRescueGrade 11) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch12Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch12Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed12
end Z6969Source1268

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed13
section Z6969Source1269
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed13
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨64,591,12,2,13,some 16⟩,⟨64,591,12,2,17,some 20⟩,⟨64,591,12,2,21,some 24⟩,⟨64,591,12,2,25,some 28⟩,⟨64,591,12,2,29,some 32⟩,⟨64,591,12,2,33,some 40⟩,⟨64,591,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (12:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed13
end Z6969Source1269

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice13
section Z6969Source1270
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice13
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 29) : Done (12 : Fin 18) r := by
  apply small r 29 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (12 : Fin 18) = 13 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill13
end Research6969.EarlyJoinBridgeSharedGradeInvoice13
end Z6969Source1270

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band0
section Z6969Source1271
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed13.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (12 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice13.counted _ (by decide : 22 ≤ 29)
end Research6969.EarlyJoinBridgeHighDispatch13Band0
end Z6969Source1271

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band1
section Z6969Source1272
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed13.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (12 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice13.counted _ (by decide : 24 ≤ 29)
end Research6969.EarlyJoinBridgeHighDispatch13Band1
end Z6969Source1272

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band2
section Z6969Source1273
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band2
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed13.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (12 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice13.counted _ (by decide : 27 ≤ 29)
end Research6969.EarlyJoinBridgeHighDispatch13Band2
end Z6969Source1273

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band3
section Z6969Source1276
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (12:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1907 checked1907) <|
      join (entire cell1908 checked1908) <|
      entire cell1909 checked1909
  · exact
      join (entire cell1910 checked1910) <|
      join (needed ⟨0,by decide⟩) <|
      join (needed ⟨1,by decide⟩) <|
      join (needed ⟨2,by decide⟩) <|
      join (entire cell1911 checked1911) <|
      join (entire cell1912 checked1912) <|
      join (entire cell1913 checked1913) <|
      entire cell1914 checked1914
  · exact
      join (entire cell1915 checked1915) <|
      join (entire cell1916 checked1916) <|
      join (entire cell1917 checked1917) <|
      join (entire cell1918 checked1918) <|
      join (entire cell1919 checked1919) <|
      join (entire cell1920 checked1920) <|
      entire cell1921 checked1921
  · exact
      join (entire cell1922 checked1922) <|
      join (entire cell1923 checked1923) <|
      join (entire cell1924 checked1924) <|
      join (entire cell1925 checked1925) <|
      entire cell1926 checked1926
end Research6969.EarlyJoinBridgeHighDispatch13Band3
end Z6969Source1276

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band4
section Z6969Source1277
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (12:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1927 checked1927) <|
      entire cell1928 checked1928
  · exact
      join (entire cell1929 checked1929) <|
      join (needed ⟨3,by decide⟩) <|
      join (needed ⟨4,by decide⟩) <|
      join (needed ⟨5,by decide⟩) <|
      join (entire cell1930 checked1930) <|
      join (entire cell1931 checked1931) <|
      join (entire cell1932 checked1932) <|
      join (entire cell1933 checked1933) <|
      entire cell1934 checked1934
  · exact
      join (entire cell1935 checked1935) <|
      join (entire cell1936 checked1936) <|
      join (entire cell1937 checked1937) <|
      join (entire cell1938 checked1938) <|
      join (entire cell1939 checked1939) <|
      join (entire cell1940 checked1940) <|
      join (entire cell1941 checked1941) <|
      entire cell1942 checked1942
  · exact
      join (entire cell1943 checked1943) <|
      join (entire cell1944 checked1944) <|
      join (entire cell1945 checked1945) <|
      join (entire cell1946 checked1946) <|
      entire cell1947 checked1947
end Research6969.EarlyJoinBridgeHighDispatch13Band4
end Z6969Source1277

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band5
section Z6969Source1279
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (12:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1948 checked1948) <|
      entire cell1949 checked1949
  · exact
      join (entire cell1950 checked1950) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (entire cell1951 checked1951) <|
      join (entire cell1952 checked1952) <|
      join (entire cell1953 checked1953) <|
      join (entire cell1954 checked1954) <|
      entire cell1955 checked1955
  · exact
      join (entire cell1956 checked1956) <|
      join (entire cell1957 checked1957) <|
      join (entire cell1958 checked1958) <|
      join (entire cell1959 checked1959) <|
      join (entire cell1960 checked1960) <|
      join (entire cell1961 checked1961) <|
      join (entire cell1962 checked1962) <|
      entire cell1963 checked1963
end Research6969.EarlyJoinBridgeHighDispatch13Band5
end Z6969Source1279

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band6
section Z6969Source1280
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (12:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1965 EarlyJoinBridgeWholeRows.checked1965
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (12:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1964 EarlyJoinBridgeWholeRows.checked1964
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (12:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1971 EarlyJoinBridgeWholeRows.checked1971
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49:Done (12:Fin 18) ⟨50,63,10,2,49,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell1970 EarlyJoinBridgeWholeRows.checked1970
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 49:=join (leaf2_49) (tail2_65 needed)
private theorem leaf2_41:Done (12:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1969 EarlyJoinBridgeWholeRows.checked1969
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_29:Done (12:Fin 18) ⟨50,63,10,2,29,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1968 EarlyJoinBridgeWholeRows.checked1968
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_41 needed)
private theorem leaf2_25:Done (12:Fin 18) ⟨50,63,10,2,25,some 28⟩:=entire EarlyJoinBridgeWholeRows.cell1967 EarlyJoinBridgeWholeRows.checked1967
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 25:=join (leaf2_25) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Done (12:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨11,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Done (12:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨10,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Done (12:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨9,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_0:Done (12:Fin 18) ⟨50,63,10,2,0,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1966 EarlyJoinBridgeWholeRows.checked1966
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_13 needed)
private theorem leaf3_129:Done (12:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1979 EarlyJoinBridgeWholeRows.checked1979
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (12:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1978 EarlyJoinBridgeWholeRows.checked1978
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (12:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (12:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1977 EarlyJoinBridgeWholeRows.checked1977
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_29:Done (12:Fin 18) ⟨50,63,10,3,29,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1976 EarlyJoinBridgeWholeRows.checked1976
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 29:=join (leaf3_29) (tail3_41 needed)
private theorem leaf3_21:Done (12:Fin 18) ⟨50,63,10,3,21,some 28⟩:=entire EarlyJoinBridgeWholeRows.cell1975 EarlyJoinBridgeWholeRows.checked1975
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_29 needed)
private theorem leaf3_13:Done (12:Fin 18) ⟨50,63,10,3,13,some 20⟩:=entire EarlyJoinBridgeWholeRows.cell1974 EarlyJoinBridgeWholeRows.checked1974
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_21 needed)
private theorem leaf3_4:Done (12:Fin 18) ⟨50,63,10,3,4,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1973 EarlyJoinBridgeWholeRows.checked1973
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_13 needed)
private theorem leaf3_0:Done (12:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1972 EarlyJoinBridgeWholeRows.checked1972
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed13.Required):Tail (12:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (12:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch13Band6
end Z6969Source1280

-- Source: Research6969.EarlyJoinBridgeHighDispatch13Band7
section Z6969Source1282
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch13Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed13.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (12:Fin 18) 64 591 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1980 checked1980) <|
      entire cell1981 checked1981
  · exact
      join (entire cell1982 checked1982) <|
      join (needed ⟨12,by decide⟩) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (needed ⟨15,by decide⟩) <|
      join (needed ⟨16,by decide⟩) <|
      join (needed ⟨17,by decide⟩) <|
      join (entire cell1983 checked1983) <|
      join (needed ⟨18,by decide⟩) <|
      entire cell1984 checked1984
end Research6969.EarlyJoinBridgeHighDispatch13Band7
end Z6969Source1282

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed13
section Z6969Source1283
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed13
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed13.Required) (s:State (12:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (12:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 12+savedRescueGrade 12) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch13Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch13Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed13
end Z6969Source1283

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed14
section Z6969Source1284
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed14
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨64,628,12,2,13,some 16⟩,⟨64,628,12,2,17,some 20⟩,⟨64,628,12,2,21,some 24⟩,⟨64,628,12,2,25,some 28⟩,⟨64,628,12,2,29,some 32⟩,⟨64,628,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (13:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed14
end Z6969Source1284

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice14
section Z6969Source1285
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice14
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 30) : Done (13 : Fin 18) r := by
  apply small r 30 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (13 : Fin 18) = 14 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill14
end Research6969.EarlyJoinBridgeSharedGradeInvoice14
end Z6969Source1285
