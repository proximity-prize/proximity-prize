import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes9
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows19_e591767b2c4f911f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighPendingSeed12
section Z6969Source1255
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed12
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 64⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 24⟩,⟨64,654,12,2,25,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 40⟩,⟨64,654,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (11:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed12
end Z6969Source1255

-- Source: Research6969.EarlyJoinSharedGradeInvoice12
section Z6969Source1256
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice12
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 28) : Done (11 : Fin 18) r := by
  apply small r 28 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (11 : Fin 18) = 12 from rfl]
  exact EarlyJoinExtendedBills.bill12
end Research6969.EarlyJoinSharedGradeInvoice12
end Z6969Source1256

-- Source: Research6969.EarlyJoinHighDispatch12Band0
section Z6969Source1257
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed12.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (11 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice12.counted _ (by decide : 22 ≤ 28)
end Research6969.EarlyJoinHighDispatch12Band0
end Z6969Source1257

-- Source: Research6969.EarlyJoinHighDispatch12Band1
section Z6969Source1258
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed12.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (11 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice12.counted _ (by decide : 24 ≤ 28)
end Research6969.EarlyJoinHighDispatch12Band1
end Z6969Source1258

-- Source: Research6969.EarlyJoinHighDispatch12Band2
section Z6969Source1259
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band2
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed12.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (11 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinSharedGradeInvoice12.counted _ (by decide : 27 ≤ 28)
end Research6969.EarlyJoinHighDispatch12Band2
end Z6969Source1259

-- Source: Research6969.EarlyJoinHighDispatch12Band3
section Z6969Source1261
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch12Band3
end Z6969Source1261

-- Source: Research6969.EarlyJoinHighDispatch12Band4
section Z6969Source1263
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch12Band4
end Z6969Source1263

-- Source: Research6969.EarlyJoinHighDispatch12Band5
section Z6969Source1264
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch12Band5
end Z6969Source1264

-- Source: Research6969.EarlyJoinHighDispatch12Band6
section Z6969Source1266
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (11:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell1825 EarlyJoinWholeRows.checked1825
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (11:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1824 EarlyJoinWholeRows.checked1824
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (11:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell1829 EarlyJoinWholeRows.checked1829
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,49,some 64⟩:=needed ⟨13,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41:Done (11:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinWholeRows.cell1828 EarlyJoinWholeRows.checked1828
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_29:Done (11:Fin 18) ⟨50,63,10,2,29,some 40⟩:=entire EarlyJoinWholeRows.cell1827 EarlyJoinWholeRows.checked1827
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_41 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨12,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨11,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨10,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed12.Required):Done (11:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨9,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_0:Done (11:Fin 18) ⟨50,63,10,2,0,some 12⟩:=entire EarlyJoinWholeRows.cell1826 EarlyJoinWholeRows.checked1826
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_13 needed)
private theorem leaf3_129:Done (11:Fin 18) ⟨50,63,10,3,129,none⟩:=entire EarlyJoinWholeRows.cell1839 EarlyJoinWholeRows.checked1839
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 129:=leaf3_129
private theorem leaf3_65:Done (11:Fin 18) ⟨50,63,10,3,65,some 128⟩:=entire EarlyJoinWholeRows.cell1838 EarlyJoinWholeRows.checked1838
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (11:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (11:Fin 18) ⟨50,63,10,3,41,some 48⟩:=entire EarlyJoinWholeRows.cell1837 EarlyJoinWholeRows.checked1837
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33:Done (11:Fin 18) ⟨50,63,10,3,33,some 40⟩:=entire EarlyJoinWholeRows.cell1836 EarlyJoinWholeRows.checked1836
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 33:=join (leaf3_33) (tail3_41 needed)
private theorem leaf3_25:Done (11:Fin 18) ⟨50,63,10,3,25,some 32⟩:=entire EarlyJoinWholeRows.cell1835 EarlyJoinWholeRows.checked1835
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21:Done (11:Fin 18) ⟨50,63,10,3,21,some 24⟩:=entire EarlyJoinWholeRows.cell1834 EarlyJoinWholeRows.checked1834
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17:Done (11:Fin 18) ⟨50,63,10,3,17,some 20⟩:=entire EarlyJoinWholeRows.cell1833 EarlyJoinWholeRows.checked1833
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (11:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinWholeRows.cell1832 EarlyJoinWholeRows.checked1832
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_4:Done (11:Fin 18) ⟨50,63,10,3,4,some 12⟩:=entire EarlyJoinWholeRows.cell1831 EarlyJoinWholeRows.checked1831
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_13 needed)
private theorem leaf3_0:Done (11:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1830 EarlyJoinWholeRows.checked1830
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed12.Required):Tail (11:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (11:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch12Band6
end Z6969Source1266

-- Source: Research6969.EarlyJoinHighDispatch12Band7
section Z6969Source1267
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch12Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed12.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinHighDispatch12Band7
end Z6969Source1267

-- Source: Research6969.EarlyJoinHighDispatchSeed12
section Z6969Source1268
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed12
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed12.Required) (s:State (11:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (11:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 11+savedRescueGrade 11) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch12Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch12Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed12
end Z6969Source1268

-- Source: Research6969.EarlyJoinHighPendingSeed13
section Z6969Source1269
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed13
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨64,591,12,2,13,some 16⟩,⟨64,591,12,2,17,some 20⟩,⟨64,591,12,2,21,some 24⟩,⟨64,591,12,2,25,some 28⟩,⟨64,591,12,2,29,some 32⟩,⟨64,591,12,2,33,some 40⟩,⟨64,591,12,2,49,some 64⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (12:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed13
end Z6969Source1269
