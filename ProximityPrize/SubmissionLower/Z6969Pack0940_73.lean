import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.Z6970StockReceiptIndex_73
import ProximityPrize.SubmissionLower.Z6970StockPairRoutes_73
import ProximityPrize.SubmissionLower.Z6969Pack0666_73
import ProximityPrize.SubmissionLower.Z6969Pack0934_73
import ProximityPrize.SubmissionLower.Z6969Pack0939_73
import ProximityPrize.SubmissionLower.Z6969Pack0938_73
import ProximityPrize.SubmissionLower.Z6969Pack0668_73
import ProximityPrize.SubmissionLower.Z6969Pack0682_73

set_option Elab.async false

-- Source: Research6969.HardFit1At150
section Z6969Source2639
set_option autoImplicit true
namespace Research6969.HardFit1At150
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route880 18)
theorem case150: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,15,some 15⟩:=PairRoute.start _ leaf0
private theorem allAxes34:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route880 1),
    (PairReceipts.route880 2),
    (PairReceipts.route880 3),
    (PairReceipts.route880 4),
    (PairReceipts.route880 5),
    (PairReceipts.route880 6),
    (PairReceipts.route880 7),
    (PairReceipts.route880 8),
    (PairReceipts.route880 9),
    (PairReceipts.route880 10),
    (PairReceipts.route880 11),
    (PairReceipts.route880 12),
    (PairReceipts.route880 13),
    (PairReceipts.route880 14),
    (PairReceipts.route880 15),
    (PairReceipts.route880 16),
    (PairReceipts.route880 17),
    trivial⟩)
theorem case151: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,16,some 16⟩:=PairRoute.start _ allAxes34
private theorem allAxes70:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route860 3),
    (PairReceipts.route860 4),
    (PairReceipts.route860 5),
    (PairReceipts.route860 6),
    (PairReceipts.route860 7),
    (PairReceipts.route860 8),
    (PairReceipts.route860 9),
    (PairReceipts.route860 10),
    (PairReceipts.route860 11),
    (PairReceipts.route860 12),
    (PairReceipts.route860 13),
    (PairReceipts.route860 14),
    (PairReceipts.route860 15),
    (PairReceipts.route860 16),
    (PairReceipts.route860 17),
    (PairReceipts.route860 18),
    (PairReceipts.route860 19),
    (PairReceipts.route880 0),
    trivial⟩)
theorem case152: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,17,some 17⟩:=PairRoute.start _ allAxes70
private theorem allAxes71:PairRoute.Done (0:Fin 18) ⟨⟨41,41,9,3,18,some 18⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 18 ⟨
    (PairReceipts.route860_2_ax 0), (PairReceipts.route860_2_ax 1), (PairReceipts.route860_2_ax 2),
    (PairReceipts.route860_2_ax 3), (PairReceipts.route860_2_ax 4), (PairReceipts.route860_2_ax 5),
    (PairReceipts.route860_2_ax 6), (PairReceipts.route860_2_ax 7), (PairReceipts.route860_2_ax 8),
    (PairReceipts.route860_2_ax 9), (PairReceipts.route860_2_ax 10), (PairReceipts.route860_2_ax 11),
    (PairReceipts.route860_2_ax 12), (PairReceipts.route860_2_ax 13), (PairReceipts.route860_2_ax 14),
    (PairReceipts.route860_2_ax 15), (PairReceipts.route860_2_ax 16), (PairReceipts.route860_2_ax 17),
    (PairReceipts.route860_2_ax 18), trivial⟩)
private def leaf71 := PairRoute.grade 41 allAxes71 (PairReceipts.route860 2)
theorem case153: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,18,some 18⟩:=PairRoute.start _ leaf71
private theorem allAxes111:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,19,some 19⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 19 ⟨
    (PairReceipts.route840 2),
    (PairReceipts.route840 3),
    (PairReceipts.route840 4),
    (PairReceipts.route840 5),
    (PairReceipts.route840 6),
    (PairReceipts.route840 7),
    (PairReceipts.route840 8),
    (PairReceipts.route840 9),
    (PairReceipts.route840 10),
    (PairReceipts.route840 11),
    (PairReceipts.route840 12),
    (PairReceipts.route840 13),
    (PairReceipts.route840 14),
    (PairReceipts.route840 15),
    (PairReceipts.route840 16),
    (PairReceipts.route840 17),
    (PairReceipts.route840 18),
    (PairReceipts.route840 19),
    (PairReceipts.route860 0),
    (PairReceipts.route860 1),
    trivial⟩)
theorem case154: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,19,some 19⟩:=PairRoute.start _ allAxes111
private theorem allAxes153:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,20,some 20⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 20 ⟨
    (PairReceipts.route820 1),
    (PairReceipts.route820 2),
    (PairReceipts.route820 3),
    (PairReceipts.route820 4),
    (PairReceipts.route820 5),
    (PairReceipts.route820 6),
    (PairReceipts.route820 7),
    (PairReceipts.route820 8),
    (PairReceipts.route820 9),
    (PairReceipts.route820 10),
    (PairReceipts.route820 11),
    (PairReceipts.route820 12),
    (PairReceipts.route820 13),
    (PairReceipts.route820 14),
    (PairReceipts.route820 15),
    (PairReceipts.route820 16),
    (PairReceipts.route820 17),
    (PairReceipts.route820 18),
    (PairReceipts.route820 19),
    (PairReceipts.route840 0),
    (PairReceipts.route840 1),
    trivial⟩)
theorem case155: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,20,some 20⟩:=PairRoute.start _ allAxes153
private theorem allAxes154:PairRoute.Done (0:Fin 18) ⟨⟨41,41,9,3,21,some 21⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 21 ⟨
    (PairReceipts.route820_0_ax 0), (PairReceipts.route820_0_ax 1), (PairReceipts.route820_0_ax 2),
    (PairReceipts.route820_0_ax 3), (PairReceipts.route820_0_ax 4), (PairReceipts.route820_0_ax 5),
    (PairReceipts.route820_0_ax 6), (PairReceipts.route820_0_ax 7), (PairReceipts.route820_0_ax 8),
    (PairReceipts.route820_0_ax 9), (PairReceipts.route820_0_ax 10), (PairReceipts.route820_0_ax 11),
    (PairReceipts.route820_0_ax 12), (PairReceipts.route820_0_ax 13), (PairReceipts.route820_0_ax 14),
    (PairReceipts.route820_0_ax 15), (PairReceipts.route820_0_ax 16), (PairReceipts.route820_0_ax 17),
    (PairReceipts.route820_0_ax 18), (PairReceipts.route820_0_ax 19), (PairReceipts.route820_0_ax 20),
    (PairReceipts.route820_0_ax 21), trivial⟩)
private def leaf154 := PairRoute.grade 41 allAxes154 (PairReceipts.route820 0)
theorem case156: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,21,some 21⟩:=PairRoute.start _ leaf154
private def leaf155 := (PairReceipts.route800 10)
theorem case157: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,22,some 22⟩:=PairRoute.start _ leaf155
private def leaf156 := (PairReceipts.route800 9)
theorem case158: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,23,some 24⟩:=PairRoute.start _ leaf156
private def leaf157 := (PairReceipts.route800 8)
theorem case159: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,25,some 26⟩:=PairRoute.start _ leaf157
end Research6969.HardFit1At150
end Z6969Source2639

-- Source: Research6969.PairReceipts036
section Z6969Source2640
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows720 : List StockPairs.Receipt := [
  ⟨⟨41,49,9,3,47,some 48,6,some 6,385787,[MeasuredChoices.test1141],[AxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,7,some 7,385787,[MeasuredChoices.test1141],[AxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,8,some 8,385787,[MeasuredChoices.test1141],[AxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,9,some 9,385787,[MeasuredChoices.test1141],[AxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,10,some 10,385787,[MeasuredChoices.test1141],[AxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,11,some 11,385787,[MeasuredChoices.test1141],[AxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,12,some 12,385787,[MeasuredChoices.test1141],[AxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,13,some 13,385787,[MeasuredChoices.test1141],[AxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,14,some 14,385787,[MeasuredChoices.test1141],[AxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,15,some 15,385787,[MeasuredChoices.test1141],[AxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,16,some 16,385787,[MeasuredChoices.test1141],[AxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,17,some 17,385787,[MeasuredChoices.test1141],[AxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,18,some 18,385787,[MeasuredChoices.test1141],[AxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,19,some 19,385787,[MeasuredChoices.test1141],[AxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,20,some 20,385787,[MeasuredChoices.test1141],[AxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,21,some 21,385787,[MeasuredChoices.test1141],[AxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,22,some 22,385787,[MeasuredChoices.test1141],[AxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,23,some 23,385787,[MeasuredChoices.test1141],[AxisChoices.test1844]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,24,some 24,385787,[MeasuredChoices.test1141],[AxisChoices.test1845]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,25,some 25,385787,[MeasuredChoices.test1141],[AxisChoices.test1845,AxisChoices.test1846]⟩,0,markedAxisWhole⟩]
private theorem paid720 : StockPairs.checked rows720 = true := by decide +kernel
theorem route720 (i : Fin 20) : (rows720.get i).Done :=
  StockPairs.doneAt paid720 i

end Research6969.PairReceipts
end Z6969Source2640

-- Source: Research6969.PairReceipts037
section Z6969Source2641
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows740 : List StockPairs.Receipt := [
  ⟨⟨41,49,9,3,47,some 48,26,some 26,385787,[MeasuredChoices.test1141],[AxisChoices.test1847]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,27,some 27,385787,[MeasuredChoices.test1141],[AxisChoices.test1848]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,28,some 28,385787,[MeasuredChoices.test1141],[AxisChoices.test1848,AxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,29,some 29,385787,[MeasuredChoices.test1141],[AxisChoices.test1848,AxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,30,some 30,385787,[MeasuredChoices.test1141],[AxisChoices.test1848,AxisChoices.test1851]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,31,some 31,385787,[MeasuredChoices.test1141],[AxisChoices.test1852]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,32,some 32,385787,[MeasuredChoices.test1141],[AxisChoices.test1853]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,33,some 33,385787,[MeasuredChoices.test1141],[AxisChoices.test1854]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,34,some 34,385787,[MeasuredChoices.test1141],[AxisChoices.test1854,AxisChoices.test1855]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,35,some 35,385787,[MeasuredChoices.test1141],[AxisChoices.test1854,AxisChoices.test1856]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,36,some 36,385787,[MeasuredChoices.test1141],[AxisChoices.test1854,AxisChoices.test1857]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,37,some 37,385787,[MeasuredChoices.test1141],[AxisChoices.test1857,AxisChoices.test1858]⟩,0,markedAxisWhole⟩]
private theorem paid740 : StockPairs.checked rows740 = true := by decide +kernel
theorem route740 (i : Fin 12) : (rows740.get i).Done :=
  StockPairs.doneAt paid740 i

def cell752:PairCell.Row:=⟨41,49,9,3,47,some 48,38,some 38,385787,[MeasuredChoices.test1141],[AxisChoices.test1859]⟩
theorem check752:(cell752.cap (0:Fin 18)).grade<cell752.lowerGrade-cell752.off:=by decide +kernel
def cell753:PairCell.Row:=⟨41,49,9,3,47,some 48,39,some 39,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check753:(cell753.cap (0:Fin 18)).grade<cell753.lowerGrade-cell753.off:=by decide +kernel
def cell754:PairCell.Row:=⟨41,49,9,3,47,some 48,40,some 40,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check754:(cell754.cap (0:Fin 18)).grade<cell754.lowerGrade-cell754.off:=by decide +kernel
def cell755:PairCell.Row:=⟨41,49,9,3,47,some 48,41,some 41,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check755:(cell755.cap (0:Fin 18)).grade<cell755.lowerGrade-cell755.off:=by decide +kernel
def cell756:PairCell.Row:=⟨41,49,9,3,47,some 48,42,some 42,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check756:(cell756.cap (0:Fin 18)).grade<cell756.lowerGrade-cell756.off:=by decide +kernel
def cell757:PairCell.Row:=⟨41,49,9,3,47,some 48,43,some 43,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check757:(cell757.cap (0:Fin 18)).grade<cell757.lowerGrade-cell757.off:=by decide +kernel
def cell758:PairCell.Row:=⟨41,49,9,3,47,some 48,44,some 44,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check758:(cell758.cap (0:Fin 18)).grade<cell758.lowerGrade-cell758.off:=by decide +kernel
def cell759:PairCell.Row:=⟨41,49,9,3,47,some 48,45,some 45,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check759:(cell759.cap (0:Fin 18)).grade<cell759.lowerGrade-cell759.off:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2641

-- Source: Research6969.PairReceipts038
section Z6969Source2642
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell760:PairCell.Row:=⟨41,49,9,3,47,some 48,46,some 46,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check760:(cell760.cap (0:Fin 18)).grade<cell760.lowerGrade-cell760.off:=by decide +kernel
def cell761:PairCell.Row:=⟨41,49,9,3,47,some 48,47,some 47,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check761:(cell761.cap (0:Fin 18)).grade<cell761.lowerGrade-cell761.off:=by decide +kernel
def cell762:PairCell.Row:=⟨41,49,9,3,47,some 48,48,some 48,385787,[MeasuredChoices.test1141],[AxisChoices.test1859,AxisChoices.test1860]⟩
theorem check762:(cell762.cap (0:Fin 18)).grade<cell762.lowerGrade-cell762.off:=by decide +kernel
private def rows763 : List StockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 46,0,some 0,385787,[MeasuredChoices.test1139],[AxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,1,some 1,385787,[MeasuredChoices.test1139],[AxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,2,some 2,385787,[MeasuredChoices.test1139],[AxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,3,some 3,385787,[MeasuredChoices.test1139],[AxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,4,some 4,385787,[MeasuredChoices.test1139],[AxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,5,some 5,385787,[MeasuredChoices.test1139],[AxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,6,some 6,385787,[MeasuredChoices.test1139],[AxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,7,some 7,385787,[MeasuredChoices.test1139],[AxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,8,some 8,385787,[MeasuredChoices.test1139],[AxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,9,some 9,385787,[MeasuredChoices.test1139],[AxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,10,some 10,385787,[MeasuredChoices.test1139],[AxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,11,some 11,385787,[MeasuredChoices.test1139],[AxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,12,some 12,385787,[MeasuredChoices.test1139],[AxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,13,some 13,385787,[MeasuredChoices.test1139],[AxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,14,some 14,385787,[MeasuredChoices.test1139],[AxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,15,some 15,385787,[MeasuredChoices.test1139],[AxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,16,some 16,385787,[MeasuredChoices.test1139],[AxisChoices.test1837]⟩,0,markedAxisWhole⟩]
private theorem paid763 : StockPairs.checked rows763 = true := by decide +kernel
theorem route763 (i : Fin 17) : (rows763.get i).Done :=
  StockPairs.doneAt paid763 i

end Research6969.PairReceipts
end Z6969Source2642

-- Source: Research6969.PairReceipts039
section Z6969Source2643
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows780 : List StockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 46,17,some 17,385787,[MeasuredChoices.test1139],[AxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,18,some 18,385787,[MeasuredChoices.test1139],[AxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,19,some 19,385787,[MeasuredChoices.test1139],[AxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,20,some 20,385787,[MeasuredChoices.test1139],[AxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,21,some 21,385787,[MeasuredChoices.test1139],[AxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,22,some 22,385787,[MeasuredChoices.test1139],[AxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,23,some 23,385787,[MeasuredChoices.test1139],[AxisChoices.test1844]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,24,some 24,385787,[MeasuredChoices.test1139],[AxisChoices.test1845]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,25,some 25,385787,[MeasuredChoices.test1139],[AxisChoices.test1845,AxisChoices.test1846]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,26,some 26,385787,[MeasuredChoices.test1139],[AxisChoices.test1847]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,27,some 27,385787,[MeasuredChoices.test1139],[AxisChoices.test1848]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,28,some 28,385787,[MeasuredChoices.test1139],[AxisChoices.test1848,AxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,29,some 29,385787,[MeasuredChoices.test1139],[AxisChoices.test1848,AxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,30,some 30,385787,[MeasuredChoices.test1139],[AxisChoices.test1848,AxisChoices.test1851]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,31,some 31,385787,[MeasuredChoices.test1139],[AxisChoices.test1852]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,32,some 32,385787,[MeasuredChoices.test1139],[AxisChoices.test1853]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,33,some 33,385787,[MeasuredChoices.test1139],[AxisChoices.test1854]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,34,some 34,385787,[MeasuredChoices.test1139],[AxisChoices.test1854,AxisChoices.test1855]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,35,some 35,385787,[MeasuredChoices.test1139],[AxisChoices.test1854,AxisChoices.test1856]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,36,some 36,385787,[MeasuredChoices.test1139],[AxisChoices.test1854,AxisChoices.test1857]⟩,0,markedAxisWhole⟩]
private theorem paid780 : StockPairs.checked rows780 = true := by decide +kernel
theorem route780 (i : Fin 20) : (rows780.get i).Done :=
  StockPairs.doneAt paid780 i

end Research6969.PairReceipts
end Z6969Source2643

-- Source: Research6969.HardFit1At160
section Z6969Source2644
set_option autoImplicit true
namespace Research6969.HardFit1At160
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route800 7)
theorem case160: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,27,some 28⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route800 6)
theorem case161: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,29,some 30⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route800 5)
theorem case162: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,31,some 32⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route800 4)
theorem case163: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,33,some 36⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route800 3)
theorem case164: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,37,some 40⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route800 2)
theorem case165: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,41,some 42⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route800 1)
theorem case166: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,43,some 44⟩:=PairRoute.start _ leaf6
private theorem allAxes100:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,45,some 46⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 46 ⟨
    (PairReceipts.route763 0),
    (PairReceipts.route763 1),
    (PairReceipts.route763 2),
    (PairReceipts.route763 3),
    (PairReceipts.route763 4),
    (PairReceipts.route763 5),
    (PairReceipts.route763 6),
    (PairReceipts.route763 7),
    (PairReceipts.route763 8),
    (PairReceipts.route763 9),
    (PairReceipts.route763 10),
    (PairReceipts.route763 11),
    (PairReceipts.route763 12),
    (PairReceipts.route763 13),
    (PairReceipts.route763 14),
    (PairReceipts.route763 15),
    (PairReceipts.route763 16),
    (PairReceipts.route780 0),
    (PairReceipts.route780 1),
    (PairReceipts.route780 2),
    (PairReceipts.route780 3),
    (PairReceipts.route780 4),
    (PairReceipts.route780 5),
    (PairReceipts.route780 6),
    (PairReceipts.route780 7),
    (PairReceipts.route780 8),
    (PairReceipts.route780 9),
    (PairReceipts.route780 10),
    (PairReceipts.route780 11),
    (PairReceipts.route780 12),
    (PairReceipts.route780 13),
    (PairReceipts.route780 14),
    (PairReceipts.route780 15),
    (PairReceipts.route780 16),
    (PairReceipts.route780 17),
    (PairReceipts.route780 18),
    (PairReceipts.route780 19),
    (PairReceipts.route800 0),
    PairLeaves.excluded PairReceipts.cell801 PairReceipts.check801 (none),
    PairLeaves.excluded PairReceipts.cell802 PairReceipts.check802 (none),
    PairLeaves.excluded PairReceipts.cell803 PairReceipts.check803 (none),
    PairLeaves.excluded PairReceipts.cell804 PairReceipts.check804 (none),
    PairLeaves.excluded PairReceipts.cell805 PairReceipts.check805 (none),
    PairLeaves.excluded PairReceipts.cell806 PairReceipts.check806 (none),
    PairLeaves.excluded PairReceipts.cell807 PairReceipts.check807 (none),
    PairLeaves.excluded PairReceipts.cell808 PairReceipts.check808 (none),
    PairLeaves.excluded PairReceipts.cell809 PairReceipts.check809 (none),
    trivial⟩)
theorem case167: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,45,some 46⟩:=PairRoute.start _ allAxes100
private theorem allAxes198:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,47,some 48⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 48 ⟨
    (PairReceipts.route702 12),
    (PairReceipts.route702 13),
    (PairReceipts.route702 14),
    (PairReceipts.route702 15),
    (PairReceipts.route702 16),
    (PairReceipts.route702 17),
    (PairReceipts.route720 0),
    (PairReceipts.route720 1),
    (PairReceipts.route720 2),
    (PairReceipts.route720 3),
    (PairReceipts.route720 4),
    (PairReceipts.route720 5),
    (PairReceipts.route720 6),
    (PairReceipts.route720 7),
    (PairReceipts.route720 8),
    (PairReceipts.route720 9),
    (PairReceipts.route720 10),
    (PairReceipts.route720 11),
    (PairReceipts.route720 12),
    (PairReceipts.route720 13),
    (PairReceipts.route720 14),
    (PairReceipts.route720 15),
    (PairReceipts.route720 16),
    (PairReceipts.route720 17),
    (PairReceipts.route720 18),
    (PairReceipts.route720 19),
    (PairReceipts.route740 0),
    (PairReceipts.route740 1),
    (PairReceipts.route740 2),
    (PairReceipts.route740 3),
    (PairReceipts.route740 4),
    (PairReceipts.route740 5),
    (PairReceipts.route740 6),
    (PairReceipts.route740 7),
    (PairReceipts.route740 8),
    (PairReceipts.route740 9),
    (PairReceipts.route740 10),
    (PairReceipts.route740 11),
    PairLeaves.excluded PairReceipts.cell752 PairReceipts.check752 (none),
    PairLeaves.excluded PairReceipts.cell753 PairReceipts.check753 (none),
    PairLeaves.excluded PairReceipts.cell754 PairReceipts.check754 (none),
    PairLeaves.excluded PairReceipts.cell755 PairReceipts.check755 (none),
    PairLeaves.excluded PairReceipts.cell756 PairReceipts.check756 (none),
    PairLeaves.excluded PairReceipts.cell757 PairReceipts.check757 (none),
    PairLeaves.excluded PairReceipts.cell758 PairReceipts.check758 (none),
    PairLeaves.excluded PairReceipts.cell759 PairReceipts.check759 (none),
    PairLeaves.excluded PairReceipts.cell760 PairReceipts.check760 (none),
    PairLeaves.excluded PairReceipts.cell761 PairReceipts.check761 (none),
    PairLeaves.excluded PairReceipts.cell762 PairReceipts.check762 (none),
    trivial⟩)
theorem case168: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,47,some 48⟩:=PairRoute.start _ allAxes198
private theorem leaf199:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,49,some 56⟩,0,none,385787,none⟩:=PairLeaves.three PairReceipts.cell5168 PairReceipts.check5168 (by decide) (none)
theorem case169: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,49,some 56⟩:=PairRoute.start _ leaf199
end Research6969.HardFit1At160
end Z6969Source2644

-- Source: Research6969.PairReceipts046
section Z6969Source2645
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def src843b : PhysicalWindow.Request :=
  ⟨⟨⟨2800,3907,854,72500⟩,665461916958720,6445344460182⟩,25,3,1,385787,19⟩
private theorem fit843b : TerminalWitness.Fits src843b 2378 2475 SpreadCatalogue.shape :=
  ⟨Research6969.PackedRanks.TerminalRanks72To75.rank72 72500, by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, rfl, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩
private theorem cover843b : PhysicalWindow.Cover (PhysicalWindow.Triangular src843b) 2475 2378 [2380, 2389, 2414, 2475] :=
  ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel),
   by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel),
   by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel),
   by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩
private def test843b : MeasuredBound.Test := ⟨src843b,.triangle,fit843b,⟨_,cover843b⟩⟩

private def src821_rows920_72 : PhysicalWindow.Request := ⟨⟨⟨2600,3628,793,74886⟩,532875289296896,4792991160379⟩,22,3,1,385787,17⟩
private theorem fit821_rows920_72 : TerminalWitness.Fits src821_rows920_72 2378 2475 SpreadCatalogue.shape := ⟨Research6969.PackedRanks.TerminalRanks52To55.rank53 74886, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩
private theorem cover821_rows920_72 : PhysicalWindow.Cover (PhysicalWindow.Triangular src821_rows920_72) 2475 2378 [2378, 2380, 2386, 2403, 2450, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
private def test821_rows920_72 : MeasuredBound.Test := ⟨src821_rows920_72,.triangle,fit821_rows920_72,⟨_,cover821_rows920_72⟩⟩
private def rows920 : List StockPairs.Receipt := [
  ⟨⟨50,63,10,2,4,some 8,0,none,257191,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,39,some 40,0,none,385787,[MeasuredChoices.test1105],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,37,some 38,0,none,385787,[MeasuredChoices.test1079],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,33,some 36,0,none,385787,[MeasuredChoices.test1029],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,31,some 32,0,none,385787,[MeasuredChoices.test1005],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,29,some 30,0,none,385787,[MeasuredChoices.test977],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,27,some 28,0,none,385787,[MeasuredChoices.test952],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,25,some 26,0,none,385787,[MeasuredChoices.test924],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,23,some 24,0,none,385787,[MeasuredChoices.test896],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,0,none,385787,[MeasuredChoices.test882],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,0,none,385787,[MeasuredChoices.test869],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,0,none,385787,[MeasuredChoices.test856],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,19,some 19,0,none,385787,[test843b],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,18,some 18,0,none,385787,[MeasuredChoices.test831],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,17,some 17,0,none,385787,[test821_rows920_72],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,16,some 16,0,none,385787,[MeasuredChoices.test807],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,15,some 15,0,none,385787,[MeasuredChoices.test797],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,13,some 14,0,none,385787,[MeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385787,[MeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,4,some 8,0,none,385787,[MeasuredChoices.test671],[]⟩,0,surfaceWhole⟩]
private theorem paid920 : StockPairs.checked rows920 = true := by decide +kernel
theorem route920 (i : Fin 20) : (rows920.get i).Done :=
  StockPairs.doneAt paid920 i

end Research6969.PairReceipts
end Z6969Source2645

-- Source: Research6969.HardFit1At170
section Z6969Source2646
set_option autoImplicit true
namespace Research6969.HardFit1At170
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem leaf0:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,57,some 64⟩,0,none,385787,none⟩:=PairLeaves.three PairReceipts.cell5167 PairReceipts.check5167 (by decide) (none)
theorem case170: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,57,some 64⟩:=PairRoute.start _ leaf0
private theorem leaf1:PairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,65,some 96⟩,0,none,385787,none⟩:=PairLeaves.three PairReceipts.cell5166 PairReceipts.check5166 (by decide) (none)
theorem case171: NormalRoute.Done (0:Fin 18) ⟨41,49,9,3,65,some 96⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route900 3)
theorem case172: NormalRoute.Done (0:Fin 18) ⟨50,63,10,1,41,some 48⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route900 2)
theorem case173: NormalRoute.Done (0:Fin 18) ⟨50,63,10,1,49,some 64⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route920 0)
theorem case174: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,4,some 8⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route900 19)
theorem case175: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,9,some 12⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route900 18)
theorem case176: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,13,some 16⟩:=PairRoute.start _ leaf6
private def leaf7 := (PairReceipts.route900 17)
theorem case177: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,17,some 20⟩:=PairRoute.start _ leaf7
private def leaf8 := (PairReceipts.route900 16)
theorem case178: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,21,some 24⟩:=PairRoute.start _ leaf8
private def leaf9 := (PairReceipts.route900 14)
private def leaf10 := (PairReceipts.route900 15)
private def weight11 := PairRoute.weight 302491 leaf9 leaf10
theorem case179: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,25,some 28⟩:=PairRoute.start _ weight11
end Research6969.HardFit1At170
end Z6969Source2646

-- Source: Research6969.HardFit1At180
section Z6969Source2647
set_option autoImplicit true
namespace Research6969.HardFit1At180
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route900 13)
theorem case180: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,29,some 32⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route900 12)
theorem case181: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,33,some 40⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route900 11)
theorem case182: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,41,some 48⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route900 10)
theorem case183: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,49,some 52⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route900 9)
theorem case184: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,53,some 56⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route900 8)
theorem case185: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,57,some 57⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route900 6)
private def leaf7 := (PairReceipts.route900 7)
private def weight8 := PairRoute.weight 283394 leaf6 leaf7
theorem case186: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,58,some 58⟩:=PairRoute.start _ weight8
private def leaf9 := (PairReceipts.route900 5)
theorem case187: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,59,some 60⟩:=PairRoute.start _ leaf9
private def leaf10 := (PairReceipts.route900 4)
theorem case188: NormalRoute.Done (0:Fin 18) ⟨50,63,10,2,61,some 64⟩:=PairRoute.start _ leaf10
private def leaf11 := (PairReceipts.route920 19)
theorem case189: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,4,some 8⟩:=PairRoute.start _ leaf11
end Research6969.HardFit1At180
end Z6969Source2647

-- Source: Research6969.HardFit1At190
section Z6969Source2648
set_option autoImplicit true
namespace Research6969.HardFit1At190
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route920 18)
theorem case190: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,9,some 12⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route920 17)
theorem case191: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,13,some 14⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route920 16)
theorem case192: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,15,some 15⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route920 15)
theorem case193: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,16,some 16⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route920 14)
theorem case194: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,17,some 17⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route920 13)
theorem case195: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,18,some 18⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route920 12)
theorem case196: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,19,some 19⟩:=PairRoute.start _ leaf6
private def leaf7 := (PairReceipts.route920 11)
theorem case197: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,20,some 20⟩:=PairRoute.start _ leaf7
private def leaf8 := (PairReceipts.route920 10)
theorem case198: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,21,some 21⟩:=PairRoute.start _ leaf8
private def leaf9 := (PairReceipts.route920 9)
theorem case199: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,22,some 22⟩:=PairRoute.start _ leaf9
end Research6969.HardFit1At190
end Z6969Source2648

-- Source: Research6969.PairReceipts047
section Z6969Source2649
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows940 : List StockPairs.Receipt := [
  ⟨⟨64,721,12,1,49,some 64,0,none,128595,[MeasuredChoices.test5,MeasuredChoices.test6],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,41,some 48,0,none,128595,[MeasuredChoices.test3,MeasuredChoices.test4],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,33,some 40,0,none,128595,[MeasuredChoices.test1,MeasuredChoices.test2],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,29,some 32,0,none,128595,[MeasuredChoices.test0],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,25,some 28,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,21,some 24,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,17,some 20,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,13,some 16,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,9,some 12,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,4,some 8,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,2,some 3,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,1,some 1,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,0,some 0,0,none,128595,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,2,49,some 52,0,none,257191,[MeasuredChoices.test58,MeasuredChoices.test62],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,41,some 48,0,none,257191,[MeasuredChoices.test49,MeasuredChoices.test50],[]⟩,0,⟨(.node 8059811588396231),.whole,.impossible,291240⟩⟩,
  ⟨⟨64,721,12,2,41,some 48,0,none,291240,[MeasuredChoices.test124,MeasuredChoices.test125],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,37,some 40,0,none,257191,[MeasuredChoices.test45,MeasuredChoices.test46],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,33,some 36,0,none,257191,[MeasuredChoices.test43,MeasuredChoices.test44],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,29,some 32,0,none,257191,[MeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,25,some 28,0,none,257191,[MeasuredChoices.test35,MeasuredChoices.test36],[]⟩,0,⟨(.node 8057071857955107),.whole,.impossible,302491⟩⟩]
private theorem paid940 : StockPairs.checked rows940 = true := by decide +kernel
theorem route940 (i : Fin 20) : (rows940.get i).Done :=
  StockPairs.doneAt paid940 i

end Research6969.PairReceipts
end Z6969Source2649

-- Source: Research6969.HardFit1At200
section Z6969Source2650
set_option autoImplicit true
namespace Research6969.HardFit1At200
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route920 8)
theorem case200: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,23,some 24⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route920 7)
theorem case201: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,25,some 26⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route920 6)
theorem case202: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,27,some 28⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route920 5)
theorem case203: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,29,some 30⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route920 4)
theorem case204: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,31,some 32⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route920 3)
theorem case205: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,33,some 36⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route920 2)
theorem case206: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,37,some 38⟩:=PairRoute.start _ leaf6
private def leaf7 := (PairReceipts.route920 1)
theorem case207: NormalRoute.Done (0:Fin 18) ⟨50,63,10,3,39,some 40⟩:=PairRoute.start _ leaf7
private def leaf8 := (PairReceipts.route940 12)
theorem case208: NormalRoute.Done (0:Fin 18) ⟨64,721,12,1,0,some 0⟩:=PairRoute.start _ leaf8
private def leaf9 := (PairReceipts.route940 11)
theorem case209: NormalRoute.Done (0:Fin 18) ⟨64,721,12,1,1,some 1⟩:=PairRoute.start _ leaf9
end Research6969.HardFit1At200
end Z6969Source2650
