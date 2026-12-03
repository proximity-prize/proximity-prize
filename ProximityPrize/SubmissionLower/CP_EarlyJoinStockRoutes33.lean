import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes32
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts136
section Z6969Source2780
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2720 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1780]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1781]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1782]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1783]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1785]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1786]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1787]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩,2,markedAxisIntersection⟩]
private theorem paid2720 : EarlyJoinStockPairs.checked rows2720 = true := by decide +kernel
theorem route2720 (i : Fin 15) : (rows2720.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2720 i

def cell2735:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795]⟩
theorem check2735:(cell2735.cap (2:Fin 18)).grade<cell2735.lowerGrade-cell2735.off:=by decide +kernel
def cell2736:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check2736:(cell2736.cap (2:Fin 18)).grade<cell2736.lowerGrade-cell2736.off:=by decide +kernel
def cell2737:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check2737:(cell2737.cap (2:Fin 18)).grade<cell2737.lowerGrade-cell2737.off:=by decide +kernel
def cell2738:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798]⟩
theorem check2738:(cell2738.cap (2:Fin 18)).grade<cell2738.lowerGrade-cell2738.off:=by decide +kernel
def cell2739:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check2739:(cell2739.cap (2:Fin 18)).grade<cell2739.lowerGrade-cell2739.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2780

-- Source: Research6969.PairReceipts137
section Z6969Source2781
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2740:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check2740:(cell2740.cap (2:Fin 18)).grade<cell2740.lowerGrade-cell2740.off:=by decide +kernel
def cell2741:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check2741:(cell2741.cap (2:Fin 18)).grade<cell2741.lowerGrade-cell2741.off:=by decide +kernel
def cell2742:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802]⟩
theorem check2742:(cell2742.cap (2:Fin 18)).grade<cell2742.lowerGrade-cell2742.off:=by decide +kernel
def cell2743:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check2743:(cell2743.cap (2:Fin 18)).grade<cell2743.lowerGrade-cell2743.off:=by decide +kernel
def cell2744:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check2744:(cell2744.cap (2:Fin 18)).grade<cell2744.lowerGrade-cell2744.off:=by decide +kernel
def cell2745:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,42,some 42,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check2745:(cell2745.cap (2:Fin 18)).grade<cell2745.lowerGrade-cell2745.off:=by decide +kernel
def cell2746:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,43,some 43,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check2746:(cell2746.cap (2:Fin 18)).grade<cell2746.lowerGrade-cell2746.off:=by decide +kernel
def cell2747:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,44,some 44,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check2747:(cell2747.cap (2:Fin 18)).grade<cell2747.lowerGrade-cell2747.off:=by decide +kernel
def cell2748:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,45,some 45,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check2748:(cell2748.cap (2:Fin 18)).grade<cell2748.lowerGrade-cell2748.off:=by decide +kernel
def cell2749:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,46,some 46,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check2749:(cell2749.cap (2:Fin 18)).grade<cell2749.lowerGrade-cell2749.off:=by decide +kernel
def cell2750:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,47,some 47,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check2750:(cell2750.cap (2:Fin 18)).grade<cell2750.lowerGrade-cell2750.off:=by decide +kernel
def cell2751:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,48,some 48,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check2751:(cell2751.cap (2:Fin 18)).grade<cell2751.lowerGrade-cell2751.off:=by decide +kernel
def cell2752:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,49,some 49,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1812]⟩
theorem check2752:(cell2752.cap (2:Fin 18)).grade<cell2752.lowerGrade-cell2752.off:=by decide +kernel
def cell2753:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,50,some 50,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813]⟩
theorem check2753:(cell2753.cap (2:Fin 18)).grade<cell2753.lowerGrade-cell2753.off:=by decide +kernel
def cell2754:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,51,some 51,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check2754:(cell2754.cap (2:Fin 18)).grade<cell2754.lowerGrade-cell2754.off:=by decide +kernel
def cell2755:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,52,some 52,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check2755:(cell2755.cap (2:Fin 18)).grade<cell2755.lowerGrade-cell2755.off:=by decide +kernel
def cell2756:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,53,some 53,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check2756:(cell2756.cap (2:Fin 18)).grade<cell2756.lowerGrade-cell2756.off:=by decide +kernel
def cell2757:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,54,some 54,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check2757:(cell2757.cap (2:Fin 18)).grade<cell2757.lowerGrade-cell2757.off:=by decide +kernel
def cell2758:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,55,some 55,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check2758:(cell2758.cap (2:Fin 18)).grade<cell2758.lowerGrade-cell2758.off:=by decide +kernel
def cell2759:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,56,some 56,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819]⟩
theorem check2759:(cell2759.cap (2:Fin 18)).grade<cell2759.lowerGrade-cell2759.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2781

-- Source: Research6969.PairReceipts144
section Z6969Source2782
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2880 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,22,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test882],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 21,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,20,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test856],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,19,some 19,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,18,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test831],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 17,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,16,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test807],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,15,some 15,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,61,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test82,EarlyJoinMeasuredChoices.test85],[]⟩,2,markedWhole⟩,
  ⟨⟨50,63,10,2,59,some 60,0,none,257319,[EarlyJoinMeasuredChoices.test82],[]⟩,2,markedWhole⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test81],[]⟩,2,⟨(.node 8034544079127859),.intersection,.impossible,283522⟩⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,283522,[EarlyJoinMeasuredChoices.test106,EarlyJoinMeasuredChoices.test107],[]⟩,2,markedWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩]
private theorem paid2880 : EarlyJoinStockPairs.checked rows2880 = true := by decide +kernel
theorem route2880 (i : Fin 20) : (rows2880.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2880 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2782

-- Source: Research6969.EarlyJoinHardFit3At090
section Z6969Source2783
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route2768 0)
theorem case90: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf0
private theorem allAxes130:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨41,49,9,2,49,some 64⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinPairReceipts.route2700 3),
    (EarlyJoinPairReceipts.route2700 4),
    (EarlyJoinPairReceipts.route2700 5),
    (EarlyJoinPairReceipts.route2700 6),
    (EarlyJoinPairReceipts.route2700 7),
    (EarlyJoinPairReceipts.route2700 8),
    (EarlyJoinPairReceipts.route2700 9),
    (EarlyJoinPairReceipts.route2700 10),
    (EarlyJoinPairReceipts.route2700 11),
    (EarlyJoinPairReceipts.route2700 12),
    (EarlyJoinPairReceipts.route2700 13),
    (EarlyJoinPairReceipts.route2700 14),
    (EarlyJoinPairReceipts.route2700 15),
    (EarlyJoinPairReceipts.route2700 16),
    (EarlyJoinPairReceipts.route2700 17),
    (EarlyJoinPairReceipts.route2700 18),
    (EarlyJoinPairReceipts.route2700 19),
    (EarlyJoinPairReceipts.route2720 0),
    (EarlyJoinPairReceipts.route2720 1),
    (EarlyJoinPairReceipts.route2720 2),
    (EarlyJoinPairReceipts.route2720 3),
    (EarlyJoinPairReceipts.route2720 4),
    (EarlyJoinPairReceipts.route2720 5),
    (EarlyJoinPairReceipts.route2720 6),
    (EarlyJoinPairReceipts.route2720 7),
    (EarlyJoinPairReceipts.route2720 8),
    (EarlyJoinPairReceipts.route2720 9),
    (EarlyJoinPairReceipts.route2720 10),
    (EarlyJoinPairReceipts.route2720 11),
    (EarlyJoinPairReceipts.route2720 12),
    (EarlyJoinPairReceipts.route2720 13),
    (EarlyJoinPairReceipts.route2720 14),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2735 EarlyJoinPairReceipts.check2735 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2736 EarlyJoinPairReceipts.check2736 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2737 EarlyJoinPairReceipts.check2737 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2738 EarlyJoinPairReceipts.check2738 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2739 EarlyJoinPairReceipts.check2739 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2740 EarlyJoinPairReceipts.check2740 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2741 EarlyJoinPairReceipts.check2741 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2742 EarlyJoinPairReceipts.check2742 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2743 EarlyJoinPairReceipts.check2743 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2744 EarlyJoinPairReceipts.check2744 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2745 EarlyJoinPairReceipts.check2745 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2746 EarlyJoinPairReceipts.check2746 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2747 EarlyJoinPairReceipts.check2747 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2748 EarlyJoinPairReceipts.check2748 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2749 EarlyJoinPairReceipts.check2749 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2750 EarlyJoinPairReceipts.check2750 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2751 EarlyJoinPairReceipts.check2751 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2752 EarlyJoinPairReceipts.check2752 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2753 EarlyJoinPairReceipts.check2753 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2754 EarlyJoinPairReceipts.check2754 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2755 EarlyJoinPairReceipts.check2755 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2756 EarlyJoinPairReceipts.check2756 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2757 EarlyJoinPairReceipts.check2757 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2758 EarlyJoinPairReceipts.check2758 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2759 EarlyJoinPairReceipts.check2759 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2760 EarlyJoinPairReceipts.check2760 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2761 EarlyJoinPairReceipts.check2761 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2762 EarlyJoinPairReceipts.check2762 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2763 EarlyJoinPairReceipts.check2763 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2764 EarlyJoinPairReceipts.check2764 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2765 EarlyJoinPairReceipts.check2765 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2766 EarlyJoinPairReceipts.check2766 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2767 EarlyJoinPairReceipts.check2767 (none),
    trivial⟩)
theorem case91: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ allAxes130
private def leaf131 := (EarlyJoinPairReceipts.route2700 2)
theorem case92: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf131
private def leaf132 := (EarlyJoinPairReceipts.route2880 10)
theorem case93: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf132
private def leaf133 := (EarlyJoinPairReceipts.route2880 9)
theorem case94: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf133
private def leaf134 := (EarlyJoinPairReceipts.route2880 8)
theorem case95: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf134
private def leaf135 := (EarlyJoinPairReceipts.route2880 7)
theorem case96: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ leaf135
private def leaf136 := (EarlyJoinPairReceipts.route2880 6)
theorem case97: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ leaf136
private def leaf137 := (EarlyJoinPairReceipts.route2880 5)
theorem case98: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ leaf137
private def leaf138 := (EarlyJoinPairReceipts.route2880 4)
theorem case99: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ leaf138
end Research6969.EarlyJoinHardFit3At090
end Z6969Source2783

-- Source: Research6969.PairReceipts143
section Z6969Source2784
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2860 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,41,some 44,31,some 31,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1852]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,32,some 32,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1853]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,33,some 33,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1854]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,34,some 34,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,35,some 35,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,36,some 36,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,37,some 37,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,37,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1079],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,25,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,2,surfaceIntersection⟩]
private theorem paid2860 : EarlyJoinStockPairs.checked rows2860 = true := by decide +kernel
theorem route2860 (i : Fin 13) : (rows2860.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2860 i

def cell2867:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,38,some 38,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859]⟩
theorem check2867:(cell2867.cap (2:Fin 18)).grade<cell2867.lowerGrade-cell2867.off:=by decide +kernel
def cell2868:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,39,some 39,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2868:(cell2868.cap (2:Fin 18)).grade<cell2868.lowerGrade-cell2868.off:=by decide +kernel
def cell2869:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,40,some 40,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2869:(cell2869.cap (2:Fin 18)).grade<cell2869.lowerGrade-cell2869.off:=by decide +kernel
def cell2870:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,41,some 41,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2870:(cell2870.cap (2:Fin 18)).grade<cell2870.lowerGrade-cell2870.off:=by decide +kernel
def cell2871:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,42,some 42,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2871:(cell2871.cap (2:Fin 18)).grade<cell2871.lowerGrade-cell2871.off:=by decide +kernel
def cell2872:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,43,some 43,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2872:(cell2872.cap (2:Fin 18)).grade<cell2872.lowerGrade-cell2872.off:=by decide +kernel
def cell2873:EarlyJoinPairCell.Row:=⟨41,49,9,3,41,some 44,44,some 44,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2873:(cell2873.cap (2:Fin 18)).grade<cell2873.lowerGrade-cell2873.off:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2784

-- Source: Research6969.EarlyJoinHardFit3At100
section Z6969Source2785
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route2880 3)
theorem case100: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route2880 2)
theorem case101: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route2880 1)
theorem case102: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,21,some 21⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route2880 0)
theorem case103: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,22,some 22⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route2860 12)
theorem case104: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route2860 11)
theorem case105: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,25,some 26⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route2860 10)
theorem case106: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route2860 9)
theorem case107: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route2860 8)
theorem case108: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route2860 7)
theorem case109: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,37,some 40⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit3At100
end Z6969Source2785

-- Source: Research6969.PairReceipts139
section Z6969Source2786
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2780 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 48,0,some 0,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,1,some 1,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,2,some 2,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,3,some 3,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,4,some 4,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,5,some 5,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,6,some 6,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,7,some 7,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,8,some 8,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,9,some 9,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,10,some 10,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,11,some 11,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,12,some 12,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,13,some 13,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,14,some 14,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,15,some 15,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,16,some 16,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,17,some 17,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,18,some 18,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,19,some 19,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩]
private theorem paid2780 : EarlyJoinStockPairs.checked rows2780 = true := by decide +kernel
theorem route2780 (i : Fin 20) : (rows2780.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2780 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2786

-- Source: Research6969.PairReceipts140
section Z6969Source2787
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2800 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 48,20,some 20,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,21,some 21,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,22,some 22,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,23,some 23,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,24,some 24,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,25,some 25,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,26,some 26,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,27,some 27,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,28,some 28,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,29,some 29,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,30,some 30,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,31,some 31,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1852]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,32,some 32,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1853]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,33,some 33,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,34,some 34,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,35,some 35,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,36,some 36,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,37,some 37,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩,2,markedAxisIntersection⟩]
private theorem paid2800 : EarlyJoinStockPairs.checked rows2800 = true := by decide +kernel
theorem route2800 (i : Fin 18) : (rows2800.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2800 i

def cell2818:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,38,some 38,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859]⟩
theorem check2818:(cell2818.cap (2:Fin 18)).grade<cell2818.lowerGrade-cell2818.off:=by decide +kernel
def cell2819:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,39,some 39,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2819:(cell2819.cap (2:Fin 18)).grade<cell2819.lowerGrade-cell2819.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2787

-- Source: Research6969.PairReceipts141
section Z6969Source2788
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2820:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,40,some 40,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2820:(cell2820.cap (2:Fin 18)).grade<cell2820.lowerGrade-cell2820.off:=by decide +kernel
def cell2821:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,41,some 41,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2821:(cell2821.cap (2:Fin 18)).grade<cell2821.lowerGrade-cell2821.off:=by decide +kernel
def cell2822:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,42,some 42,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2822:(cell2822.cap (2:Fin 18)).grade<cell2822.lowerGrade-cell2822.off:=by decide +kernel
def cell2823:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,43,some 43,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2823:(cell2823.cap (2:Fin 18)).grade<cell2823.lowerGrade-cell2823.off:=by decide +kernel
def cell2824:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,44,some 44,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2824:(cell2824.cap (2:Fin 18)).grade<cell2824.lowerGrade-cell2824.off:=by decide +kernel
def cell2825:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,45,some 45,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2825:(cell2825.cap (2:Fin 18)).grade<cell2825.lowerGrade-cell2825.off:=by decide +kernel
def cell2826:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,46,some 46,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2826:(cell2826.cap (2:Fin 18)).grade<cell2826.lowerGrade-cell2826.off:=by decide +kernel
def cell2827:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,47,some 47,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2827:(cell2827.cap (2:Fin 18)).grade<cell2827.lowerGrade-cell2827.off:=by decide +kernel
def cell2828:EarlyJoinPairCell.Row:=⟨41,49,9,3,45,some 48,48,some 48,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check2828:(cell2828.cap (2:Fin 18)).grade<cell2828.lowerGrade-cell2828.off:=by decide +kernel
private def rows2829 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,41,some 44,0,some 0,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,1,some 1,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,2,some 2,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,3,some 3,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,4,some 4,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,5,some 5,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,6,some 6,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,7,some 7,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,8,some 8,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,9,some 9,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,10,some 10,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid2829 : EarlyJoinStockPairs.checked rows2829 = true := by decide +kernel
theorem route2829 (i : Fin 11) : (rows2829.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2829 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2788

-- Source: Research6969.PairReceipts142
section Z6969Source2789
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2840 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,41,some 44,11,some 11,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,12,some 12,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,13,some 13,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,14,some 14,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,15,some 15,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,16,some 16,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,17,some 17,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,18,some 18,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,19,some 19,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,20,some 20,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,21,some 21,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,22,some 22,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,23,some 23,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,24,some 24,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,25,some 25,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,26,some 26,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,27,some 27,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,28,some 28,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,29,some 29,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,30,some 30,385979,[EarlyJoinMeasuredChoices.test1133],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩,2,markedAxisIntersection⟩]
private theorem paid2840 : EarlyJoinStockPairs.checked rows2840 = true := by decide +kernel
theorem route2840 (i : Fin 20) : (rows2840.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2840 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2789

-- Source: Research6969.PairReceipts156
section Z6969Source2790
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3120:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,54,some 54,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3120:(cell3120.cap (2:Fin 18)).grade<cell3120.lowerGrade-cell3120.off:=by decide +kernel
private def rows3121 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 53,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,2,⟨(.node 8037173465332210),.intersection,.impossible,287630⟩⟩,
  ⟨⟨50,63,10,2,53,some 53,0,none,287630,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test113],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,52,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,2,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨50,63,10,2,52,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test116,EarlyJoinMeasuredChoices.test117],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,51,some 51,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,49,some 50,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,2,⟨(.node 8039080995555595),.intersection,.impossible,289917⟩⟩,
  ⟨⟨50,63,10,2,49,some 50,0,none,289917,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test118],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,45,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test56],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,41,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,2,⟨(.node 12162291808075397),.intersection,.impossible,304553⟩⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,304553,[EarlyJoinMeasuredChoices.test230],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,23,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test29],[]⟩,2,⟨(.node 12208611400043231),.intersection,.impossible,305579⟩⟩,
  ⟨⟨50,63,10,2,23,some 24,0,none,305579,[EarlyJoinMeasuredChoices.test299],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,2,surfaceWhole⟩]
private theorem paid3121 : EarlyJoinStockPairs.checked rows3121 = true := by decide +kernel
theorem route3121 (i : Fin 19) : (rows3121.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3121 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2790

-- Source: Research6969.PairReceipts157
section Z6969Source2791
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3140 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,4,some 8,0,none,257319,[],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,3,39,some 39,0,some 0,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,1,some 1,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,2,some 2,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,3,some 3,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,4,some 4,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,5,some 5,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,6,some 6,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,7,some 7,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,8,some 8,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,9,some 9,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,10,some 10,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,11,some 11,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,12,some 12,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,13,some 13,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,14,some 14,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,15,some 15,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,16,some 16,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,17,some 17,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,18,some 18,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid3140 : EarlyJoinStockPairs.checked rows3140 = true := by decide +kernel
theorem route3140 (i : Fin 20) : (rows3140.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3140 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2791
