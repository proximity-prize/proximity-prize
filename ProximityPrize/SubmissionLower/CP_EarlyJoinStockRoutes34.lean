import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes33
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit3At110
section Z6969Source2792
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At110
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes89:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨41,49,9,3,41,some 44⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 44 ⟨
    (EarlyJoinPairReceipts.route2829 0),
    (EarlyJoinPairReceipts.route2829 1),
    (EarlyJoinPairReceipts.route2829 2),
    (EarlyJoinPairReceipts.route2829 3),
    (EarlyJoinPairReceipts.route2829 4),
    (EarlyJoinPairReceipts.route2829 5),
    (EarlyJoinPairReceipts.route2829 6),
    (EarlyJoinPairReceipts.route2829 7),
    (EarlyJoinPairReceipts.route2829 8),
    (EarlyJoinPairReceipts.route2829 9),
    (EarlyJoinPairReceipts.route2829 10),
    (EarlyJoinPairReceipts.route2840 0),
    (EarlyJoinPairReceipts.route2840 1),
    (EarlyJoinPairReceipts.route2840 2),
    (EarlyJoinPairReceipts.route2840 3),
    (EarlyJoinPairReceipts.route2840 4),
    (EarlyJoinPairReceipts.route2840 5),
    (EarlyJoinPairReceipts.route2840 6),
    (EarlyJoinPairReceipts.route2840 7),
    (EarlyJoinPairReceipts.route2840 8),
    (EarlyJoinPairReceipts.route2840 9),
    (EarlyJoinPairReceipts.route2840 10),
    (EarlyJoinPairReceipts.route2840 11),
    (EarlyJoinPairReceipts.route2840 12),
    (EarlyJoinPairReceipts.route2840 13),
    (EarlyJoinPairReceipts.route2840 14),
    (EarlyJoinPairReceipts.route2840 15),
    (EarlyJoinPairReceipts.route2840 16),
    (EarlyJoinPairReceipts.route2840 17),
    (EarlyJoinPairReceipts.route2840 18),
    (EarlyJoinPairReceipts.route2840 19),
    (EarlyJoinPairReceipts.route2860 0),
    (EarlyJoinPairReceipts.route2860 1),
    (EarlyJoinPairReceipts.route2860 2),
    (EarlyJoinPairReceipts.route2860 3),
    (EarlyJoinPairReceipts.route2860 4),
    (EarlyJoinPairReceipts.route2860 5),
    (EarlyJoinPairReceipts.route2860 6),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2867 EarlyJoinPairReceipts.check2867 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2868 EarlyJoinPairReceipts.check2868 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2869 EarlyJoinPairReceipts.check2869 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2870 EarlyJoinPairReceipts.check2870 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2871 EarlyJoinPairReceipts.check2871 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2872 EarlyJoinPairReceipts.check2872 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2873 EarlyJoinPairReceipts.check2873 (none),
    trivial⟩)
theorem case110: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,41,some 44⟩:=EarlyJoinPairRoute.start _ allAxes89
private theorem allAxes187:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨41,49,9,3,45,some 48⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 48 ⟨
    (EarlyJoinPairReceipts.route2780 0),
    (EarlyJoinPairReceipts.route2780 1),
    (EarlyJoinPairReceipts.route2780 2),
    (EarlyJoinPairReceipts.route2780 3),
    (EarlyJoinPairReceipts.route2780 4),
    (EarlyJoinPairReceipts.route2780 5),
    (EarlyJoinPairReceipts.route2780 6),
    (EarlyJoinPairReceipts.route2780 7),
    (EarlyJoinPairReceipts.route2780 8),
    (EarlyJoinPairReceipts.route2780 9),
    (EarlyJoinPairReceipts.route2780 10),
    (EarlyJoinPairReceipts.route2780 11),
    (EarlyJoinPairReceipts.route2780 12),
    (EarlyJoinPairReceipts.route2780 13),
    (EarlyJoinPairReceipts.route2780 14),
    (EarlyJoinPairReceipts.route2780 15),
    (EarlyJoinPairReceipts.route2780 16),
    (EarlyJoinPairReceipts.route2780 17),
    (EarlyJoinPairReceipts.route2780 18),
    (EarlyJoinPairReceipts.route2780 19),
    (EarlyJoinPairReceipts.route2800 0),
    (EarlyJoinPairReceipts.route2800 1),
    (EarlyJoinPairReceipts.route2800 2),
    (EarlyJoinPairReceipts.route2800 3),
    (EarlyJoinPairReceipts.route2800 4),
    (EarlyJoinPairReceipts.route2800 5),
    (EarlyJoinPairReceipts.route2800 6),
    (EarlyJoinPairReceipts.route2800 7),
    (EarlyJoinPairReceipts.route2800 8),
    (EarlyJoinPairReceipts.route2800 9),
    (EarlyJoinPairReceipts.route2800 10),
    (EarlyJoinPairReceipts.route2800 11),
    (EarlyJoinPairReceipts.route2800 12),
    (EarlyJoinPairReceipts.route2800 13),
    (EarlyJoinPairReceipts.route2800 14),
    (EarlyJoinPairReceipts.route2800 15),
    (EarlyJoinPairReceipts.route2800 16),
    (EarlyJoinPairReceipts.route2800 17),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2818 EarlyJoinPairReceipts.check2818 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2819 EarlyJoinPairReceipts.check2819 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2820 EarlyJoinPairReceipts.check2820 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2821 EarlyJoinPairReceipts.check2821 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2822 EarlyJoinPairReceipts.check2822 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2823 EarlyJoinPairReceipts.check2823 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2824 EarlyJoinPairReceipts.check2824 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2825 EarlyJoinPairReceipts.check2825 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2826 EarlyJoinPairReceipts.check2826 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2827 EarlyJoinPairReceipts.check2827 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2828 EarlyJoinPairReceipts.check2828 (none),
    trivial⟩)
theorem case111: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,45,some 48⟩:=EarlyJoinPairRoute.start _ allAxes187
private theorem leaf188:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨41,49,9,3,49,some 64⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5403 EarlyJoinPairReceipts.check5403 (by decide) (none)
theorem case112: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf188
private theorem leaf189:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨41,49,9,3,65,some 96⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5402 EarlyJoinPairReceipts.check5402 (by decide) (none)
theorem case113: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf189
private def leaf190 := (EarlyJoinPairReceipts.route3140 0)
theorem case114: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf190
private def leaf191 := (EarlyJoinPairReceipts.route3121 18)
theorem case115: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf191
private def leaf192 := (EarlyJoinPairReceipts.route3121 17)
theorem case116: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf192
private def leaf193 := (EarlyJoinPairReceipts.route3121 16)
theorem case117: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf193
private def leaf194 := (EarlyJoinPairReceipts.route3121 15)
theorem case118: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf194
private def leaf195 := (EarlyJoinPairReceipts.route3121 13)
private def leaf196 := (EarlyJoinPairReceipts.route3121 14)
private def weight197 := EarlyJoinPairRoute.weight 305579 leaf195 leaf196
theorem case119: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,23,some 24⟩:=EarlyJoinPairRoute.start _ weight197
end Research6969.EarlyJoinHardFit3At110
end Z6969Source2792

-- Source: Research6969.PairReceipts153
section Z6969Source2793
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3060:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,50,some 50,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813]⟩
theorem check3060:(cell3060.cap (2:Fin 18)).grade<cell3060.lowerGrade-cell3060.off:=by decide +kernel
def cell3061:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,51,some 51,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3061:(cell3061.cap (2:Fin 18)).grade<cell3061.lowerGrade-cell3061.off:=by decide +kernel
def cell3062:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,52,some 52,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3062:(cell3062.cap (2:Fin 18)).grade<cell3062.lowerGrade-cell3062.off:=by decide +kernel
def cell3063:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,53,some 53,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3063:(cell3063.cap (2:Fin 18)).grade<cell3063.lowerGrade-cell3063.off:=by decide +kernel
def cell3064:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,54,some 54,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3064:(cell3064.cap (2:Fin 18)).grade<cell3064.lowerGrade-cell3064.off:=by decide +kernel
def cell3065:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,55,some 55,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3065:(cell3065.cap (2:Fin 18)).grade<cell3065.lowerGrade-cell3065.off:=by decide +kernel
private def rows3066 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,54,some 54,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1774]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1775]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1776]⟩,2,separateWhole⟩]
private theorem paid3066 : EarlyJoinStockPairs.checked rows3066 = true := by decide +kernel
theorem route3066 (i : Fin 14) : (rows3066.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3066 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2793

-- Source: Research6969.PairReceipts154
section Z6969Source2794
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3080 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,54,some 54,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1777]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1778]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1779]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1780]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1781]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1782]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1783]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,21,some 21,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1784]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,22,some 22,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,23,some 23,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,54,some 54,24,some 24,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1787]⟩,2,markedAxisWhole⟩]
private theorem paid3080 : EarlyJoinStockPairs.checked rows3080 = true := by decide +kernel
theorem route3080 (i : Fin 11) : (rows3080.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3080 i

def cell3091:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,25,some 25,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1788]⟩
theorem check3091:(cell3091.cap (2:Fin 18)).grade<cell3091.lowerGrade-cell3091.off:=by decide +kernel
def cell3092:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,26,some 26,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3092:(cell3092.cap (2:Fin 18)).grade<cell3092.lowerGrade-cell3092.off:=by decide +kernel
def cell3093:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,27,some 27,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3093:(cell3093.cap (2:Fin 18)).grade<cell3093.lowerGrade-cell3093.off:=by decide +kernel
def cell3094:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,28,some 28,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1791]⟩
theorem check3094:(cell3094.cap (2:Fin 18)).grade<cell3094.lowerGrade-cell3094.off:=by decide +kernel
def cell3095:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,29,some 29,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3095:(cell3095.cap (2:Fin 18)).grade<cell3095.lowerGrade-cell3095.off:=by decide +kernel
def cell3096:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,30,some 30,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check3096:(cell3096.cap (2:Fin 18)).grade<cell3096.lowerGrade-cell3096.off:=by decide +kernel
def cell3097:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,31,some 31,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check3097:(cell3097.cap (2:Fin 18)).grade<cell3097.lowerGrade-cell3097.off:=by decide +kernel
def cell3098:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,32,some 32,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1795]⟩
theorem check3098:(cell3098.cap (2:Fin 18)).grade<cell3098.lowerGrade-cell3098.off:=by decide +kernel
def cell3099:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,33,some 33,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3099:(cell3099.cap (2:Fin 18)).grade<cell3099.lowerGrade-cell3099.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2794

-- Source: Research6969.PairReceipts155
section Z6969Source2795
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3100:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,34,some 34,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3100:(cell3100.cap (2:Fin 18)).grade<cell3100.lowerGrade-cell3100.off:=by decide +kernel
def cell3101:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,35,some 35,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798]⟩
theorem check3101:(cell3101.cap (2:Fin 18)).grade<cell3101.lowerGrade-cell3101.off:=by decide +kernel
def cell3102:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,36,some 36,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3102:(cell3102.cap (2:Fin 18)).grade<cell3102.lowerGrade-cell3102.off:=by decide +kernel
def cell3103:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,37,some 37,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3103:(cell3103.cap (2:Fin 18)).grade<cell3103.lowerGrade-cell3103.off:=by decide +kernel
def cell3104:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,38,some 38,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3104:(cell3104.cap (2:Fin 18)).grade<cell3104.lowerGrade-cell3104.off:=by decide +kernel
def cell3105:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,39,some 39,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802]⟩
theorem check3105:(cell3105.cap (2:Fin 18)).grade<cell3105.lowerGrade-cell3105.off:=by decide +kernel
def cell3106:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,40,some 40,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3106:(cell3106.cap (2:Fin 18)).grade<cell3106.lowerGrade-cell3106.off:=by decide +kernel
def cell3107:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,41,some 41,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3107:(cell3107.cap (2:Fin 18)).grade<cell3107.lowerGrade-cell3107.off:=by decide +kernel
def cell3108:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,42,some 42,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3108:(cell3108.cap (2:Fin 18)).grade<cell3108.lowerGrade-cell3108.off:=by decide +kernel
def cell3109:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,43,some 43,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check3109:(cell3109.cap (2:Fin 18)).grade<cell3109.lowerGrade-cell3109.off:=by decide +kernel
def cell3110:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,44,some 44,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check3110:(cell3110.cap (2:Fin 18)).grade<cell3110.lowerGrade-cell3110.off:=by decide +kernel
def cell3111:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,45,some 45,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check3111:(cell3111.cap (2:Fin 18)).grade<cell3111.lowerGrade-cell3111.off:=by decide +kernel
def cell3112:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,46,some 46,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3112:(cell3112.cap (2:Fin 18)).grade<cell3112.lowerGrade-cell3112.off:=by decide +kernel
def cell3113:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,47,some 47,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3113:(cell3113.cap (2:Fin 18)).grade<cell3113.lowerGrade-cell3113.off:=by decide +kernel
def cell3114:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,48,some 48,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3114:(cell3114.cap (2:Fin 18)).grade<cell3114.lowerGrade-cell3114.off:=by decide +kernel
def cell3115:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,49,some 49,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1812]⟩
theorem check3115:(cell3115.cap (2:Fin 18)).grade<cell3115.lowerGrade-cell3115.off:=by decide +kernel
def cell3116:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,50,some 50,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813]⟩
theorem check3116:(cell3116.cap (2:Fin 18)).grade<cell3116.lowerGrade-cell3116.off:=by decide +kernel
def cell3117:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,51,some 51,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3117:(cell3117.cap (2:Fin 18)).grade<cell3117.lowerGrade-cell3117.off:=by decide +kernel
def cell3118:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,52,some 52,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3118:(cell3118.cap (2:Fin 18)).grade<cell3118.lowerGrade-cell3118.off:=by decide +kernel
def cell3119:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,53,some 53,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3119:(cell3119.cap (2:Fin 18)).grade<cell3119.lowerGrade-cell3119.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2795

-- Source: Research6969.EarlyJoinHardFit3At120
section Z6969Source2796
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At120
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3121 11)
private def leaf1 := (EarlyJoinPairReceipts.route3121 12)
private def weight2 := EarlyJoinPairRoute.weight 304553 leaf0 leaf1
theorem case120: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route3121 10)
theorem case121: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route3121 9)
theorem case122: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route3121 8)
theorem case123: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,41,some 44⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route3121 7)
theorem case124: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,45,some 48⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route3121 5)
private def leaf8 := (EarlyJoinPairReceipts.route3121 6)
private def weight9 := EarlyJoinPairRoute.weight 289917 leaf7 leaf8
theorem case125: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,49,some 50⟩:=EarlyJoinPairRoute.start _ weight9
private def leaf10 := (EarlyJoinPairReceipts.route3121 4)
theorem case126: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,51,some 51⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route3121 2)
private def leaf12 := (EarlyJoinPairReceipts.route3121 3)
private def weight13 := EarlyJoinPairRoute.weight 288407 leaf11 leaf12
theorem case127: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,52,some 52⟩:=EarlyJoinPairRoute.start _ weight13
private def leaf14 := (EarlyJoinPairReceipts.route3121 0)
private def leaf15 := (EarlyJoinPairReceipts.route3121 1)
private def weight16 := EarlyJoinPairRoute.weight 287630 leaf14 leaf15
theorem case128: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,53,some 53⟩:=EarlyJoinPairRoute.start _ weight16
private theorem allAxes126:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,54,some 54⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 54 ⟨
    (EarlyJoinPairReceipts.route3066 0),
    (EarlyJoinPairReceipts.route3066 1),
    (EarlyJoinPairReceipts.route3066 2),
    (EarlyJoinPairReceipts.route3066 3),
    (EarlyJoinPairReceipts.route3066 4),
    (EarlyJoinPairReceipts.route3066 5),
    (EarlyJoinPairReceipts.route3066 6),
    (EarlyJoinPairReceipts.route3066 7),
    (EarlyJoinPairReceipts.route3066 8),
    (EarlyJoinPairReceipts.route3066 9),
    (EarlyJoinPairReceipts.route3066 10),
    (EarlyJoinPairReceipts.route3066 11),
    (EarlyJoinPairReceipts.route3066 12),
    (EarlyJoinPairReceipts.route3066 13),
    (EarlyJoinPairReceipts.route3080 0),
    (EarlyJoinPairReceipts.route3080 1),
    (EarlyJoinPairReceipts.route3080 2),
    (EarlyJoinPairReceipts.route3080 3),
    (EarlyJoinPairReceipts.route3080 4),
    (EarlyJoinPairReceipts.route3080 5),
    (EarlyJoinPairReceipts.route3080 6),
    (EarlyJoinPairReceipts.route3080 7),
    (EarlyJoinPairReceipts.route3080 8),
    (EarlyJoinPairReceipts.route3080 9),
    (EarlyJoinPairReceipts.route3080 10),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3091 EarlyJoinPairReceipts.check3091 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3092 EarlyJoinPairReceipts.check3092 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3093 EarlyJoinPairReceipts.check3093 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3094 EarlyJoinPairReceipts.check3094 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3095 EarlyJoinPairReceipts.check3095 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3096 EarlyJoinPairReceipts.check3096 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3097 EarlyJoinPairReceipts.check3097 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3098 EarlyJoinPairReceipts.check3098 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3099 EarlyJoinPairReceipts.check3099 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3100 EarlyJoinPairReceipts.check3100 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3101 EarlyJoinPairReceipts.check3101 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3102 EarlyJoinPairReceipts.check3102 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3103 EarlyJoinPairReceipts.check3103 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3104 EarlyJoinPairReceipts.check3104 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3105 EarlyJoinPairReceipts.check3105 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3106 EarlyJoinPairReceipts.check3106 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3107 EarlyJoinPairReceipts.check3107 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3108 EarlyJoinPairReceipts.check3108 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3109 EarlyJoinPairReceipts.check3109 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3110 EarlyJoinPairReceipts.check3110 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3111 EarlyJoinPairReceipts.check3111 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3112 EarlyJoinPairReceipts.check3112 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3113 EarlyJoinPairReceipts.check3113 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3114 EarlyJoinPairReceipts.check3114 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3115 EarlyJoinPairReceipts.check3115 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3116 EarlyJoinPairReceipts.check3116 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3117 EarlyJoinPairReceipts.check3117 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3118 EarlyJoinPairReceipts.check3118 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3119 EarlyJoinPairReceipts.check3119 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3120 EarlyJoinPairReceipts.check3120 (none),
    trivial⟩)
theorem case129: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,54,some 54⟩:=EarlyJoinPairRoute.start _ allAxes126
end Research6969.EarlyJoinHardFit3At120
end Z6969Source2796

-- Source: Research6969.PairReceipts145
section Z6969Source2797
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2900 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1774]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1775]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1776]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1777]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1778]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1779]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1780]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1781]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1782]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1783]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,21,some 21,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,22,some 22,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,23,some 23,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,24,some 24,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1787]⟩,2,markedAxisWhole⟩]
private theorem paid2900 : EarlyJoinStockPairs.checked rows2900 = true := by decide +kernel
theorem route2900 (i : Fin 20) : (rows2900.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2900 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2797

-- Source: Research6969.PairReceipts146
section Z6969Source2798
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2920:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,25,some 25,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788]⟩
theorem check2920:(cell2920.cap (2:Fin 18)).grade<cell2920.lowerGrade-cell2920.off:=by decide +kernel
def cell2921:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,26,some 26,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check2921:(cell2921.cap (2:Fin 18)).grade<cell2921.lowerGrade-cell2921.off:=by decide +kernel
def cell2922:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,27,some 27,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check2922:(cell2922.cap (2:Fin 18)).grade<cell2922.lowerGrade-cell2922.off:=by decide +kernel
def cell2923:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,28,some 28,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791]⟩
theorem check2923:(cell2923.cap (2:Fin 18)).grade<cell2923.lowerGrade-cell2923.off:=by decide +kernel
def cell2924:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,29,some 29,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check2924:(cell2924.cap (2:Fin 18)).grade<cell2924.lowerGrade-cell2924.off:=by decide +kernel
def cell2925:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,30,some 30,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check2925:(cell2925.cap (2:Fin 18)).grade<cell2925.lowerGrade-cell2925.off:=by decide +kernel
def cell2926:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,31,some 31,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check2926:(cell2926.cap (2:Fin 18)).grade<cell2926.lowerGrade-cell2926.off:=by decide +kernel
def cell2927:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,32,some 32,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795]⟩
theorem check2927:(cell2927.cap (2:Fin 18)).grade<cell2927.lowerGrade-cell2927.off:=by decide +kernel
def cell2928:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,33,some 33,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check2928:(cell2928.cap (2:Fin 18)).grade<cell2928.lowerGrade-cell2928.off:=by decide +kernel
def cell2929:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,34,some 34,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check2929:(cell2929.cap (2:Fin 18)).grade<cell2929.lowerGrade-cell2929.off:=by decide +kernel
def cell2930:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,35,some 35,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798]⟩
theorem check2930:(cell2930.cap (2:Fin 18)).grade<cell2930.lowerGrade-cell2930.off:=by decide +kernel
def cell2931:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,36,some 36,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check2931:(cell2931.cap (2:Fin 18)).grade<cell2931.lowerGrade-cell2931.off:=by decide +kernel
def cell2932:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,37,some 37,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check2932:(cell2932.cap (2:Fin 18)).grade<cell2932.lowerGrade-cell2932.off:=by decide +kernel
def cell2933:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,38,some 38,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check2933:(cell2933.cap (2:Fin 18)).grade<cell2933.lowerGrade-cell2933.off:=by decide +kernel
def cell2934:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,39,some 39,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802]⟩
theorem check2934:(cell2934.cap (2:Fin 18)).grade<cell2934.lowerGrade-cell2934.off:=by decide +kernel
def cell2935:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,40,some 40,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check2935:(cell2935.cap (2:Fin 18)).grade<cell2935.lowerGrade-cell2935.off:=by decide +kernel
def cell2936:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,41,some 41,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check2936:(cell2936.cap (2:Fin 18)).grade<cell2936.lowerGrade-cell2936.off:=by decide +kernel
def cell2937:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,42,some 42,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check2937:(cell2937.cap (2:Fin 18)).grade<cell2937.lowerGrade-cell2937.off:=by decide +kernel
def cell2938:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,43,some 43,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check2938:(cell2938.cap (2:Fin 18)).grade<cell2938.lowerGrade-cell2938.off:=by decide +kernel
def cell2939:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,44,some 44,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check2939:(cell2939.cap (2:Fin 18)).grade<cell2939.lowerGrade-cell2939.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2798

-- Source: Research6969.PairReceipts147
section Z6969Source2799
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2940:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,45,some 45,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check2940:(cell2940.cap (2:Fin 18)).grade<cell2940.lowerGrade-cell2940.off:=by decide +kernel
def cell2941:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,46,some 46,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check2941:(cell2941.cap (2:Fin 18)).grade<cell2941.lowerGrade-cell2941.off:=by decide +kernel
def cell2942:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,47,some 47,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check2942:(cell2942.cap (2:Fin 18)).grade<cell2942.lowerGrade-cell2942.off:=by decide +kernel
def cell2943:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,48,some 48,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check2943:(cell2943.cap (2:Fin 18)).grade<cell2943.lowerGrade-cell2943.off:=by decide +kernel
def cell2944:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,49,some 49,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1812]⟩
theorem check2944:(cell2944.cap (2:Fin 18)).grade<cell2944.lowerGrade-cell2944.off:=by decide +kernel
def cell2945:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,50,some 50,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813]⟩
theorem check2945:(cell2945.cap (2:Fin 18)).grade<cell2945.lowerGrade-cell2945.off:=by decide +kernel
def cell2946:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,51,some 51,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check2946:(cell2946.cap (2:Fin 18)).grade<cell2946.lowerGrade-cell2946.off:=by decide +kernel
def cell2947:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,52,some 52,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check2947:(cell2947.cap (2:Fin 18)).grade<cell2947.lowerGrade-cell2947.off:=by decide +kernel
def cell2948:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,53,some 53,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check2948:(cell2948.cap (2:Fin 18)).grade<cell2948.lowerGrade-cell2948.off:=by decide +kernel
def cell2949:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,54,some 54,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check2949:(cell2949.cap (2:Fin 18)).grade<cell2949.lowerGrade-cell2949.off:=by decide +kernel
def cell2950:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,55,some 55,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check2950:(cell2950.cap (2:Fin 18)).grade<cell2950.lowerGrade-cell2950.off:=by decide +kernel
def cell2951:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,56,some 56,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819]⟩
theorem check2951:(cell2951.cap (2:Fin 18)).grade<cell2951.lowerGrade-cell2951.off:=by decide +kernel
def cell2952:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,57,some 57,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check2952:(cell2952.cap (2:Fin 18)).grade<cell2952.lowerGrade-cell2952.off:=by decide +kernel
private def rows2953 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,56,some 56,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩]
private theorem paid2953 : EarlyJoinStockPairs.checked rows2953 = true := by decide +kernel
theorem route2953 (i : Fin 7) : (rows2953.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2953 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2799

-- Source: Research6969.PairReceipts148
section Z6969Source2800
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2960 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,56,some 56,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1774]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1775]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1776]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1777]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1778]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1779]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1780]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1781]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1782]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1783]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,21,some 21,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1784]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,22,some 22,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,23,some 23,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,56,some 56,24,some 24,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1787]⟩,2,markedAxisWhole⟩]
private theorem paid2960 : EarlyJoinStockPairs.checked rows2960 = true := by decide +kernel
theorem route2960 (i : Fin 18) : (rows2960.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2960 i

def cell2978:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,25,some 25,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1788]⟩
theorem check2978:(cell2978.cap (2:Fin 18)).grade<cell2978.lowerGrade-cell2978.off:=by decide +kernel
def cell2979:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,26,some 26,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check2979:(cell2979.cap (2:Fin 18)).grade<cell2979.lowerGrade-cell2979.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2800

-- Source: Research6969.PairReceipts149
section Z6969Source2801
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2980:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,27,some 27,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check2980:(cell2980.cap (2:Fin 18)).grade<cell2980.lowerGrade-cell2980.off:=by decide +kernel
def cell2981:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,28,some 28,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1791]⟩
theorem check2981:(cell2981.cap (2:Fin 18)).grade<cell2981.lowerGrade-cell2981.off:=by decide +kernel
def cell2982:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,29,some 29,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check2982:(cell2982.cap (2:Fin 18)).grade<cell2982.lowerGrade-cell2982.off:=by decide +kernel
def cell2983:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,30,some 30,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check2983:(cell2983.cap (2:Fin 18)).grade<cell2983.lowerGrade-cell2983.off:=by decide +kernel
def cell2984:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,31,some 31,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check2984:(cell2984.cap (2:Fin 18)).grade<cell2984.lowerGrade-cell2984.off:=by decide +kernel
def cell2985:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,32,some 32,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1795]⟩
theorem check2985:(cell2985.cap (2:Fin 18)).grade<cell2985.lowerGrade-cell2985.off:=by decide +kernel
def cell2986:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,33,some 33,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check2986:(cell2986.cap (2:Fin 18)).grade<cell2986.lowerGrade-cell2986.off:=by decide +kernel
def cell2987:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,34,some 34,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check2987:(cell2987.cap (2:Fin 18)).grade<cell2987.lowerGrade-cell2987.off:=by decide +kernel
def cell2988:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,35,some 35,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1798]⟩
theorem check2988:(cell2988.cap (2:Fin 18)).grade<cell2988.lowerGrade-cell2988.off:=by decide +kernel
def cell2989:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,36,some 36,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check2989:(cell2989.cap (2:Fin 18)).grade<cell2989.lowerGrade-cell2989.off:=by decide +kernel
def cell2990:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,37,some 37,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check2990:(cell2990.cap (2:Fin 18)).grade<cell2990.lowerGrade-cell2990.off:=by decide +kernel
def cell2991:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,38,some 38,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check2991:(cell2991.cap (2:Fin 18)).grade<cell2991.lowerGrade-cell2991.off:=by decide +kernel
def cell2992:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,39,some 39,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802]⟩
theorem check2992:(cell2992.cap (2:Fin 18)).grade<cell2992.lowerGrade-cell2992.off:=by decide +kernel
def cell2993:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,40,some 40,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check2993:(cell2993.cap (2:Fin 18)).grade<cell2993.lowerGrade-cell2993.off:=by decide +kernel
def cell2994:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,41,some 41,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check2994:(cell2994.cap (2:Fin 18)).grade<cell2994.lowerGrade-cell2994.off:=by decide +kernel
def cell2995:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,42,some 42,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check2995:(cell2995.cap (2:Fin 18)).grade<cell2995.lowerGrade-cell2995.off:=by decide +kernel
def cell2996:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,43,some 43,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check2996:(cell2996.cap (2:Fin 18)).grade<cell2996.lowerGrade-cell2996.off:=by decide +kernel
def cell2997:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,44,some 44,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check2997:(cell2997.cap (2:Fin 18)).grade<cell2997.lowerGrade-cell2997.off:=by decide +kernel
def cell2998:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,45,some 45,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check2998:(cell2998.cap (2:Fin 18)).grade<cell2998.lowerGrade-cell2998.off:=by decide +kernel
def cell2999:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,46,some 46,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check2999:(cell2999.cap (2:Fin 18)).grade<cell2999.lowerGrade-cell2999.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2801

-- Source: Research6969.PairReceipts150
section Z6969Source2802
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3000:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,47,some 47,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3000:(cell3000.cap (2:Fin 18)).grade<cell3000.lowerGrade-cell3000.off:=by decide +kernel
def cell3001:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,48,some 48,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3001:(cell3001.cap (2:Fin 18)).grade<cell3001.lowerGrade-cell3001.off:=by decide +kernel
def cell3002:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,49,some 49,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1812]⟩
theorem check3002:(cell3002.cap (2:Fin 18)).grade<cell3002.lowerGrade-cell3002.off:=by decide +kernel
def cell3003:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,50,some 50,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813]⟩
theorem check3003:(cell3003.cap (2:Fin 18)).grade<cell3003.lowerGrade-cell3003.off:=by decide +kernel
def cell3004:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,51,some 51,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3004:(cell3004.cap (2:Fin 18)).grade<cell3004.lowerGrade-cell3004.off:=by decide +kernel
def cell3005:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,52,some 52,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3005:(cell3005.cap (2:Fin 18)).grade<cell3005.lowerGrade-cell3005.off:=by decide +kernel
def cell3006:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,53,some 53,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3006:(cell3006.cap (2:Fin 18)).grade<cell3006.lowerGrade-cell3006.off:=by decide +kernel
def cell3007:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,54,some 54,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3007:(cell3007.cap (2:Fin 18)).grade<cell3007.lowerGrade-cell3007.off:=by decide +kernel
def cell3008:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,55,some 55,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3008:(cell3008.cap (2:Fin 18)).grade<cell3008.lowerGrade-cell3008.off:=by decide +kernel
def cell3009:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,56,some 56,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1819]⟩
theorem check3009:(cell3009.cap (2:Fin 18)).grade<cell3009.lowerGrade-cell3009.off:=by decide +kernel
private def rows3010 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,55,some 55,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩]
private theorem paid3010 : EarlyJoinStockPairs.checked rows3010 = true := by decide +kernel
theorem route3010 (i : Fin 10) : (rows3010.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3010 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2802

-- Source: Research6969.PairReceipts151
section Z6969Source2803
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3020 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,55,some 55,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1774]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1775]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1776]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1777]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1778]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1779]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1780]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1781]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1782]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1783]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,21,some 21,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1784]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,22,some 22,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,23,some 23,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,2,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,55,some 55,24,some 24,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1787]⟩,2,markedAxisWhole⟩]
private theorem paid3020 : EarlyJoinStockPairs.checked rows3020 = true := by decide +kernel
theorem route3020 (i : Fin 15) : (rows3020.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3020 i

def cell3035:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,25,some 25,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1788]⟩
theorem check3035:(cell3035.cap (2:Fin 18)).grade<cell3035.lowerGrade-cell3035.off:=by decide +kernel
def cell3036:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,26,some 26,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3036:(cell3036.cap (2:Fin 18)).grade<cell3036.lowerGrade-cell3036.off:=by decide +kernel
def cell3037:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,27,some 27,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3037:(cell3037.cap (2:Fin 18)).grade<cell3037.lowerGrade-cell3037.off:=by decide +kernel
def cell3038:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,28,some 28,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1791]⟩
theorem check3038:(cell3038.cap (2:Fin 18)).grade<cell3038.lowerGrade-cell3038.off:=by decide +kernel
def cell3039:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,29,some 29,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3039:(cell3039.cap (2:Fin 18)).grade<cell3039.lowerGrade-cell3039.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2803
