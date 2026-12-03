import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes44
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts186
section Z6969Source2924
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3720:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,51,some 51,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3720:(cell3720.cap (3:Fin 18)).grade<cell3720.lowerGrade-cell3720.off:=by decide +kernel
def cell3721:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,52,some 52,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3721:(cell3721.cap (3:Fin 18)).grade<cell3721.lowerGrade-cell3721.off:=by decide +kernel
def cell3722:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,53,some 53,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3722:(cell3722.cap (3:Fin 18)).grade<cell3722.lowerGrade-cell3722.off:=by decide +kernel
def cell3723:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,54,some 54,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3723:(cell3723.cap (3:Fin 18)).grade<cell3723.lowerGrade-cell3723.off:=by decide +kernel
def cell3724:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,55,some 55,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3724:(cell3724.cap (3:Fin 18)).grade<cell3724.lowerGrade-cell3724.off:=by decide +kernel
def cell3725:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,56,some 56,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1819]⟩
theorem check3725:(cell3725.cap (3:Fin 18)).grade<cell3725.lowerGrade-cell3725.off:=by decide +kernel
private def rows3726 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,55,some 55,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1774]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1775]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1776]⟩,3,separateIntersection⟩]
private theorem paid3726 : EarlyJoinStockPairs.checked rows3726 = true := by decide +kernel
theorem route3726 (i : Fin 14) : (rows3726.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3726 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2924

-- Source: Research6969.PairReceipts187
section Z6969Source2925
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3740 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,55,some 55,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1777]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1778]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1779]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,21,some 21,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1784]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,22,some 22,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,23,some 23,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,55,some 55,24,some 24,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1787]⟩,3,markedAxisIntersection⟩]
private theorem paid3740 : EarlyJoinStockPairs.checked rows3740 = true := by decide +kernel
theorem route3740 (i : Fin 11) : (rows3740.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3740 i

def cell3751:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,25,some 25,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1788]⟩
theorem check3751:(cell3751.cap (3:Fin 18)).grade<cell3751.lowerGrade-cell3751.off:=by decide +kernel
def cell3752:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,26,some 26,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3752:(cell3752.cap (3:Fin 18)).grade<cell3752.lowerGrade-cell3752.off:=by decide +kernel
def cell3753:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,27,some 27,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3753:(cell3753.cap (3:Fin 18)).grade<cell3753.lowerGrade-cell3753.off:=by decide +kernel
def cell3754:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,28,some 28,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1791]⟩
theorem check3754:(cell3754.cap (3:Fin 18)).grade<cell3754.lowerGrade-cell3754.off:=by decide +kernel
def cell3755:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,29,some 29,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3755:(cell3755.cap (3:Fin 18)).grade<cell3755.lowerGrade-cell3755.off:=by decide +kernel
def cell3756:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,30,some 30,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check3756:(cell3756.cap (3:Fin 18)).grade<cell3756.lowerGrade-cell3756.off:=by decide +kernel
def cell3757:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,31,some 31,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check3757:(cell3757.cap (3:Fin 18)).grade<cell3757.lowerGrade-cell3757.off:=by decide +kernel
def cell3758:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,32,some 32,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1795]⟩
theorem check3758:(cell3758.cap (3:Fin 18)).grade<cell3758.lowerGrade-cell3758.off:=by decide +kernel
def cell3759:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,33,some 33,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3759:(cell3759.cap (3:Fin 18)).grade<cell3759.lowerGrade-cell3759.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2925

-- Source: Research6969.PairReceipts188
section Z6969Source2926
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3760:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,34,some 34,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3760:(cell3760.cap (3:Fin 18)).grade<cell3760.lowerGrade-cell3760.off:=by decide +kernel
def cell3761:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,35,some 35,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1798]⟩
theorem check3761:(cell3761.cap (3:Fin 18)).grade<cell3761.lowerGrade-cell3761.off:=by decide +kernel
def cell3762:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,36,some 36,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3762:(cell3762.cap (3:Fin 18)).grade<cell3762.lowerGrade-cell3762.off:=by decide +kernel
def cell3763:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,37,some 37,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3763:(cell3763.cap (3:Fin 18)).grade<cell3763.lowerGrade-cell3763.off:=by decide +kernel
def cell3764:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,38,some 38,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3764:(cell3764.cap (3:Fin 18)).grade<cell3764.lowerGrade-cell3764.off:=by decide +kernel
def cell3765:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,39,some 39,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802]⟩
theorem check3765:(cell3765.cap (3:Fin 18)).grade<cell3765.lowerGrade-cell3765.off:=by decide +kernel
def cell3766:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,40,some 40,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3766:(cell3766.cap (3:Fin 18)).grade<cell3766.lowerGrade-cell3766.off:=by decide +kernel
def cell3767:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,41,some 41,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3767:(cell3767.cap (3:Fin 18)).grade<cell3767.lowerGrade-cell3767.off:=by decide +kernel
def cell3768:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,42,some 42,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3768:(cell3768.cap (3:Fin 18)).grade<cell3768.lowerGrade-cell3768.off:=by decide +kernel
def cell3769:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,43,some 43,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check3769:(cell3769.cap (3:Fin 18)).grade<cell3769.lowerGrade-cell3769.off:=by decide +kernel
def cell3770:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,44,some 44,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check3770:(cell3770.cap (3:Fin 18)).grade<cell3770.lowerGrade-cell3770.off:=by decide +kernel
def cell3771:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,45,some 45,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check3771:(cell3771.cap (3:Fin 18)).grade<cell3771.lowerGrade-cell3771.off:=by decide +kernel
def cell3772:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,46,some 46,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3772:(cell3772.cap (3:Fin 18)).grade<cell3772.lowerGrade-cell3772.off:=by decide +kernel
def cell3773:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,47,some 47,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3773:(cell3773.cap (3:Fin 18)).grade<cell3773.lowerGrade-cell3773.off:=by decide +kernel
def cell3774:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,48,some 48,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3774:(cell3774.cap (3:Fin 18)).grade<cell3774.lowerGrade-cell3774.off:=by decide +kernel
def cell3775:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,49,some 49,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1812]⟩
theorem check3775:(cell3775.cap (3:Fin 18)).grade<cell3775.lowerGrade-cell3775.off:=by decide +kernel
def cell3776:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,50,some 50,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813]⟩
theorem check3776:(cell3776.cap (3:Fin 18)).grade<cell3776.lowerGrade-cell3776.off:=by decide +kernel
def cell3777:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,51,some 51,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3777:(cell3777.cap (3:Fin 18)).grade<cell3777.lowerGrade-cell3777.off:=by decide +kernel
def cell3778:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,52,some 52,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3778:(cell3778.cap (3:Fin 18)).grade<cell3778.lowerGrade-cell3778.off:=by decide +kernel
def cell3779:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,53,some 53,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3779:(cell3779.cap (3:Fin 18)).grade<cell3779.lowerGrade-cell3779.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2926

-- Source: Research6969.PairReceipts189
section Z6969Source2927
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3780:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,54,some 54,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3780:(cell3780.cap (3:Fin 18)).grade<cell3780.lowerGrade-cell3780.off:=by decide +kernel
def cell3781:EarlyJoinPairCell.Row:=⟨50,63,10,2,55,some 55,55,some 55,257319,[EarlyJoinMeasuredChoices.test74],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3781:(cell3781.cap (3:Fin 18)).grade<cell3781.lowerGrade-cell3781.off:=by decide +kernel
private def rows3782 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,54,some 54,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1774]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1775]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1776]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1777]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1778]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1779]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisIntersection⟩]
private theorem paid3782 : EarlyJoinStockPairs.checked rows3782 = true := by decide +kernel
theorem route3782 (i : Fin 18) : (rows3782.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3782 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2927

-- Source: Research6969.PairReceipts190
section Z6969Source2928
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3800 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,54,some 54,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,21,some 21,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1784]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,22,some 22,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,23,some 23,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,54,some 54,24,some 24,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1787]⟩,3,markedAxisIntersection⟩]
private theorem paid3800 : EarlyJoinStockPairs.checked rows3800 = true := by decide +kernel
theorem route3800 (i : Fin 7) : (rows3800.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3800 i

def cell3807:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,25,some 25,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1788]⟩
theorem check3807:(cell3807.cap (3:Fin 18)).grade<cell3807.lowerGrade-cell3807.off:=by decide +kernel
def cell3808:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,26,some 26,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3808:(cell3808.cap (3:Fin 18)).grade<cell3808.lowerGrade-cell3808.off:=by decide +kernel
def cell3809:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,27,some 27,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3809:(cell3809.cap (3:Fin 18)).grade<cell3809.lowerGrade-cell3809.off:=by decide +kernel
def cell3810:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,28,some 28,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1791]⟩
theorem check3810:(cell3810.cap (3:Fin 18)).grade<cell3810.lowerGrade-cell3810.off:=by decide +kernel
def cell3811:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,29,some 29,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3811:(cell3811.cap (3:Fin 18)).grade<cell3811.lowerGrade-cell3811.off:=by decide +kernel
def cell3812:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,30,some 30,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check3812:(cell3812.cap (3:Fin 18)).grade<cell3812.lowerGrade-cell3812.off:=by decide +kernel
def cell3813:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,31,some 31,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check3813:(cell3813.cap (3:Fin 18)).grade<cell3813.lowerGrade-cell3813.off:=by decide +kernel
def cell3814:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,32,some 32,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1795]⟩
theorem check3814:(cell3814.cap (3:Fin 18)).grade<cell3814.lowerGrade-cell3814.off:=by decide +kernel
def cell3815:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,33,some 33,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3815:(cell3815.cap (3:Fin 18)).grade<cell3815.lowerGrade-cell3815.off:=by decide +kernel
def cell3816:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,34,some 34,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3816:(cell3816.cap (3:Fin 18)).grade<cell3816.lowerGrade-cell3816.off:=by decide +kernel
def cell3817:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,35,some 35,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798]⟩
theorem check3817:(cell3817.cap (3:Fin 18)).grade<cell3817.lowerGrade-cell3817.off:=by decide +kernel
def cell3818:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,36,some 36,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3818:(cell3818.cap (3:Fin 18)).grade<cell3818.lowerGrade-cell3818.off:=by decide +kernel
def cell3819:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,37,some 37,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3819:(cell3819.cap (3:Fin 18)).grade<cell3819.lowerGrade-cell3819.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2928

-- Source: Research6969.PairReceipts191
section Z6969Source2929
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3820:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,38,some 38,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3820:(cell3820.cap (3:Fin 18)).grade<cell3820.lowerGrade-cell3820.off:=by decide +kernel
def cell3821:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,39,some 39,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802]⟩
theorem check3821:(cell3821.cap (3:Fin 18)).grade<cell3821.lowerGrade-cell3821.off:=by decide +kernel
def cell3822:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,40,some 40,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3822:(cell3822.cap (3:Fin 18)).grade<cell3822.lowerGrade-cell3822.off:=by decide +kernel
def cell3823:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,41,some 41,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3823:(cell3823.cap (3:Fin 18)).grade<cell3823.lowerGrade-cell3823.off:=by decide +kernel
def cell3824:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,42,some 42,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3824:(cell3824.cap (3:Fin 18)).grade<cell3824.lowerGrade-cell3824.off:=by decide +kernel
def cell3825:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,43,some 43,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check3825:(cell3825.cap (3:Fin 18)).grade<cell3825.lowerGrade-cell3825.off:=by decide +kernel
def cell3826:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,44,some 44,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check3826:(cell3826.cap (3:Fin 18)).grade<cell3826.lowerGrade-cell3826.off:=by decide +kernel
def cell3827:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,45,some 45,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check3827:(cell3827.cap (3:Fin 18)).grade<cell3827.lowerGrade-cell3827.off:=by decide +kernel
def cell3828:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,46,some 46,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3828:(cell3828.cap (3:Fin 18)).grade<cell3828.lowerGrade-cell3828.off:=by decide +kernel
def cell3829:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,47,some 47,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3829:(cell3829.cap (3:Fin 18)).grade<cell3829.lowerGrade-cell3829.off:=by decide +kernel
def cell3830:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,48,some 48,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3830:(cell3830.cap (3:Fin 18)).grade<cell3830.lowerGrade-cell3830.off:=by decide +kernel
def cell3831:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,49,some 49,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1812]⟩
theorem check3831:(cell3831.cap (3:Fin 18)).grade<cell3831.lowerGrade-cell3831.off:=by decide +kernel
def cell3832:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,50,some 50,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813]⟩
theorem check3832:(cell3832.cap (3:Fin 18)).grade<cell3832.lowerGrade-cell3832.off:=by decide +kernel
def cell3833:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,51,some 51,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3833:(cell3833.cap (3:Fin 18)).grade<cell3833.lowerGrade-cell3833.off:=by decide +kernel
def cell3834:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,52,some 52,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3834:(cell3834.cap (3:Fin 18)).grade<cell3834.lowerGrade-cell3834.off:=by decide +kernel
def cell3835:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,53,some 53,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3835:(cell3835.cap (3:Fin 18)).grade<cell3835.lowerGrade-cell3835.off:=by decide +kernel
def cell3836:EarlyJoinPairCell.Row:=⟨50,63,10,2,54,some 54,54,some 54,257319,[EarlyJoinMeasuredChoices.test73],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check3836:(cell3836.cap (3:Fin 18)).grade<cell3836.lowerGrade-cell3836.off:=by decide +kernel
private def rows3837 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 53,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩]
private theorem paid3837 : EarlyJoinStockPairs.checked rows3837 = true := by decide +kernel
theorem route3837 (i : Fin 3) : (rows3837.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3837 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2929

-- Source: Research6969.PairReceipts192
section Z6969Source2930
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3840 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 53,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1774]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1775]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1776]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1777]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1778]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1779]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,21,some 21,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1784]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,22,some 22,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,3,markedAxisIntersection⟩]
private theorem paid3840 : EarlyJoinStockPairs.checked rows3840 = true := by decide +kernel
theorem route3840 (i : Fin 20) : (rows3840.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3840 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2930

-- Source: Research6969.PairReceipts193
section Z6969Source2931
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3860 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 53,23,some 23,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,53,some 53,24,some 24,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1787]⟩,3,markedAxisIntersection⟩]
private theorem paid3860 : EarlyJoinStockPairs.checked rows3860 = true := by decide +kernel
theorem route3860 (i : Fin 2) : (rows3860.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3860 i

def cell3862:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,25,some 25,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1788]⟩
theorem check3862:(cell3862.cap (3:Fin 18)).grade<cell3862.lowerGrade-cell3862.off:=by decide +kernel
def cell3863:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,26,some 26,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3863:(cell3863.cap (3:Fin 18)).grade<cell3863.lowerGrade-cell3863.off:=by decide +kernel
def cell3864:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,27,some 27,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3864:(cell3864.cap (3:Fin 18)).grade<cell3864.lowerGrade-cell3864.off:=by decide +kernel
def cell3865:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,28,some 28,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1791]⟩
theorem check3865:(cell3865.cap (3:Fin 18)).grade<cell3865.lowerGrade-cell3865.off:=by decide +kernel
def cell3866:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,29,some 29,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3866:(cell3866.cap (3:Fin 18)).grade<cell3866.lowerGrade-cell3866.off:=by decide +kernel
def cell3867:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,30,some 30,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check3867:(cell3867.cap (3:Fin 18)).grade<cell3867.lowerGrade-cell3867.off:=by decide +kernel
def cell3868:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,31,some 31,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check3868:(cell3868.cap (3:Fin 18)).grade<cell3868.lowerGrade-cell3868.off:=by decide +kernel
def cell3869:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,32,some 32,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1795]⟩
theorem check3869:(cell3869.cap (3:Fin 18)).grade<cell3869.lowerGrade-cell3869.off:=by decide +kernel
def cell3870:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,33,some 33,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3870:(cell3870.cap (3:Fin 18)).grade<cell3870.lowerGrade-cell3870.off:=by decide +kernel
def cell3871:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,34,some 34,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3871:(cell3871.cap (3:Fin 18)).grade<cell3871.lowerGrade-cell3871.off:=by decide +kernel
def cell3872:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,35,some 35,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1798]⟩
theorem check3872:(cell3872.cap (3:Fin 18)).grade<cell3872.lowerGrade-cell3872.off:=by decide +kernel
def cell3873:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,36,some 36,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3873:(cell3873.cap (3:Fin 18)).grade<cell3873.lowerGrade-cell3873.off:=by decide +kernel
def cell3874:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,37,some 37,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3874:(cell3874.cap (3:Fin 18)).grade<cell3874.lowerGrade-cell3874.off:=by decide +kernel
def cell3875:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,38,some 38,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3875:(cell3875.cap (3:Fin 18)).grade<cell3875.lowerGrade-cell3875.off:=by decide +kernel
def cell3876:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,39,some 39,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802]⟩
theorem check3876:(cell3876.cap (3:Fin 18)).grade<cell3876.lowerGrade-cell3876.off:=by decide +kernel
def cell3877:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,40,some 40,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3877:(cell3877.cap (3:Fin 18)).grade<cell3877.lowerGrade-cell3877.off:=by decide +kernel
def cell3878:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,41,some 41,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3878:(cell3878.cap (3:Fin 18)).grade<cell3878.lowerGrade-cell3878.off:=by decide +kernel
def cell3879:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,42,some 42,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3879:(cell3879.cap (3:Fin 18)).grade<cell3879.lowerGrade-cell3879.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2931

-- Source: Research6969.PairReceipts194
section Z6969Source2932
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3880:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,43,some 43,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check3880:(cell3880.cap (3:Fin 18)).grade<cell3880.lowerGrade-cell3880.off:=by decide +kernel
def cell3881:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,44,some 44,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check3881:(cell3881.cap (3:Fin 18)).grade<cell3881.lowerGrade-cell3881.off:=by decide +kernel
def cell3882:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,45,some 45,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check3882:(cell3882.cap (3:Fin 18)).grade<cell3882.lowerGrade-cell3882.off:=by decide +kernel
def cell3883:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,46,some 46,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3883:(cell3883.cap (3:Fin 18)).grade<cell3883.lowerGrade-cell3883.off:=by decide +kernel
def cell3884:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,47,some 47,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3884:(cell3884.cap (3:Fin 18)).grade<cell3884.lowerGrade-cell3884.off:=by decide +kernel
def cell3885:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,48,some 48,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3885:(cell3885.cap (3:Fin 18)).grade<cell3885.lowerGrade-cell3885.off:=by decide +kernel
def cell3886:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,49,some 49,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1812]⟩
theorem check3886:(cell3886.cap (3:Fin 18)).grade<cell3886.lowerGrade-cell3886.off:=by decide +kernel
def cell3887:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,50,some 50,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1813]⟩
theorem check3887:(cell3887.cap (3:Fin 18)).grade<cell3887.lowerGrade-cell3887.off:=by decide +kernel
def cell3888:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,51,some 51,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3888:(cell3888.cap (3:Fin 18)).grade<cell3888.lowerGrade-cell3888.off:=by decide +kernel
def cell3889:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,52,some 52,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3889:(cell3889.cap (3:Fin 18)).grade<cell3889.lowerGrade-cell3889.off:=by decide +kernel
def cell3890:EarlyJoinPairCell.Row:=⟨50,63,10,2,53,some 53,53,some 53,257319,[EarlyJoinMeasuredChoices.test71],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check3890:(cell3890.cap (3:Fin 18)).grade<cell3890.lowerGrade-cell3890.off:=by decide +kernel
private def rows3891 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,52,some 52,0,some 0,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,1,some 1,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,2,some 2,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,3,some 3,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,4,some 4,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,5,some 5,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,6,some 6,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,7,some 7,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,8,some 8,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩]
private theorem paid3891 : EarlyJoinStockPairs.checked rows3891 = true := by decide +kernel
theorem route3891 (i : Fin 9) : (rows3891.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3891 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2932

-- Source: Research6969.PairReceipts195
section Z6969Source2933
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3900 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,52,some 52,9,some 9,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,10,some 10,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,11,some 11,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1774]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,12,some 12,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1775]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,13,some 13,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1776]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,14,some 14,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1777]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,15,some 15,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1778]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,16,some 16,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1779]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,17,some 17,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,18,some 18,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,19,some 19,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,20,some 20,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,21,some 21,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1784]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,22,some 22,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,23,some 23,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,52,some 52,24,some 24,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1787]⟩,3,markedAxisIntersection⟩]
private theorem paid3900 : EarlyJoinStockPairs.checked rows3900 = true := by decide +kernel
theorem route3900 (i : Fin 16) : (rows3900.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3900 i

def cell3916:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,25,some 25,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1788]⟩
theorem check3916:(cell3916.cap (3:Fin 18)).grade<cell3916.lowerGrade-cell3916.off:=by decide +kernel
def cell3917:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,26,some 26,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3917:(cell3917.cap (3:Fin 18)).grade<cell3917.lowerGrade-cell3917.off:=by decide +kernel
def cell3918:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,27,some 27,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3918:(cell3918.cap (3:Fin 18)).grade<cell3918.lowerGrade-cell3918.off:=by decide +kernel
def cell3919:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,28,some 28,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1791]⟩
theorem check3919:(cell3919.cap (3:Fin 18)).grade<cell3919.lowerGrade-cell3919.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2933

-- Source: Research6969.PairReceipts196
section Z6969Source2934
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3920:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,29,some 29,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3920:(cell3920.cap (3:Fin 18)).grade<cell3920.lowerGrade-cell3920.off:=by decide +kernel
def cell3921:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,30,some 30,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check3921:(cell3921.cap (3:Fin 18)).grade<cell3921.lowerGrade-cell3921.off:=by decide +kernel
def cell3922:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,31,some 31,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check3922:(cell3922.cap (3:Fin 18)).grade<cell3922.lowerGrade-cell3922.off:=by decide +kernel
def cell3923:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,32,some 32,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1795]⟩
theorem check3923:(cell3923.cap (3:Fin 18)).grade<cell3923.lowerGrade-cell3923.off:=by decide +kernel
def cell3924:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,33,some 33,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3924:(cell3924.cap (3:Fin 18)).grade<cell3924.lowerGrade-cell3924.off:=by decide +kernel
def cell3925:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,34,some 34,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3925:(cell3925.cap (3:Fin 18)).grade<cell3925.lowerGrade-cell3925.off:=by decide +kernel
def cell3926:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,35,some 35,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1798]⟩
theorem check3926:(cell3926.cap (3:Fin 18)).grade<cell3926.lowerGrade-cell3926.off:=by decide +kernel
def cell3927:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,36,some 36,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3927:(cell3927.cap (3:Fin 18)).grade<cell3927.lowerGrade-cell3927.off:=by decide +kernel
def cell3928:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,37,some 37,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3928:(cell3928.cap (3:Fin 18)).grade<cell3928.lowerGrade-cell3928.off:=by decide +kernel
def cell3929:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,38,some 38,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3929:(cell3929.cap (3:Fin 18)).grade<cell3929.lowerGrade-cell3929.off:=by decide +kernel
def cell3930:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,39,some 39,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802]⟩
theorem check3930:(cell3930.cap (3:Fin 18)).grade<cell3930.lowerGrade-cell3930.off:=by decide +kernel
def cell3931:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,40,some 40,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3931:(cell3931.cap (3:Fin 18)).grade<cell3931.lowerGrade-cell3931.off:=by decide +kernel
def cell3932:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,41,some 41,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3932:(cell3932.cap (3:Fin 18)).grade<cell3932.lowerGrade-cell3932.off:=by decide +kernel
def cell3933:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,42,some 42,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3933:(cell3933.cap (3:Fin 18)).grade<cell3933.lowerGrade-cell3933.off:=by decide +kernel
def cell3934:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,43,some 43,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check3934:(cell3934.cap (3:Fin 18)).grade<cell3934.lowerGrade-cell3934.off:=by decide +kernel
def cell3935:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,44,some 44,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check3935:(cell3935.cap (3:Fin 18)).grade<cell3935.lowerGrade-cell3935.off:=by decide +kernel
def cell3936:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,45,some 45,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check3936:(cell3936.cap (3:Fin 18)).grade<cell3936.lowerGrade-cell3936.off:=by decide +kernel
def cell3937:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,46,some 46,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3937:(cell3937.cap (3:Fin 18)).grade<cell3937.lowerGrade-cell3937.off:=by decide +kernel
def cell3938:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,47,some 47,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3938:(cell3938.cap (3:Fin 18)).grade<cell3938.lowerGrade-cell3938.off:=by decide +kernel
def cell3939:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,48,some 48,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3939:(cell3939.cap (3:Fin 18)).grade<cell3939.lowerGrade-cell3939.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2934

-- Source: Research6969.PairReceipts197
section Z6969Source2935
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3940:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,49,some 49,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1812]⟩
theorem check3940:(cell3940.cap (3:Fin 18)).grade<cell3940.lowerGrade-cell3940.off:=by decide +kernel
def cell3941:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,50,some 50,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1813]⟩
theorem check3941:(cell3941.cap (3:Fin 18)).grade<cell3941.lowerGrade-cell3941.off:=by decide +kernel
def cell3942:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,51,some 51,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3942:(cell3942.cap (3:Fin 18)).grade<cell3942.lowerGrade-cell3942.off:=by decide +kernel
def cell3943:EarlyJoinPairCell.Row:=⟨50,63,10,2,52,some 52,52,some 52,257319,[EarlyJoinMeasuredChoices.test69],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3943:(cell3943.cap (3:Fin 18)).grade<cell3943.lowerGrade-cell3943.off:=by decide +kernel
private def rows3944 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,51,some 51,0,some 0,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,1,some 1,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,2,some 2,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,3,some 3,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,4,some 4,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,5,some 5,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,6,some 6,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,7,some 7,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,8,some 8,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,9,some 9,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,10,some 10,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,11,some 11,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1774]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,12,some 12,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1775]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,13,some 13,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1776]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,14,some 14,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1777]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,15,some 15,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1778]⟩,3,separateIntersection⟩]
private theorem paid3944 : EarlyJoinStockPairs.checked rows3944 = true := by decide +kernel
theorem route3944 (i : Fin 16) : (rows3944.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3944 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2935
