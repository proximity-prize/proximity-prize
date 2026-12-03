import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes39
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts159
section Z6969Source2865
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3180:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,39,some 39,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check3180:(cell3180.cap (2:Fin 18)).grade<cell3180.lowerGrade-cell3180.off:=by decide +kernel
private def rows3181 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,38,some 38,0,some 0,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,1,some 1,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,2,some 2,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,3,some 3,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,4,some 4,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,5,some 5,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,6,some 6,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,7,some 7,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,8,some 8,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,9,some 9,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,10,some 10,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,11,some 11,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,12,some 12,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,13,some 13,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,14,some 14,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,15,some 15,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,16,some 16,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1837]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,17,some 17,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,18,some 18,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid3181 : EarlyJoinStockPairs.checked rows3181 = true := by decide +kernel
theorem route3181 (i : Fin 19) : (rows3181.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3181 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2865

-- Source: Research6969.PairReceipts160
section Z6969Source2866
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3200 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,38,some 38,19,some 19,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,20,some 20,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,21,some 21,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,22,some 22,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,23,some 23,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,24,some 24,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,25,some 25,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,26,some 26,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,27,some 27,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,28,some 28,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,29,some 29,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,30,some 30,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩,2,markedAxisIntersection⟩]
private theorem paid3200 : EarlyJoinStockPairs.checked rows3200 = true := by decide +kernel
theorem route3200 (i : Fin 12) : (rows3200.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3200 i

def cell3212:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,31,some 31,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1852]⟩
theorem check3212:(cell3212.cap (2:Fin 18)).grade<cell3212.lowerGrade-cell3212.off:=by decide +kernel
def cell3213:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,32,some 32,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1853]⟩
theorem check3213:(cell3213.cap (2:Fin 18)).grade<cell3213.lowerGrade-cell3213.off:=by decide +kernel
def cell3214:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,33,some 33,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1854]⟩
theorem check3214:(cell3214.cap (2:Fin 18)).grade<cell3214.lowerGrade-cell3214.off:=by decide +kernel
def cell3215:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,34,some 34,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check3215:(cell3215.cap (2:Fin 18)).grade<cell3215.lowerGrade-cell3215.off:=by decide +kernel
def cell3216:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,35,some 35,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check3216:(cell3216.cap (2:Fin 18)).grade<cell3216.lowerGrade-cell3216.off:=by decide +kernel
def cell3217:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,36,some 36,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check3217:(cell3217.cap (2:Fin 18)).grade<cell3217.lowerGrade-cell3217.off:=by decide +kernel
def cell3218:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,37,some 37,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check3218:(cell3218.cap (2:Fin 18)).grade<cell3218.lowerGrade-cell3218.off:=by decide +kernel
def cell3219:EarlyJoinPairCell.Row:=⟨50,63,10,3,38,some 38,38,some 38,385979,[EarlyJoinMeasuredChoices.test1092],[EarlyJoinAxisChoices.test1859]⟩
theorem check3219:(cell3219.cap (2:Fin 18)).grade<cell3219.lowerGrade-cell3219.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2866

-- Source: Research6969.PairReceipts170
section Z6969Source2867
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3400 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,722,12,1,1,some 1,0,none,128659,[],[]⟩,2,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,0,some 0,0,none,128659,[],[]⟩,2,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,2,52,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,2,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨64,722,12,2,51,some 51,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,49,some 50,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,2,⟨(.node 8039080995555595),.intersection,.impossible,289917⟩⟩,
  ⟨⟨64,722,12,2,49,some 50,0,none,289917,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test118],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,45,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test55,EarlyJoinMeasuredChoices.test56],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,2,⟨(.node 8044526736652215),.intersection,.impossible,294092⟩⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,294092,[EarlyJoinMeasuredChoices.test124,EarlyJoinMeasuredChoices.test140],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,2,⟨(.node 8065035025852054),.intersection,.impossible,300842⟩⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,300842,[EarlyJoinMeasuredChoices.test164,EarlyJoinMeasuredChoices.test165],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,2,⟨(.node 12162291808075397),.intersection,.impossible,304553⟩⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,304553,[EarlyJoinMeasuredChoices.test216,EarlyJoinMeasuredChoices.test230],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,23,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test29,EarlyJoinMeasuredChoices.test32],[]⟩,2,⟨(.node 8099606472846463),.intersection,.impossible,304158⟩⟩,
  ⟨⟨64,722,12,2,23,some 24,0,none,304158,[EarlyJoinMeasuredChoices.test215,EarlyJoinMeasuredChoices.test216],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test25,EarlyJoinMeasuredChoices.test26],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,17,some 20,0,none,257319,[],[]⟩,2,surfaceWhole⟩]
private theorem paid3400 : EarlyJoinStockPairs.checked rows3400 = true := by decide +kernel
theorem route3400 (i : Fin 19) : (rows3400.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3400 i

def cell3403:EarlyJoinPairCell.Row:=⟨64,722,12,2,52,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test116,EarlyJoinMeasuredChoices.test117],[]⟩
theorem check3403:(cell3403.cap (2:Fin 18)).grade<cell3403.lowerGrade-cell3403.off:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2867

-- Source: Research6969.PairReceipts271
section Z6969Source2868
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5420:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5420:EarlyJoinThreeRule.check cell5420 (2:Fin 18)=true:=by decide +kernel
def cell5421:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5421:EarlyJoinThreeRule.check cell5421 (2:Fin 18)=true:=by decide +kernel
def cell5422:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5422:EarlyJoinThreeRule.check cell5422 (2:Fin 18)=true:=by decide +kernel
def cell5423:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5423:EarlyJoinThreeRule.check cell5423 (2:Fin 18)=true:=by decide +kernel
def cell5424:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5424:EarlyJoinThreeRule.check cell5424 (2:Fin 18)=true:=by decide +kernel
def cell5425:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5425:EarlyJoinThreeRule.check cell5425 (2:Fin 18)=true:=by decide +kernel
def cell5426:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5426:EarlyJoinThreeRule.check cell5426 (2:Fin 18)=true:=by decide +kernel
def cell5427:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5427:EarlyJoinThreeRule.check cell5427 (2:Fin 18)=true:=by decide +kernel
def cell5428:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5428:EarlyJoinThreeRule.check cell5428 (2:Fin 18)=true:=by decide +kernel
def cell5429:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5429:EarlyJoinThreeRule.check cell5429 (2:Fin 18)=true:=by decide +kernel
def cell5430:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5430:EarlyJoinThreeRule.check cell5430 (2:Fin 18)=true:=by decide +kernel
def cell5431:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5431:EarlyJoinThreeRule.check cell5431 (2:Fin 18)=true:=by decide +kernel
def cell5432:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5432:EarlyJoinThreeRule.check cell5432 (2:Fin 18)=true:=by decide +kernel
def cell5433:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5433:EarlyJoinThreeRule.check cell5433 (2:Fin 18)=true:=by decide +kernel
def cell5434:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5434:EarlyJoinThreeRule.check cell5434 (2:Fin 18)=true:=by decide +kernel
def cell5435:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5435:EarlyJoinThreeRule.check cell5435 (2:Fin 18)=true:=by decide +kernel
def cell5436:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5436:EarlyJoinThreeRule.check cell5436 (2:Fin 18)=true:=by decide +kernel
def cell5437:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5437:EarlyJoinThreeRule.check cell5437 (2:Fin 18)=true:=by decide +kernel
def cell5438:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5438:EarlyJoinThreeRule.check cell5438 (2:Fin 18)=true:=by decide +kernel
def cell5439:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5439:EarlyJoinThreeRule.check cell5439 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2868

-- Source: Research6969.PairReceipts272
section Z6969Source2869
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5440:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5440:EarlyJoinThreeRule.check cell5440 (2:Fin 18)=true:=by decide +kernel
def cell5441:EarlyJoinPairCell.Row:=⟨50,50,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5441:EarlyJoinThreeRule.check cell5441 (2:Fin 18)=true:=by decide +kernel
private def rows5442 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨51,51,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5442 : EarlyJoinStockPairs.checked rows5442 = true := by decide +kernel
theorem route5442 (i : Fin 11) : (rows5442.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5442 i

def cell5453:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩
theorem check5453:EarlyJoinThreeRule.check cell5453 (2:Fin 18)=true:=by decide +kernel
def cell5454:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5454:EarlyJoinThreeRule.check cell5454 (2:Fin 18)=true:=by decide +kernel
def cell5455:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5455:EarlyJoinThreeRule.check cell5455 (2:Fin 18)=true:=by decide +kernel
def cell5456:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5456:EarlyJoinThreeRule.check cell5456 (2:Fin 18)=true:=by decide +kernel
def cell5457:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5457:EarlyJoinThreeRule.check cell5457 (2:Fin 18)=true:=by decide +kernel
def cell5458:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5458:EarlyJoinThreeRule.check cell5458 (2:Fin 18)=true:=by decide +kernel
def cell5459:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5459:EarlyJoinThreeRule.check cell5459 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2869

-- Source: Research6969.PairReceipts273
section Z6969Source2870
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5460:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5460:EarlyJoinThreeRule.check cell5460 (2:Fin 18)=true:=by decide +kernel
def cell5461:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5461:EarlyJoinThreeRule.check cell5461 (2:Fin 18)=true:=by decide +kernel
def cell5462:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5462:EarlyJoinThreeRule.check cell5462 (2:Fin 18)=true:=by decide +kernel
def cell5463:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5463:EarlyJoinThreeRule.check cell5463 (2:Fin 18)=true:=by decide +kernel
def cell5464:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5464:EarlyJoinThreeRule.check cell5464 (2:Fin 18)=true:=by decide +kernel
def cell5465:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5465:EarlyJoinThreeRule.check cell5465 (2:Fin 18)=true:=by decide +kernel
def cell5466:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5466:EarlyJoinThreeRule.check cell5466 (2:Fin 18)=true:=by decide +kernel
def cell5467:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5467:EarlyJoinThreeRule.check cell5467 (2:Fin 18)=true:=by decide +kernel
def cell5468:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5468:EarlyJoinThreeRule.check cell5468 (2:Fin 18)=true:=by decide +kernel
def cell5469:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5469:EarlyJoinThreeRule.check cell5469 (2:Fin 18)=true:=by decide +kernel
def cell5470:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5470:EarlyJoinThreeRule.check cell5470 (2:Fin 18)=true:=by decide +kernel
def cell5471:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5471:EarlyJoinThreeRule.check cell5471 (2:Fin 18)=true:=by decide +kernel
def cell5472:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5472:EarlyJoinThreeRule.check cell5472 (2:Fin 18)=true:=by decide +kernel
def cell5473:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5473:EarlyJoinThreeRule.check cell5473 (2:Fin 18)=true:=by decide +kernel
def cell5474:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5474:EarlyJoinThreeRule.check cell5474 (2:Fin 18)=true:=by decide +kernel
def cell5475:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5475:EarlyJoinThreeRule.check cell5475 (2:Fin 18)=true:=by decide +kernel
def cell5476:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5476:EarlyJoinThreeRule.check cell5476 (2:Fin 18)=true:=by decide +kernel
def cell5477:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5477:EarlyJoinThreeRule.check cell5477 (2:Fin 18)=true:=by decide +kernel
def cell5478:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5478:EarlyJoinThreeRule.check cell5478 (2:Fin 18)=true:=by decide +kernel
def cell5479:EarlyJoinPairCell.Row:=⟨51,51,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5479:EarlyJoinThreeRule.check cell5479 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2870

-- Source: Research6969.PairReceipts274
section Z6969Source2871
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨52,52,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5480 : EarlyJoinStockPairs.checked rows5480 = true := by decide +kernel
theorem route5480 (i : Fin 11) : (rows5480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5480 i

def cell5491:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩
theorem check5491:EarlyJoinThreeRule.check cell5491 (2:Fin 18)=true:=by decide +kernel
def cell5492:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5492:EarlyJoinThreeRule.check cell5492 (2:Fin 18)=true:=by decide +kernel
def cell5493:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5493:EarlyJoinThreeRule.check cell5493 (2:Fin 18)=true:=by decide +kernel
def cell5494:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5494:EarlyJoinThreeRule.check cell5494 (2:Fin 18)=true:=by decide +kernel
def cell5495:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5495:EarlyJoinThreeRule.check cell5495 (2:Fin 18)=true:=by decide +kernel
def cell5496:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5496:EarlyJoinThreeRule.check cell5496 (2:Fin 18)=true:=by decide +kernel
def cell5497:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5497:EarlyJoinThreeRule.check cell5497 (2:Fin 18)=true:=by decide +kernel
def cell5498:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5498:EarlyJoinThreeRule.check cell5498 (2:Fin 18)=true:=by decide +kernel
def cell5499:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5499:EarlyJoinThreeRule.check cell5499 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2871

-- Source: Research6969.PairReceipts275
section Z6969Source2872
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5500:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5500:EarlyJoinThreeRule.check cell5500 (2:Fin 18)=true:=by decide +kernel
def cell5501:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5501:EarlyJoinThreeRule.check cell5501 (2:Fin 18)=true:=by decide +kernel
def cell5502:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5502:EarlyJoinThreeRule.check cell5502 (2:Fin 18)=true:=by decide +kernel
def cell5503:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5503:EarlyJoinThreeRule.check cell5503 (2:Fin 18)=true:=by decide +kernel
def cell5504:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5504:EarlyJoinThreeRule.check cell5504 (2:Fin 18)=true:=by decide +kernel
def cell5505:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5505:EarlyJoinThreeRule.check cell5505 (2:Fin 18)=true:=by decide +kernel
def cell5506:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5506:EarlyJoinThreeRule.check cell5506 (2:Fin 18)=true:=by decide +kernel
def cell5507:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5507:EarlyJoinThreeRule.check cell5507 (2:Fin 18)=true:=by decide +kernel
def cell5508:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5508:EarlyJoinThreeRule.check cell5508 (2:Fin 18)=true:=by decide +kernel
def cell5509:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5509:EarlyJoinThreeRule.check cell5509 (2:Fin 18)=true:=by decide +kernel
def cell5510:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5510:EarlyJoinThreeRule.check cell5510 (2:Fin 18)=true:=by decide +kernel
def cell5511:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5511:EarlyJoinThreeRule.check cell5511 (2:Fin 18)=true:=by decide +kernel
def cell5512:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5512:EarlyJoinThreeRule.check cell5512 (2:Fin 18)=true:=by decide +kernel
def cell5513:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5513:EarlyJoinThreeRule.check cell5513 (2:Fin 18)=true:=by decide +kernel
def cell5514:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5514:EarlyJoinThreeRule.check cell5514 (2:Fin 18)=true:=by decide +kernel
def cell5515:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5515:EarlyJoinThreeRule.check cell5515 (2:Fin 18)=true:=by decide +kernel
def cell5516:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5516:EarlyJoinThreeRule.check cell5516 (2:Fin 18)=true:=by decide +kernel
def cell5517:EarlyJoinPairCell.Row:=⟨52,52,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5517:EarlyJoinThreeRule.check cell5517 (2:Fin 18)=true:=by decide +kernel
private def rows5518 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨53,53,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid5518 : EarlyJoinStockPairs.checked rows5518 = true := by decide +kernel
theorem route5518 (i : Fin 2) : (rows5518.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5518 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2872

-- Source: Research6969.PairReceipts276
section Z6969Source2873
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5520 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨53,53,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5520 : EarlyJoinStockPairs.checked rows5520 = true := by decide +kernel
theorem route5520 (i : Fin 9) : (rows5520.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5520 i

def cell5529:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩
theorem check5529:EarlyJoinThreeRule.check cell5529 (2:Fin 18)=true:=by decide +kernel
def cell5530:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5530:EarlyJoinThreeRule.check cell5530 (2:Fin 18)=true:=by decide +kernel
def cell5531:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5531:EarlyJoinThreeRule.check cell5531 (2:Fin 18)=true:=by decide +kernel
def cell5532:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5532:EarlyJoinThreeRule.check cell5532 (2:Fin 18)=true:=by decide +kernel
def cell5533:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5533:EarlyJoinThreeRule.check cell5533 (2:Fin 18)=true:=by decide +kernel
def cell5534:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5534:EarlyJoinThreeRule.check cell5534 (2:Fin 18)=true:=by decide +kernel
def cell5535:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5535:EarlyJoinThreeRule.check cell5535 (2:Fin 18)=true:=by decide +kernel
def cell5536:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5536:EarlyJoinThreeRule.check cell5536 (2:Fin 18)=true:=by decide +kernel
def cell5537:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5537:EarlyJoinThreeRule.check cell5537 (2:Fin 18)=true:=by decide +kernel
def cell5538:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5538:EarlyJoinThreeRule.check cell5538 (2:Fin 18)=true:=by decide +kernel
def cell5539:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5539:EarlyJoinThreeRule.check cell5539 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2873

-- Source: Research6969.PairReceipts277
section Z6969Source2874
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5540:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5540:EarlyJoinThreeRule.check cell5540 (2:Fin 18)=true:=by decide +kernel
def cell5541:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5541:EarlyJoinThreeRule.check cell5541 (2:Fin 18)=true:=by decide +kernel
def cell5542:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5542:EarlyJoinThreeRule.check cell5542 (2:Fin 18)=true:=by decide +kernel
def cell5543:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5543:EarlyJoinThreeRule.check cell5543 (2:Fin 18)=true:=by decide +kernel
def cell5544:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5544:EarlyJoinThreeRule.check cell5544 (2:Fin 18)=true:=by decide +kernel
def cell5545:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5545:EarlyJoinThreeRule.check cell5545 (2:Fin 18)=true:=by decide +kernel
def cell5546:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5546:EarlyJoinThreeRule.check cell5546 (2:Fin 18)=true:=by decide +kernel
def cell5547:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5547:EarlyJoinThreeRule.check cell5547 (2:Fin 18)=true:=by decide +kernel
def cell5548:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5548:EarlyJoinThreeRule.check cell5548 (2:Fin 18)=true:=by decide +kernel
def cell5549:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5549:EarlyJoinThreeRule.check cell5549 (2:Fin 18)=true:=by decide +kernel
def cell5550:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5550:EarlyJoinThreeRule.check cell5550 (2:Fin 18)=true:=by decide +kernel
def cell5551:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5551:EarlyJoinThreeRule.check cell5551 (2:Fin 18)=true:=by decide +kernel
def cell5552:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5552:EarlyJoinThreeRule.check cell5552 (2:Fin 18)=true:=by decide +kernel
def cell5553:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5553:EarlyJoinThreeRule.check cell5553 (2:Fin 18)=true:=by decide +kernel
def cell5554:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5554:EarlyJoinThreeRule.check cell5554 (2:Fin 18)=true:=by decide +kernel
def cell5555:EarlyJoinPairCell.Row:=⟨53,53,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5555:EarlyJoinThreeRule.check cell5555 (2:Fin 18)=true:=by decide +kernel
private def rows5556 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨54,54,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid5556 : EarlyJoinStockPairs.checked rows5556 = true := by decide +kernel
theorem route5556 (i : Fin 4) : (rows5556.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5556 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2874

-- Source: Research6969.PairReceipts278
section Z6969Source2875
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5560 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨54,54,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5560 : EarlyJoinStockPairs.checked rows5560 = true := by decide +kernel
theorem route5560 (i : Fin 7) : (rows5560.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5560 i

def cell5567:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩
theorem check5567:EarlyJoinThreeRule.check cell5567 (2:Fin 18)=true:=by decide +kernel
def cell5568:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5568:EarlyJoinThreeRule.check cell5568 (2:Fin 18)=true:=by decide +kernel
def cell5569:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5569:EarlyJoinThreeRule.check cell5569 (2:Fin 18)=true:=by decide +kernel
def cell5570:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5570:EarlyJoinThreeRule.check cell5570 (2:Fin 18)=true:=by decide +kernel
def cell5571:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5571:EarlyJoinThreeRule.check cell5571 (2:Fin 18)=true:=by decide +kernel
def cell5572:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5572:EarlyJoinThreeRule.check cell5572 (2:Fin 18)=true:=by decide +kernel
def cell5573:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5573:EarlyJoinThreeRule.check cell5573 (2:Fin 18)=true:=by decide +kernel
def cell5574:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5574:EarlyJoinThreeRule.check cell5574 (2:Fin 18)=true:=by decide +kernel
def cell5575:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5575:EarlyJoinThreeRule.check cell5575 (2:Fin 18)=true:=by decide +kernel
def cell5576:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5576:EarlyJoinThreeRule.check cell5576 (2:Fin 18)=true:=by decide +kernel
def cell5577:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5577:EarlyJoinThreeRule.check cell5577 (2:Fin 18)=true:=by decide +kernel
def cell5578:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5578:EarlyJoinThreeRule.check cell5578 (2:Fin 18)=true:=by decide +kernel
def cell5579:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5579:EarlyJoinThreeRule.check cell5579 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2875

-- Source: Research6969.PairReceipts279
section Z6969Source2876
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5580:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5580:EarlyJoinThreeRule.check cell5580 (2:Fin 18)=true:=by decide +kernel
def cell5581:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5581:EarlyJoinThreeRule.check cell5581 (2:Fin 18)=true:=by decide +kernel
def cell5582:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5582:EarlyJoinThreeRule.check cell5582 (2:Fin 18)=true:=by decide +kernel
def cell5583:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5583:EarlyJoinThreeRule.check cell5583 (2:Fin 18)=true:=by decide +kernel
def cell5584:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5584:EarlyJoinThreeRule.check cell5584 (2:Fin 18)=true:=by decide +kernel
def cell5585:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5585:EarlyJoinThreeRule.check cell5585 (2:Fin 18)=true:=by decide +kernel
def cell5586:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5586:EarlyJoinThreeRule.check cell5586 (2:Fin 18)=true:=by decide +kernel
def cell5587:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5587:EarlyJoinThreeRule.check cell5587 (2:Fin 18)=true:=by decide +kernel
def cell5588:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5588:EarlyJoinThreeRule.check cell5588 (2:Fin 18)=true:=by decide +kernel
def cell5589:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5589:EarlyJoinThreeRule.check cell5589 (2:Fin 18)=true:=by decide +kernel
def cell5590:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5590:EarlyJoinThreeRule.check cell5590 (2:Fin 18)=true:=by decide +kernel
def cell5591:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5591:EarlyJoinThreeRule.check cell5591 (2:Fin 18)=true:=by decide +kernel
def cell5592:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5592:EarlyJoinThreeRule.check cell5592 (2:Fin 18)=true:=by decide +kernel
def cell5593:EarlyJoinPairCell.Row:=⟨54,54,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5593:EarlyJoinThreeRule.check cell5593 (2:Fin 18)=true:=by decide +kernel
private def rows5594 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨55,55,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid5594 : EarlyJoinStockPairs.checked rows5594 = true := by decide +kernel
theorem route5594 (i : Fin 6) : (rows5594.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5594 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2876
