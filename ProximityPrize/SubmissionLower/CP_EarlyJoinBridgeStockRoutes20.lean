import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes19
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts159
section Z6969Source2865
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3180:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,39,some 39,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check3180:(cell3180.cap (2:Fin 18)).grade<cell3180.lowerGrade-cell3180.off:=by decide +kernel
private def rows3181 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,38,some 38,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid3181 : EarlyJoinBridgeStockPairs.checked rows3181 = true := by decide +kernel
theorem route3181 (i : Fin 19) : (rows3181.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3181 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2865

-- Source: Research6969.PairReceipts160
section Z6969Source2866
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3200 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,38,some 38,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,38,some 38,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩,2,markedAxisIntersection⟩]
private theorem paid3200 : EarlyJoinBridgeStockPairs.checked rows3200 = true := by decide +kernel
theorem route3200 (i : Fin 12) : (rows3200.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3200 i

def cell3212:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check3212:(cell3212.cap (2:Fin 18)).grade<cell3212.lowerGrade-cell3212.off:=by decide +kernel
def cell3213:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check3213:(cell3213.cap (2:Fin 18)).grade<cell3213.lowerGrade-cell3213.off:=by decide +kernel
def cell3214:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check3214:(cell3214.cap (2:Fin 18)).grade<cell3214.lowerGrade-cell3214.off:=by decide +kernel
def cell3215:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check3215:(cell3215.cap (2:Fin 18)).grade<cell3215.lowerGrade-cell3215.off:=by decide +kernel
def cell3216:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check3216:(cell3216.cap (2:Fin 18)).grade<cell3216.lowerGrade-cell3216.off:=by decide +kernel
def cell3217:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check3217:(cell3217.cap (2:Fin 18)).grade<cell3217.lowerGrade-cell3217.off:=by decide +kernel
def cell3218:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check3218:(cell3218.cap (2:Fin 18)).grade<cell3218.lowerGrade-cell3218.off:=by decide +kernel
def cell3219:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,38,some 38,38,some 38,385916,[EarlyJoinBridgeMeasuredChoices.test1092],[EarlyJoinBridgeAxisChoices.test1859]⟩
theorem check3219:(cell3219.cap (2:Fin 18)).grade<cell3219.lowerGrade-cell3219.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2866

-- Source: Research6969.PairReceipts170
section Z6969Source2867
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3400 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,722,12,1,1,some 1,0,none,128638,[],[]⟩,2,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,0,some 0,0,none,128638,[],[]⟩,2,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,2,52,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test69],[]⟩,2,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,722,12,2,51,some 51,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,49,some 50,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,⟨(.node 8039775671593069),.intersection,.impossible,289875⟩⟩,
  ⟨⟨64,722,12,2,49,some 50,0,none,289875,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test118],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,45,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,2,⟨(.node 8042552035299629),.intersection,.impossible,294050⟩⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,294050,[EarlyJoinBridgeMeasuredChoices.test124,EarlyJoinBridgeMeasuredChoices.test140],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,⟨(.node 8052473072710244),.intersection,.impossible,300800⟩⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,300800,[EarlyJoinBridgeMeasuredChoices.test164,EarlyJoinBridgeMeasuredChoices.test165],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 12122407664504094),.intersection,.impossible,304511⟩⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,304511,[EarlyJoinBridgeMeasuredChoices.test216,EarlyJoinBridgeMeasuredChoices.test230],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29,EarlyJoinBridgeMeasuredChoices.test32],[]⟩,2,⟨(.node 8075014212150647),.intersection,.impossible,304116⟩⟩,
  ⟨⟨64,722,12,2,23,some 24,0,none,304116,[EarlyJoinBridgeMeasuredChoices.test215,EarlyJoinBridgeMeasuredChoices.test216],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25,EarlyJoinBridgeMeasuredChoices.test26],[]⟩,2,surfaceWhole⟩,
  ⟨⟨64,722,12,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceWhole⟩]
private theorem paid3400 : EarlyJoinBridgeStockPairs.checked rows3400 = true := by decide +kernel
theorem route3400 (i : Fin 19) : (rows3400.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3400 i

def cell3403:EarlyJoinBridgePairCell.Row:=⟨64,722,12,2,52,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test116,EarlyJoinBridgeMeasuredChoices.test117],[]⟩
theorem check3403:(cell3403.cap (2:Fin 18)).grade<cell3403.lowerGrade-cell3403.off:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2867

-- Source: Research6969.PairReceipts271
section Z6969Source2868
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5420:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5420:EarlyJoinBridgeThreeRule.check cell5420 (2:Fin 18)=true:=by decide +kernel
def cell5421:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5421:EarlyJoinBridgeThreeRule.check cell5421 (2:Fin 18)=true:=by decide +kernel
def cell5422:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5422:EarlyJoinBridgeThreeRule.check cell5422 (2:Fin 18)=true:=by decide +kernel
def cell5423:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5423:EarlyJoinBridgeThreeRule.check cell5423 (2:Fin 18)=true:=by decide +kernel
def cell5424:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5424:EarlyJoinBridgeThreeRule.check cell5424 (2:Fin 18)=true:=by decide +kernel
def cell5425:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5425:EarlyJoinBridgeThreeRule.check cell5425 (2:Fin 18)=true:=by decide +kernel
def cell5426:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5426:EarlyJoinBridgeThreeRule.check cell5426 (2:Fin 18)=true:=by decide +kernel
def cell5427:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5427:EarlyJoinBridgeThreeRule.check cell5427 (2:Fin 18)=true:=by decide +kernel
def cell5428:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5428:EarlyJoinBridgeThreeRule.check cell5428 (2:Fin 18)=true:=by decide +kernel
def cell5429:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5429:EarlyJoinBridgeThreeRule.check cell5429 (2:Fin 18)=true:=by decide +kernel
def cell5430:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5430:EarlyJoinBridgeThreeRule.check cell5430 (2:Fin 18)=true:=by decide +kernel
def cell5431:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5431:EarlyJoinBridgeThreeRule.check cell5431 (2:Fin 18)=true:=by decide +kernel
def cell5432:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5432:EarlyJoinBridgeThreeRule.check cell5432 (2:Fin 18)=true:=by decide +kernel
def cell5433:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5433:EarlyJoinBridgeThreeRule.check cell5433 (2:Fin 18)=true:=by decide +kernel
def cell5434:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5434:EarlyJoinBridgeThreeRule.check cell5434 (2:Fin 18)=true:=by decide +kernel
def cell5435:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5435:EarlyJoinBridgeThreeRule.check cell5435 (2:Fin 18)=true:=by decide +kernel
def cell5436:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5436:EarlyJoinBridgeThreeRule.check cell5436 (2:Fin 18)=true:=by decide +kernel
def cell5437:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5437:EarlyJoinBridgeThreeRule.check cell5437 (2:Fin 18)=true:=by decide +kernel
def cell5438:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5438:EarlyJoinBridgeThreeRule.check cell5438 (2:Fin 18)=true:=by decide +kernel
def cell5439:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5439:EarlyJoinBridgeThreeRule.check cell5439 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2868

-- Source: Research6969.PairReceipts272
section Z6969Source2869
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5440:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5440:EarlyJoinBridgeThreeRule.check cell5440 (2:Fin 18)=true:=by decide +kernel
def cell5441:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5441:EarlyJoinBridgeThreeRule.check cell5441 (2:Fin 18)=true:=by decide +kernel
private def rows5442 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨51,51,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨51,51,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5442 : EarlyJoinBridgeStockPairs.checked rows5442 = true := by decide +kernel
theorem route5442 (i : Fin 11) : (rows5442.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5442 i

def cell5453:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5453:EarlyJoinBridgeThreeRule.check cell5453 (2:Fin 18)=true:=by decide +kernel
def cell5454:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5454:EarlyJoinBridgeThreeRule.check cell5454 (2:Fin 18)=true:=by decide +kernel
def cell5455:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5455:EarlyJoinBridgeThreeRule.check cell5455 (2:Fin 18)=true:=by decide +kernel
def cell5456:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5456:EarlyJoinBridgeThreeRule.check cell5456 (2:Fin 18)=true:=by decide +kernel
def cell5457:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5457:EarlyJoinBridgeThreeRule.check cell5457 (2:Fin 18)=true:=by decide +kernel
def cell5458:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5458:EarlyJoinBridgeThreeRule.check cell5458 (2:Fin 18)=true:=by decide +kernel
def cell5459:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5459:EarlyJoinBridgeThreeRule.check cell5459 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2869

-- Source: Research6969.PairReceipts273
section Z6969Source2870
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5460:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5460:EarlyJoinBridgeThreeRule.check cell5460 (2:Fin 18)=true:=by decide +kernel
def cell5461:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5461:EarlyJoinBridgeThreeRule.check cell5461 (2:Fin 18)=true:=by decide +kernel
def cell5462:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5462:EarlyJoinBridgeThreeRule.check cell5462 (2:Fin 18)=true:=by decide +kernel
def cell5463:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5463:EarlyJoinBridgeThreeRule.check cell5463 (2:Fin 18)=true:=by decide +kernel
def cell5464:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5464:EarlyJoinBridgeThreeRule.check cell5464 (2:Fin 18)=true:=by decide +kernel
def cell5465:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5465:EarlyJoinBridgeThreeRule.check cell5465 (2:Fin 18)=true:=by decide +kernel
def cell5466:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5466:EarlyJoinBridgeThreeRule.check cell5466 (2:Fin 18)=true:=by decide +kernel
def cell5467:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5467:EarlyJoinBridgeThreeRule.check cell5467 (2:Fin 18)=true:=by decide +kernel
def cell5468:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5468:EarlyJoinBridgeThreeRule.check cell5468 (2:Fin 18)=true:=by decide +kernel
def cell5469:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5469:EarlyJoinBridgeThreeRule.check cell5469 (2:Fin 18)=true:=by decide +kernel
def cell5470:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5470:EarlyJoinBridgeThreeRule.check cell5470 (2:Fin 18)=true:=by decide +kernel
def cell5471:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5471:EarlyJoinBridgeThreeRule.check cell5471 (2:Fin 18)=true:=by decide +kernel
def cell5472:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5472:EarlyJoinBridgeThreeRule.check cell5472 (2:Fin 18)=true:=by decide +kernel
def cell5473:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5473:EarlyJoinBridgeThreeRule.check cell5473 (2:Fin 18)=true:=by decide +kernel
def cell5474:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5474:EarlyJoinBridgeThreeRule.check cell5474 (2:Fin 18)=true:=by decide +kernel
def cell5475:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5475:EarlyJoinBridgeThreeRule.check cell5475 (2:Fin 18)=true:=by decide +kernel
def cell5476:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5476:EarlyJoinBridgeThreeRule.check cell5476 (2:Fin 18)=true:=by decide +kernel
def cell5477:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5477:EarlyJoinBridgeThreeRule.check cell5477 (2:Fin 18)=true:=by decide +kernel
def cell5478:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5478:EarlyJoinBridgeThreeRule.check cell5478 (2:Fin 18)=true:=by decide +kernel
def cell5479:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5479:EarlyJoinBridgeThreeRule.check cell5479 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2870

-- Source: Research6969.PairReceipts274
section Z6969Source2871
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5480 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨52,52,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨52,52,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5480 : EarlyJoinBridgeStockPairs.checked rows5480 = true := by decide +kernel
theorem route5480 (i : Fin 11) : (rows5480.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5480 i

def cell5491:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5491:EarlyJoinBridgeThreeRule.check cell5491 (2:Fin 18)=true:=by decide +kernel
def cell5492:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5492:EarlyJoinBridgeThreeRule.check cell5492 (2:Fin 18)=true:=by decide +kernel
def cell5493:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5493:EarlyJoinBridgeThreeRule.check cell5493 (2:Fin 18)=true:=by decide +kernel
def cell5494:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5494:EarlyJoinBridgeThreeRule.check cell5494 (2:Fin 18)=true:=by decide +kernel
def cell5495:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5495:EarlyJoinBridgeThreeRule.check cell5495 (2:Fin 18)=true:=by decide +kernel
def cell5496:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5496:EarlyJoinBridgeThreeRule.check cell5496 (2:Fin 18)=true:=by decide +kernel
def cell5497:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5497:EarlyJoinBridgeThreeRule.check cell5497 (2:Fin 18)=true:=by decide +kernel
def cell5498:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5498:EarlyJoinBridgeThreeRule.check cell5498 (2:Fin 18)=true:=by decide +kernel
def cell5499:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5499:EarlyJoinBridgeThreeRule.check cell5499 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2871

-- Source: Research6969.PairReceipts275
section Z6969Source2872
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5500:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5500:EarlyJoinBridgeThreeRule.check cell5500 (2:Fin 18)=true:=by decide +kernel
def cell5501:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5501:EarlyJoinBridgeThreeRule.check cell5501 (2:Fin 18)=true:=by decide +kernel
def cell5502:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5502:EarlyJoinBridgeThreeRule.check cell5502 (2:Fin 18)=true:=by decide +kernel
def cell5503:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5503:EarlyJoinBridgeThreeRule.check cell5503 (2:Fin 18)=true:=by decide +kernel
def cell5504:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5504:EarlyJoinBridgeThreeRule.check cell5504 (2:Fin 18)=true:=by decide +kernel
def cell5505:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5505:EarlyJoinBridgeThreeRule.check cell5505 (2:Fin 18)=true:=by decide +kernel
def cell5506:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5506:EarlyJoinBridgeThreeRule.check cell5506 (2:Fin 18)=true:=by decide +kernel
def cell5507:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5507:EarlyJoinBridgeThreeRule.check cell5507 (2:Fin 18)=true:=by decide +kernel
def cell5508:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5508:EarlyJoinBridgeThreeRule.check cell5508 (2:Fin 18)=true:=by decide +kernel
def cell5509:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5509:EarlyJoinBridgeThreeRule.check cell5509 (2:Fin 18)=true:=by decide +kernel
def cell5510:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5510:EarlyJoinBridgeThreeRule.check cell5510 (2:Fin 18)=true:=by decide +kernel
def cell5511:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5511:EarlyJoinBridgeThreeRule.check cell5511 (2:Fin 18)=true:=by decide +kernel
def cell5512:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5512:EarlyJoinBridgeThreeRule.check cell5512 (2:Fin 18)=true:=by decide +kernel
def cell5513:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5513:EarlyJoinBridgeThreeRule.check cell5513 (2:Fin 18)=true:=by decide +kernel
def cell5514:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5514:EarlyJoinBridgeThreeRule.check cell5514 (2:Fin 18)=true:=by decide +kernel
def cell5515:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5515:EarlyJoinBridgeThreeRule.check cell5515 (2:Fin 18)=true:=by decide +kernel
def cell5516:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5516:EarlyJoinBridgeThreeRule.check cell5516 (2:Fin 18)=true:=by decide +kernel
def cell5517:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5517:EarlyJoinBridgeThreeRule.check cell5517 (2:Fin 18)=true:=by decide +kernel
private def rows5518 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨53,53,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid5518 : EarlyJoinBridgeStockPairs.checked rows5518 = true := by decide +kernel
theorem route5518 (i : Fin 2) : (rows5518.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5518 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2872

-- Source: Research6969.PairReceipts276
section Z6969Source2873
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5520 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨53,53,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨53,53,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5520 : EarlyJoinBridgeStockPairs.checked rows5520 = true := by decide +kernel
theorem route5520 (i : Fin 9) : (rows5520.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5520 i

def cell5529:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5529:EarlyJoinBridgeThreeRule.check cell5529 (2:Fin 18)=true:=by decide +kernel
def cell5530:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5530:EarlyJoinBridgeThreeRule.check cell5530 (2:Fin 18)=true:=by decide +kernel
def cell5531:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5531:EarlyJoinBridgeThreeRule.check cell5531 (2:Fin 18)=true:=by decide +kernel
def cell5532:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5532:EarlyJoinBridgeThreeRule.check cell5532 (2:Fin 18)=true:=by decide +kernel
def cell5533:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5533:EarlyJoinBridgeThreeRule.check cell5533 (2:Fin 18)=true:=by decide +kernel
def cell5534:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5534:EarlyJoinBridgeThreeRule.check cell5534 (2:Fin 18)=true:=by decide +kernel
def cell5535:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5535:EarlyJoinBridgeThreeRule.check cell5535 (2:Fin 18)=true:=by decide +kernel
def cell5536:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5536:EarlyJoinBridgeThreeRule.check cell5536 (2:Fin 18)=true:=by decide +kernel
def cell5537:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5537:EarlyJoinBridgeThreeRule.check cell5537 (2:Fin 18)=true:=by decide +kernel
def cell5538:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5538:EarlyJoinBridgeThreeRule.check cell5538 (2:Fin 18)=true:=by decide +kernel
def cell5539:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5539:EarlyJoinBridgeThreeRule.check cell5539 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2873

-- Source: Research6969.PairReceipts277
section Z6969Source2874
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5540:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5540:EarlyJoinBridgeThreeRule.check cell5540 (2:Fin 18)=true:=by decide +kernel
def cell5541:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5541:EarlyJoinBridgeThreeRule.check cell5541 (2:Fin 18)=true:=by decide +kernel
def cell5542:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5542:EarlyJoinBridgeThreeRule.check cell5542 (2:Fin 18)=true:=by decide +kernel
def cell5543:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5543:EarlyJoinBridgeThreeRule.check cell5543 (2:Fin 18)=true:=by decide +kernel
def cell5544:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5544:EarlyJoinBridgeThreeRule.check cell5544 (2:Fin 18)=true:=by decide +kernel
def cell5545:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5545:EarlyJoinBridgeThreeRule.check cell5545 (2:Fin 18)=true:=by decide +kernel
def cell5546:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5546:EarlyJoinBridgeThreeRule.check cell5546 (2:Fin 18)=true:=by decide +kernel
def cell5547:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5547:EarlyJoinBridgeThreeRule.check cell5547 (2:Fin 18)=true:=by decide +kernel
def cell5548:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5548:EarlyJoinBridgeThreeRule.check cell5548 (2:Fin 18)=true:=by decide +kernel
def cell5549:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5549:EarlyJoinBridgeThreeRule.check cell5549 (2:Fin 18)=true:=by decide +kernel
def cell5550:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5550:EarlyJoinBridgeThreeRule.check cell5550 (2:Fin 18)=true:=by decide +kernel
def cell5551:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5551:EarlyJoinBridgeThreeRule.check cell5551 (2:Fin 18)=true:=by decide +kernel
def cell5552:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5552:EarlyJoinBridgeThreeRule.check cell5552 (2:Fin 18)=true:=by decide +kernel
def cell5553:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5553:EarlyJoinBridgeThreeRule.check cell5553 (2:Fin 18)=true:=by decide +kernel
def cell5554:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5554:EarlyJoinBridgeThreeRule.check cell5554 (2:Fin 18)=true:=by decide +kernel
def cell5555:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5555:EarlyJoinBridgeThreeRule.check cell5555 (2:Fin 18)=true:=by decide +kernel
private def rows5556 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨54,54,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid5556 : EarlyJoinBridgeStockPairs.checked rows5556 = true := by decide +kernel
theorem route5556 (i : Fin 4) : (rows5556.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5556 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2874

-- Source: Research6969.PairReceipts278
section Z6969Source2875
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5560 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨54,54,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨54,54,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5560 : EarlyJoinBridgeStockPairs.checked rows5560 = true := by decide +kernel
theorem route5560 (i : Fin 7) : (rows5560.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5560 i

def cell5567:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5567:EarlyJoinBridgeThreeRule.check cell5567 (2:Fin 18)=true:=by decide +kernel
def cell5568:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5568:EarlyJoinBridgeThreeRule.check cell5568 (2:Fin 18)=true:=by decide +kernel
def cell5569:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5569:EarlyJoinBridgeThreeRule.check cell5569 (2:Fin 18)=true:=by decide +kernel
def cell5570:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5570:EarlyJoinBridgeThreeRule.check cell5570 (2:Fin 18)=true:=by decide +kernel
def cell5571:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5571:EarlyJoinBridgeThreeRule.check cell5571 (2:Fin 18)=true:=by decide +kernel
def cell5572:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5572:EarlyJoinBridgeThreeRule.check cell5572 (2:Fin 18)=true:=by decide +kernel
def cell5573:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5573:EarlyJoinBridgeThreeRule.check cell5573 (2:Fin 18)=true:=by decide +kernel
def cell5574:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5574:EarlyJoinBridgeThreeRule.check cell5574 (2:Fin 18)=true:=by decide +kernel
def cell5575:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5575:EarlyJoinBridgeThreeRule.check cell5575 (2:Fin 18)=true:=by decide +kernel
def cell5576:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5576:EarlyJoinBridgeThreeRule.check cell5576 (2:Fin 18)=true:=by decide +kernel
def cell5577:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5577:EarlyJoinBridgeThreeRule.check cell5577 (2:Fin 18)=true:=by decide +kernel
def cell5578:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5578:EarlyJoinBridgeThreeRule.check cell5578 (2:Fin 18)=true:=by decide +kernel
def cell5579:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5579:EarlyJoinBridgeThreeRule.check cell5579 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2875

-- Source: Research6969.PairReceipts279
section Z6969Source2876
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5580:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5580:EarlyJoinBridgeThreeRule.check cell5580 (2:Fin 18)=true:=by decide +kernel
def cell5581:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5581:EarlyJoinBridgeThreeRule.check cell5581 (2:Fin 18)=true:=by decide +kernel
def cell5582:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5582:EarlyJoinBridgeThreeRule.check cell5582 (2:Fin 18)=true:=by decide +kernel
def cell5583:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5583:EarlyJoinBridgeThreeRule.check cell5583 (2:Fin 18)=true:=by decide +kernel
def cell5584:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5584:EarlyJoinBridgeThreeRule.check cell5584 (2:Fin 18)=true:=by decide +kernel
def cell5585:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5585:EarlyJoinBridgeThreeRule.check cell5585 (2:Fin 18)=true:=by decide +kernel
def cell5586:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5586:EarlyJoinBridgeThreeRule.check cell5586 (2:Fin 18)=true:=by decide +kernel
def cell5587:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5587:EarlyJoinBridgeThreeRule.check cell5587 (2:Fin 18)=true:=by decide +kernel
def cell5588:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5588:EarlyJoinBridgeThreeRule.check cell5588 (2:Fin 18)=true:=by decide +kernel
def cell5589:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5589:EarlyJoinBridgeThreeRule.check cell5589 (2:Fin 18)=true:=by decide +kernel
def cell5590:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5590:EarlyJoinBridgeThreeRule.check cell5590 (2:Fin 18)=true:=by decide +kernel
def cell5591:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5591:EarlyJoinBridgeThreeRule.check cell5591 (2:Fin 18)=true:=by decide +kernel
def cell5592:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5592:EarlyJoinBridgeThreeRule.check cell5592 (2:Fin 18)=true:=by decide +kernel
def cell5593:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5593:EarlyJoinBridgeThreeRule.check cell5593 (2:Fin 18)=true:=by decide +kernel
private def rows5594 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨55,55,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid5594 : EarlyJoinBridgeStockPairs.checked rows5594 = true := by decide +kernel
theorem route5594 (i : Fin 6) : (rows5594.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5594 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2876

-- Source: Research6969.PairReceipts280
section Z6969Source2877
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5600 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨55,55,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5600 : EarlyJoinBridgeStockPairs.checked rows5600 = true := by decide +kernel
theorem route5600 (i : Fin 5) : (rows5600.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5600 i

def cell5605:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5605:EarlyJoinBridgeThreeRule.check cell5605 (2:Fin 18)=true:=by decide +kernel
def cell5606:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5606:EarlyJoinBridgeThreeRule.check cell5606 (2:Fin 18)=true:=by decide +kernel
def cell5607:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5607:EarlyJoinBridgeThreeRule.check cell5607 (2:Fin 18)=true:=by decide +kernel
def cell5608:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5608:EarlyJoinBridgeThreeRule.check cell5608 (2:Fin 18)=true:=by decide +kernel
def cell5609:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5609:EarlyJoinBridgeThreeRule.check cell5609 (2:Fin 18)=true:=by decide +kernel
def cell5610:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5610:EarlyJoinBridgeThreeRule.check cell5610 (2:Fin 18)=true:=by decide +kernel
def cell5611:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5611:EarlyJoinBridgeThreeRule.check cell5611 (2:Fin 18)=true:=by decide +kernel
def cell5612:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5612:EarlyJoinBridgeThreeRule.check cell5612 (2:Fin 18)=true:=by decide +kernel
def cell5613:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5613:EarlyJoinBridgeThreeRule.check cell5613 (2:Fin 18)=true:=by decide +kernel
def cell5614:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5614:EarlyJoinBridgeThreeRule.check cell5614 (2:Fin 18)=true:=by decide +kernel
def cell5615:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5615:EarlyJoinBridgeThreeRule.check cell5615 (2:Fin 18)=true:=by decide +kernel
def cell5616:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5616:EarlyJoinBridgeThreeRule.check cell5616 (2:Fin 18)=true:=by decide +kernel
def cell5617:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5617:EarlyJoinBridgeThreeRule.check cell5617 (2:Fin 18)=true:=by decide +kernel
def cell5618:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5618:EarlyJoinBridgeThreeRule.check cell5618 (2:Fin 18)=true:=by decide +kernel
def cell5619:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5619:EarlyJoinBridgeThreeRule.check cell5619 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2877

-- Source: Research6969.PairReceipts281
section Z6969Source2878
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5620:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5620:EarlyJoinBridgeThreeRule.check cell5620 (2:Fin 18)=true:=by decide +kernel
def cell5621:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5621:EarlyJoinBridgeThreeRule.check cell5621 (2:Fin 18)=true:=by decide +kernel
def cell5622:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5622:EarlyJoinBridgeThreeRule.check cell5622 (2:Fin 18)=true:=by decide +kernel
def cell5623:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5623:EarlyJoinBridgeThreeRule.check cell5623 (2:Fin 18)=true:=by decide +kernel
def cell5624:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5624:EarlyJoinBridgeThreeRule.check cell5624 (2:Fin 18)=true:=by decide +kernel
def cell5625:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5625:EarlyJoinBridgeThreeRule.check cell5625 (2:Fin 18)=true:=by decide +kernel
def cell5626:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5626:EarlyJoinBridgeThreeRule.check cell5626 (2:Fin 18)=true:=by decide +kernel
def cell5627:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5627:EarlyJoinBridgeThreeRule.check cell5627 (2:Fin 18)=true:=by decide +kernel
def cell5628:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5628:EarlyJoinBridgeThreeRule.check cell5628 (2:Fin 18)=true:=by decide +kernel
def cell5629:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5629:EarlyJoinBridgeThreeRule.check cell5629 (2:Fin 18)=true:=by decide +kernel
def cell5630:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5630:EarlyJoinBridgeThreeRule.check cell5630 (2:Fin 18)=true:=by decide +kernel
def cell5631:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5631:EarlyJoinBridgeThreeRule.check cell5631 (2:Fin 18)=true:=by decide +kernel
private def rows5632 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨56,56,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid5632 : EarlyJoinBridgeStockPairs.checked rows5632 = true := by decide +kernel
theorem route5632 (i : Fin 8) : (rows5632.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5632 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2878

-- Source: Research6969.PairReceipts282
section Z6969Source2879
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5640 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨56,56,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5640 : EarlyJoinBridgeStockPairs.checked rows5640 = true := by decide +kernel
theorem route5640 (i : Fin 4) : (rows5640.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5640 i

def cell5644:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5644:EarlyJoinBridgeThreeRule.check cell5644 (2:Fin 18)=true:=by decide +kernel
def cell5645:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5645:EarlyJoinBridgeThreeRule.check cell5645 (2:Fin 18)=true:=by decide +kernel
def cell5646:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5646:EarlyJoinBridgeThreeRule.check cell5646 (2:Fin 18)=true:=by decide +kernel
def cell5647:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5647:EarlyJoinBridgeThreeRule.check cell5647 (2:Fin 18)=true:=by decide +kernel
def cell5648:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5648:EarlyJoinBridgeThreeRule.check cell5648 (2:Fin 18)=true:=by decide +kernel
def cell5649:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5649:EarlyJoinBridgeThreeRule.check cell5649 (2:Fin 18)=true:=by decide +kernel
def cell5650:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5650:EarlyJoinBridgeThreeRule.check cell5650 (2:Fin 18)=true:=by decide +kernel
def cell5651:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5651:EarlyJoinBridgeThreeRule.check cell5651 (2:Fin 18)=true:=by decide +kernel
def cell5652:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5652:EarlyJoinBridgeThreeRule.check cell5652 (2:Fin 18)=true:=by decide +kernel
def cell5653:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5653:EarlyJoinBridgeThreeRule.check cell5653 (2:Fin 18)=true:=by decide +kernel
def cell5654:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5654:EarlyJoinBridgeThreeRule.check cell5654 (2:Fin 18)=true:=by decide +kernel
def cell5655:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5655:EarlyJoinBridgeThreeRule.check cell5655 (2:Fin 18)=true:=by decide +kernel
def cell5656:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5656:EarlyJoinBridgeThreeRule.check cell5656 (2:Fin 18)=true:=by decide +kernel
def cell5657:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5657:EarlyJoinBridgeThreeRule.check cell5657 (2:Fin 18)=true:=by decide +kernel
def cell5658:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5658:EarlyJoinBridgeThreeRule.check cell5658 (2:Fin 18)=true:=by decide +kernel
def cell5659:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5659:EarlyJoinBridgeThreeRule.check cell5659 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2879

-- Source: Research6969.PairReceipts283
section Z6969Source2880
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5660:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5660:EarlyJoinBridgeThreeRule.check cell5660 (2:Fin 18)=true:=by decide +kernel
def cell5661:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5661:EarlyJoinBridgeThreeRule.check cell5661 (2:Fin 18)=true:=by decide +kernel
def cell5662:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5662:EarlyJoinBridgeThreeRule.check cell5662 (2:Fin 18)=true:=by decide +kernel
def cell5663:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5663:EarlyJoinBridgeThreeRule.check cell5663 (2:Fin 18)=true:=by decide +kernel
def cell5664:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5664:EarlyJoinBridgeThreeRule.check cell5664 (2:Fin 18)=true:=by decide +kernel
def cell5665:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5665:EarlyJoinBridgeThreeRule.check cell5665 (2:Fin 18)=true:=by decide +kernel
def cell5666:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5666:EarlyJoinBridgeThreeRule.check cell5666 (2:Fin 18)=true:=by decide +kernel
def cell5667:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5667:EarlyJoinBridgeThreeRule.check cell5667 (2:Fin 18)=true:=by decide +kernel
def cell5668:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5668:EarlyJoinBridgeThreeRule.check cell5668 (2:Fin 18)=true:=by decide +kernel
def cell5669:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5669:EarlyJoinBridgeThreeRule.check cell5669 (2:Fin 18)=true:=by decide +kernel
private def rows5670 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨57,57,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩]
private theorem paid5670 : EarlyJoinBridgeStockPairs.checked rows5670 = true := by decide +kernel
theorem route5670 (i : Fin 10) : (rows5670.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5670 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2880

-- Source: Research6969.PairReceipts284
section Z6969Source2881
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5680 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨57,57,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5680 : EarlyJoinBridgeStockPairs.checked rows5680 = true := by decide +kernel
theorem route5680 (i : Fin 2) : (rows5680.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5680 i

def cell5682:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5682:EarlyJoinBridgeThreeRule.check cell5682 (2:Fin 18)=true:=by decide +kernel
def cell5683:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5683:EarlyJoinBridgeThreeRule.check cell5683 (2:Fin 18)=true:=by decide +kernel
def cell5684:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5684:EarlyJoinBridgeThreeRule.check cell5684 (2:Fin 18)=true:=by decide +kernel
def cell5685:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5685:EarlyJoinBridgeThreeRule.check cell5685 (2:Fin 18)=true:=by decide +kernel
def cell5686:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5686:EarlyJoinBridgeThreeRule.check cell5686 (2:Fin 18)=true:=by decide +kernel
def cell5687:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5687:EarlyJoinBridgeThreeRule.check cell5687 (2:Fin 18)=true:=by decide +kernel
def cell5688:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5688:EarlyJoinBridgeThreeRule.check cell5688 (2:Fin 18)=true:=by decide +kernel
def cell5689:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5689:EarlyJoinBridgeThreeRule.check cell5689 (2:Fin 18)=true:=by decide +kernel
def cell5690:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5690:EarlyJoinBridgeThreeRule.check cell5690 (2:Fin 18)=true:=by decide +kernel
def cell5691:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5691:EarlyJoinBridgeThreeRule.check cell5691 (2:Fin 18)=true:=by decide +kernel
def cell5692:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5692:EarlyJoinBridgeThreeRule.check cell5692 (2:Fin 18)=true:=by decide +kernel
def cell5693:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5693:EarlyJoinBridgeThreeRule.check cell5693 (2:Fin 18)=true:=by decide +kernel
def cell5694:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5694:EarlyJoinBridgeThreeRule.check cell5694 (2:Fin 18)=true:=by decide +kernel
def cell5695:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5695:EarlyJoinBridgeThreeRule.check cell5695 (2:Fin 18)=true:=by decide +kernel
def cell5696:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5696:EarlyJoinBridgeThreeRule.check cell5696 (2:Fin 18)=true:=by decide +kernel
def cell5697:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5697:EarlyJoinBridgeThreeRule.check cell5697 (2:Fin 18)=true:=by decide +kernel
def cell5698:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5698:EarlyJoinBridgeThreeRule.check cell5698 (2:Fin 18)=true:=by decide +kernel
def cell5699:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5699:EarlyJoinBridgeThreeRule.check cell5699 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2881

-- Source: Research6969.PairReceipts285
section Z6969Source2882
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5700:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5700:EarlyJoinBridgeThreeRule.check cell5700 (2:Fin 18)=true:=by decide +kernel
def cell5701:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5701:EarlyJoinBridgeThreeRule.check cell5701 (2:Fin 18)=true:=by decide +kernel
def cell5702:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5702:EarlyJoinBridgeThreeRule.check cell5702 (2:Fin 18)=true:=by decide +kernel
def cell5703:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5703:EarlyJoinBridgeThreeRule.check cell5703 (2:Fin 18)=true:=by decide +kernel
def cell5704:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5704:EarlyJoinBridgeThreeRule.check cell5704 (2:Fin 18)=true:=by decide +kernel
def cell5705:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5705:EarlyJoinBridgeThreeRule.check cell5705 (2:Fin 18)=true:=by decide +kernel
def cell5706:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5706:EarlyJoinBridgeThreeRule.check cell5706 (2:Fin 18)=true:=by decide +kernel
def cell5707:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5707:EarlyJoinBridgeThreeRule.check cell5707 (2:Fin 18)=true:=by decide +kernel
private def rows5708 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨58,58,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5708 : EarlyJoinBridgeStockPairs.checked rows5708 = true := by decide +kernel
theorem route5708 (i : Fin 12) : (rows5708.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5708 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2882

-- Source: Research6969.PairReceipts286
section Z6969Source2883
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5720:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5720:EarlyJoinBridgeThreeRule.check cell5720 (2:Fin 18)=true:=by decide +kernel
def cell5721:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5721:EarlyJoinBridgeThreeRule.check cell5721 (2:Fin 18)=true:=by decide +kernel
def cell5722:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5722:EarlyJoinBridgeThreeRule.check cell5722 (2:Fin 18)=true:=by decide +kernel
def cell5723:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5723:EarlyJoinBridgeThreeRule.check cell5723 (2:Fin 18)=true:=by decide +kernel
def cell5724:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5724:EarlyJoinBridgeThreeRule.check cell5724 (2:Fin 18)=true:=by decide +kernel
def cell5725:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5725:EarlyJoinBridgeThreeRule.check cell5725 (2:Fin 18)=true:=by decide +kernel
def cell5726:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5726:EarlyJoinBridgeThreeRule.check cell5726 (2:Fin 18)=true:=by decide +kernel
def cell5727:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5727:EarlyJoinBridgeThreeRule.check cell5727 (2:Fin 18)=true:=by decide +kernel
def cell5728:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5728:EarlyJoinBridgeThreeRule.check cell5728 (2:Fin 18)=true:=by decide +kernel
def cell5729:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5729:EarlyJoinBridgeThreeRule.check cell5729 (2:Fin 18)=true:=by decide +kernel
def cell5730:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5730:EarlyJoinBridgeThreeRule.check cell5730 (2:Fin 18)=true:=by decide +kernel
def cell5731:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5731:EarlyJoinBridgeThreeRule.check cell5731 (2:Fin 18)=true:=by decide +kernel
def cell5732:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5732:EarlyJoinBridgeThreeRule.check cell5732 (2:Fin 18)=true:=by decide +kernel
def cell5733:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5733:EarlyJoinBridgeThreeRule.check cell5733 (2:Fin 18)=true:=by decide +kernel
def cell5734:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5734:EarlyJoinBridgeThreeRule.check cell5734 (2:Fin 18)=true:=by decide +kernel
def cell5735:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5735:EarlyJoinBridgeThreeRule.check cell5735 (2:Fin 18)=true:=by decide +kernel
def cell5736:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5736:EarlyJoinBridgeThreeRule.check cell5736 (2:Fin 18)=true:=by decide +kernel
def cell5737:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5737:EarlyJoinBridgeThreeRule.check cell5737 (2:Fin 18)=true:=by decide +kernel
def cell5738:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5738:EarlyJoinBridgeThreeRule.check cell5738 (2:Fin 18)=true:=by decide +kernel
def cell5739:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5739:EarlyJoinBridgeThreeRule.check cell5739 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2883

-- Source: Research6969.PairReceipts287
section Z6969Source2884
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5740:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5740:EarlyJoinBridgeThreeRule.check cell5740 (2:Fin 18)=true:=by decide +kernel
def cell5741:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5741:EarlyJoinBridgeThreeRule.check cell5741 (2:Fin 18)=true:=by decide +kernel
def cell5742:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5742:EarlyJoinBridgeThreeRule.check cell5742 (2:Fin 18)=true:=by decide +kernel
def cell5743:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5743:EarlyJoinBridgeThreeRule.check cell5743 (2:Fin 18)=true:=by decide +kernel
def cell5744:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5744:EarlyJoinBridgeThreeRule.check cell5744 (2:Fin 18)=true:=by decide +kernel
def cell5745:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5745:EarlyJoinBridgeThreeRule.check cell5745 (2:Fin 18)=true:=by decide +kernel
private def rows5746 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨59,59,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5746 : EarlyJoinBridgeStockPairs.checked rows5746 = true := by decide +kernel
theorem route5746 (i : Fin 12) : (rows5746.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5746 i

def cell5758:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5758:EarlyJoinBridgeThreeRule.check cell5758 (2:Fin 18)=true:=by decide +kernel
def cell5759:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5759:EarlyJoinBridgeThreeRule.check cell5759 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2884

-- Source: Research6969.PairReceipts288
section Z6969Source2885
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5760:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5760:EarlyJoinBridgeThreeRule.check cell5760 (2:Fin 18)=true:=by decide +kernel
def cell5761:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5761:EarlyJoinBridgeThreeRule.check cell5761 (2:Fin 18)=true:=by decide +kernel
def cell5762:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5762:EarlyJoinBridgeThreeRule.check cell5762 (2:Fin 18)=true:=by decide +kernel
def cell5763:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5763:EarlyJoinBridgeThreeRule.check cell5763 (2:Fin 18)=true:=by decide +kernel
def cell5764:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5764:EarlyJoinBridgeThreeRule.check cell5764 (2:Fin 18)=true:=by decide +kernel
def cell5765:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5765:EarlyJoinBridgeThreeRule.check cell5765 (2:Fin 18)=true:=by decide +kernel
def cell5766:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5766:EarlyJoinBridgeThreeRule.check cell5766 (2:Fin 18)=true:=by decide +kernel
def cell5767:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5767:EarlyJoinBridgeThreeRule.check cell5767 (2:Fin 18)=true:=by decide +kernel
def cell5768:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5768:EarlyJoinBridgeThreeRule.check cell5768 (2:Fin 18)=true:=by decide +kernel
def cell5769:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5769:EarlyJoinBridgeThreeRule.check cell5769 (2:Fin 18)=true:=by decide +kernel
def cell5770:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5770:EarlyJoinBridgeThreeRule.check cell5770 (2:Fin 18)=true:=by decide +kernel
def cell5771:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5771:EarlyJoinBridgeThreeRule.check cell5771 (2:Fin 18)=true:=by decide +kernel
def cell5772:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5772:EarlyJoinBridgeThreeRule.check cell5772 (2:Fin 18)=true:=by decide +kernel
def cell5773:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5773:EarlyJoinBridgeThreeRule.check cell5773 (2:Fin 18)=true:=by decide +kernel
def cell5774:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5774:EarlyJoinBridgeThreeRule.check cell5774 (2:Fin 18)=true:=by decide +kernel
def cell5775:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5775:EarlyJoinBridgeThreeRule.check cell5775 (2:Fin 18)=true:=by decide +kernel
def cell5776:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5776:EarlyJoinBridgeThreeRule.check cell5776 (2:Fin 18)=true:=by decide +kernel
def cell5777:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5777:EarlyJoinBridgeThreeRule.check cell5777 (2:Fin 18)=true:=by decide +kernel
def cell5778:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5778:EarlyJoinBridgeThreeRule.check cell5778 (2:Fin 18)=true:=by decide +kernel
def cell5779:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5779:EarlyJoinBridgeThreeRule.check cell5779 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2885

-- Source: Research6969.PairReceipts289
section Z6969Source2886
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5780:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5780:EarlyJoinBridgeThreeRule.check cell5780 (2:Fin 18)=true:=by decide +kernel
def cell5781:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5781:EarlyJoinBridgeThreeRule.check cell5781 (2:Fin 18)=true:=by decide +kernel
def cell5782:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5782:EarlyJoinBridgeThreeRule.check cell5782 (2:Fin 18)=true:=by decide +kernel
def cell5783:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5783:EarlyJoinBridgeThreeRule.check cell5783 (2:Fin 18)=true:=by decide +kernel
private def rows5784 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨60,60,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5784 : EarlyJoinBridgeStockPairs.checked rows5784 = true := by decide +kernel
theorem route5784 (i : Fin 12) : (rows5784.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5784 i

def cell5796:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5796:EarlyJoinBridgeThreeRule.check cell5796 (2:Fin 18)=true:=by decide +kernel
def cell5797:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5797:EarlyJoinBridgeThreeRule.check cell5797 (2:Fin 18)=true:=by decide +kernel
def cell5798:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5798:EarlyJoinBridgeThreeRule.check cell5798 (2:Fin 18)=true:=by decide +kernel
def cell5799:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5799:EarlyJoinBridgeThreeRule.check cell5799 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2886

-- Source: Research6969.PairReceipts290
section Z6969Source2887
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5800:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5800:EarlyJoinBridgeThreeRule.check cell5800 (2:Fin 18)=true:=by decide +kernel
def cell5801:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5801:EarlyJoinBridgeThreeRule.check cell5801 (2:Fin 18)=true:=by decide +kernel
def cell5802:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1839]⟩
theorem check5802:EarlyJoinBridgeThreeRule.check cell5802 (2:Fin 18)=true:=by decide +kernel
def cell5803:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1840]⟩
theorem check5803:EarlyJoinBridgeThreeRule.check cell5803 (2:Fin 18)=true:=by decide +kernel
def cell5804:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1841]⟩
theorem check5804:EarlyJoinBridgeThreeRule.check cell5804 (2:Fin 18)=true:=by decide +kernel
def cell5805:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1842]⟩
theorem check5805:EarlyJoinBridgeThreeRule.check cell5805 (2:Fin 18)=true:=by decide +kernel
def cell5806:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5806:EarlyJoinBridgeThreeRule.check cell5806 (2:Fin 18)=true:=by decide +kernel
def cell5807:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5807:EarlyJoinBridgeThreeRule.check cell5807 (2:Fin 18)=true:=by decide +kernel
def cell5808:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5808:EarlyJoinBridgeThreeRule.check cell5808 (2:Fin 18)=true:=by decide +kernel
def cell5809:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5809:EarlyJoinBridgeThreeRule.check cell5809 (2:Fin 18)=true:=by decide +kernel
def cell5810:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5810:EarlyJoinBridgeThreeRule.check cell5810 (2:Fin 18)=true:=by decide +kernel
def cell5811:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5811:EarlyJoinBridgeThreeRule.check cell5811 (2:Fin 18)=true:=by decide +kernel
def cell5812:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5812:EarlyJoinBridgeThreeRule.check cell5812 (2:Fin 18)=true:=by decide +kernel
def cell5813:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5813:EarlyJoinBridgeThreeRule.check cell5813 (2:Fin 18)=true:=by decide +kernel
def cell5814:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5814:EarlyJoinBridgeThreeRule.check cell5814 (2:Fin 18)=true:=by decide +kernel
def cell5815:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5815:EarlyJoinBridgeThreeRule.check cell5815 (2:Fin 18)=true:=by decide +kernel
def cell5816:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5816:EarlyJoinBridgeThreeRule.check cell5816 (2:Fin 18)=true:=by decide +kernel
def cell5817:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5817:EarlyJoinBridgeThreeRule.check cell5817 (2:Fin 18)=true:=by decide +kernel
def cell5818:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5818:EarlyJoinBridgeThreeRule.check cell5818 (2:Fin 18)=true:=by decide +kernel
def cell5819:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5819:EarlyJoinBridgeThreeRule.check cell5819 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2887

-- Source: Research6969.PairReceipts291
section Z6969Source2888
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5820:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5820:EarlyJoinBridgeThreeRule.check cell5820 (2:Fin 18)=true:=by decide +kernel
def cell5821:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5821:EarlyJoinBridgeThreeRule.check cell5821 (2:Fin 18)=true:=by decide +kernel
private def rows5822 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨61,61,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5822 : EarlyJoinBridgeStockPairs.checked rows5822 = true := by decide +kernel
theorem route5822 (i : Fin 12) : (rows5822.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5822 i

def cell5834:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5834:EarlyJoinBridgeThreeRule.check cell5834 (2:Fin 18)=true:=by decide +kernel
def cell5835:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5835:EarlyJoinBridgeThreeRule.check cell5835 (2:Fin 18)=true:=by decide +kernel
def cell5836:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5836:EarlyJoinBridgeThreeRule.check cell5836 (2:Fin 18)=true:=by decide +kernel
def cell5837:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5837:EarlyJoinBridgeThreeRule.check cell5837 (2:Fin 18)=true:=by decide +kernel
def cell5838:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,37,some 37,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5838:EarlyJoinBridgeThreeRule.check cell5838 (2:Fin 18)=true:=by decide +kernel
def cell5839:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,37,some 37,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5839:EarlyJoinBridgeThreeRule.check cell5839 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2888
