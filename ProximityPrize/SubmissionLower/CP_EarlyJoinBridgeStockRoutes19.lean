import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes18
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts311
section Z6969Source2840
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6220:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6220:EarlyJoinBridgeThreeRule.check cell6220 (2:Fin 18)=true:=by decide +kernel
def cell6221:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6221:EarlyJoinBridgeThreeRule.check cell6221 (2:Fin 18)=true:=by decide +kernel
private def rows6222 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨52,52,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩]
private theorem paid6222 : EarlyJoinBridgeStockPairs.checked rows6222 = true := by decide +kernel
theorem route6222 (i : Fin 12) : (rows6222.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6222 i

def cell6233:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6233:EarlyJoinBridgeThreeRule.check cell6233 (2:Fin 18)=true:=by decide +kernel
def cell6234:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6234:EarlyJoinBridgeThreeRule.check cell6234 (2:Fin 18)=true:=by decide +kernel
def cell6235:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6235:EarlyJoinBridgeThreeRule.check cell6235 (2:Fin 18)=true:=by decide +kernel
def cell6236:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6236:EarlyJoinBridgeThreeRule.check cell6236 (2:Fin 18)=true:=by decide +kernel
def cell6237:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6237:EarlyJoinBridgeThreeRule.check cell6237 (2:Fin 18)=true:=by decide +kernel
def cell6238:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6238:EarlyJoinBridgeThreeRule.check cell6238 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2840

-- Source: Research6969.PairReceipts312
section Z6969Source2841
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6240 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨53,53,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid6240 : EarlyJoinBridgeStockPairs.checked rows6240 = true := by decide +kernel
theorem route6240 (i : Fin 14) : (rows6240.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6240 i

def cell6250:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6250:EarlyJoinBridgeThreeRule.check cell6250 (2:Fin 18)=true:=by decide +kernel
def cell6251:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6251:EarlyJoinBridgeThreeRule.check cell6251 (2:Fin 18)=true:=by decide +kernel
def cell6252:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6252:EarlyJoinBridgeThreeRule.check cell6252 (2:Fin 18)=true:=by decide +kernel
def cell6253:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6253:EarlyJoinBridgeThreeRule.check cell6253 (2:Fin 18)=true:=by decide +kernel
def cell6254:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6254:EarlyJoinBridgeThreeRule.check cell6254 (2:Fin 18)=true:=by decide +kernel
def cell6255:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6255:EarlyJoinBridgeThreeRule.check cell6255 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2841

-- Source: Research6969.PairReceipts313
section Z6969Source2842
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6260 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨54,54,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩]
private theorem paid6260 : EarlyJoinBridgeStockPairs.checked rows6260 = true := by decide +kernel
theorem route6260 (i : Fin 14) : (rows6260.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6260 i

def cell6267:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6267:EarlyJoinBridgeThreeRule.check cell6267 (2:Fin 18)=true:=by decide +kernel
def cell6268:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6268:EarlyJoinBridgeThreeRule.check cell6268 (2:Fin 18)=true:=by decide +kernel
def cell6269:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6269:EarlyJoinBridgeThreeRule.check cell6269 (2:Fin 18)=true:=by decide +kernel
def cell6270:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6270:EarlyJoinBridgeThreeRule.check cell6270 (2:Fin 18)=true:=by decide +kernel
def cell6271:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6271:EarlyJoinBridgeThreeRule.check cell6271 (2:Fin 18)=true:=by decide +kernel
def cell6272:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6272:EarlyJoinBridgeThreeRule.check cell6272 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2842

-- Source: Research6969.PairReceipts314
section Z6969Source2843
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6280 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨55,55,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6280 : EarlyJoinBridgeStockPairs.checked rows6280 = true := by decide +kernel
theorem route6280 (i : Fin 14) : (rows6280.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6280 i

def cell6284:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6284:EarlyJoinBridgeThreeRule.check cell6284 (2:Fin 18)=true:=by decide +kernel
def cell6285:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6285:EarlyJoinBridgeThreeRule.check cell6285 (2:Fin 18)=true:=by decide +kernel
def cell6286:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6286:EarlyJoinBridgeThreeRule.check cell6286 (2:Fin 18)=true:=by decide +kernel
def cell6287:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6287:EarlyJoinBridgeThreeRule.check cell6287 (2:Fin 18)=true:=by decide +kernel
def cell6288:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6288:EarlyJoinBridgeThreeRule.check cell6288 (2:Fin 18)=true:=by decide +kernel
def cell6289:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6289:EarlyJoinBridgeThreeRule.check cell6289 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2843

-- Source: Research6969.PairReceipts315
section Z6969Source2844
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6300 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨56,56,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6300 : EarlyJoinBridgeStockPairs.checked rows6300 = true := by decide +kernel
theorem route6300 (i : Fin 14) : (rows6300.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6300 i

def cell6302:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6302:EarlyJoinBridgeThreeRule.check cell6302 (2:Fin 18)=true:=by decide +kernel
def cell6303:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6303:EarlyJoinBridgeThreeRule.check cell6303 (2:Fin 18)=true:=by decide +kernel
def cell6304:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6304:EarlyJoinBridgeThreeRule.check cell6304 (2:Fin 18)=true:=by decide +kernel
def cell6305:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6305:EarlyJoinBridgeThreeRule.check cell6305 (2:Fin 18)=true:=by decide +kernel
def cell6306:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6306:EarlyJoinBridgeThreeRule.check cell6306 (2:Fin 18)=true:=by decide +kernel

def cell6319:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6319:EarlyJoinBridgeThreeRule.check cell6319 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2844

-- Source: Research6969.PairReceipts316
section Z6969Source2845
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6320:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6320:EarlyJoinBridgeThreeRule.check cell6320 (2:Fin 18)=true:=by decide +kernel
def cell6321:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6321:EarlyJoinBridgeThreeRule.check cell6321 (2:Fin 18)=true:=by decide +kernel
def cell6322:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6322:EarlyJoinBridgeThreeRule.check cell6322 (2:Fin 18)=true:=by decide +kernel
def cell6323:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6323:EarlyJoinBridgeThreeRule.check cell6323 (2:Fin 18)=true:=by decide +kernel
private def rows6324 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨58,58,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6324 : EarlyJoinBridgeStockPairs.checked rows6324 = true := by decide +kernel
theorem route6324 (i : Fin 12) : (rows6324.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6324 i

def cell6336:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6336:EarlyJoinBridgeThreeRule.check cell6336 (2:Fin 18)=true:=by decide +kernel
def cell6337:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6337:EarlyJoinBridgeThreeRule.check cell6337 (2:Fin 18)=true:=by decide +kernel
def cell6338:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6338:EarlyJoinBridgeThreeRule.check cell6338 (2:Fin 18)=true:=by decide +kernel
def cell6339:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6339:EarlyJoinBridgeThreeRule.check cell6339 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2845

-- Source: Research6969.PairReceipts317
section Z6969Source2846
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6340:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6340:EarlyJoinBridgeThreeRule.check cell6340 (2:Fin 18)=true:=by decide +kernel
private def rows6341 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨59,59,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6341 : EarlyJoinBridgeStockPairs.checked rows6341 = true := by decide +kernel
theorem route6341 (i : Fin 14) : (rows6341.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6341 i

def cell6353:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6353:EarlyJoinBridgeThreeRule.check cell6353 (2:Fin 18)=true:=by decide +kernel
def cell6354:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6354:EarlyJoinBridgeThreeRule.check cell6354 (2:Fin 18)=true:=by decide +kernel
def cell6355:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6355:EarlyJoinBridgeThreeRule.check cell6355 (2:Fin 18)=true:=by decide +kernel
def cell6356:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6356:EarlyJoinBridgeThreeRule.check cell6356 (2:Fin 18)=true:=by decide +kernel
def cell6357:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6357:EarlyJoinBridgeThreeRule.check cell6357 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2846

-- Source: Research6969.PairReceipts318
section Z6969Source2847
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6360 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨60,60,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩]
private theorem paid6360 : EarlyJoinBridgeStockPairs.checked rows6360 = true := by decide +kernel
theorem route6360 (i : Fin 15) : (rows6360.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6360 i

def cell6370:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6370:EarlyJoinBridgeThreeRule.check cell6370 (2:Fin 18)=true:=by decide +kernel
def cell6371:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6371:EarlyJoinBridgeThreeRule.check cell6371 (2:Fin 18)=true:=by decide +kernel
def cell6372:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6372:EarlyJoinBridgeThreeRule.check cell6372 (2:Fin 18)=true:=by decide +kernel
def cell6373:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6373:EarlyJoinBridgeThreeRule.check cell6373 (2:Fin 18)=true:=by decide +kernel
def cell6374:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6374:EarlyJoinBridgeThreeRule.check cell6374 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2847

-- Source: Research6969.PairReceipts319
section Z6969Source2848
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6380 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨61,61,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid6380 : EarlyJoinBridgeStockPairs.checked rows6380 = true := by decide +kernel
theorem route6380 (i : Fin 15) : (rows6380.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6380 i

def cell6387:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6387:EarlyJoinBridgeThreeRule.check cell6387 (2:Fin 18)=true:=by decide +kernel
def cell6388:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6388:EarlyJoinBridgeThreeRule.check cell6388 (2:Fin 18)=true:=by decide +kernel
def cell6389:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6389:EarlyJoinBridgeThreeRule.check cell6389 (2:Fin 18)=true:=by decide +kernel
def cell6390:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6390:EarlyJoinBridgeThreeRule.check cell6390 (2:Fin 18)=true:=by decide +kernel
def cell6391:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6391:EarlyJoinBridgeThreeRule.check cell6391 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2848

-- Source: Research6969.PairReceipts320
section Z6969Source2849
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6400 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨62,62,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6400 : EarlyJoinBridgeStockPairs.checked rows6400 = true := by decide +kernel
theorem route6400 (i : Fin 15) : (rows6400.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6400 i

def cell6404:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6404:EarlyJoinBridgeThreeRule.check cell6404 (2:Fin 18)=true:=by decide +kernel
def cell6405:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6405:EarlyJoinBridgeThreeRule.check cell6405 (2:Fin 18)=true:=by decide +kernel
def cell6406:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6406:EarlyJoinBridgeThreeRule.check cell6406 (2:Fin 18)=true:=by decide +kernel
def cell6407:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6407:EarlyJoinBridgeThreeRule.check cell6407 (2:Fin 18)=true:=by decide +kernel
def cell6408:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6408:EarlyJoinBridgeThreeRule.check cell6408 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2849

-- Source: Research6969.PairReceipts321
section Z6969Source2850
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6420 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨63,63,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6420 : EarlyJoinBridgeStockPairs.checked rows6420 = true := by decide +kernel
theorem route6420 (i : Fin 11) : (rows6420.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6420 i
def cell6421:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6421:EarlyJoinBridgeThreeRule.check cell6421 (2:Fin 18)=true:=by decide +kernel
def cell6422:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6422:EarlyJoinBridgeThreeRule.check cell6422 (2:Fin 18)=true:=by decide +kernel
def cell6423:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6423:EarlyJoinBridgeThreeRule.check cell6423 (2:Fin 18)=true:=by decide +kernel
def cell6424:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6424:EarlyJoinBridgeThreeRule.check cell6424 (2:Fin 18)=true:=by decide +kernel
def cell6425:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6425:EarlyJoinBridgeThreeRule.check cell6425 (2:Fin 18)=true:=by decide +kernel

def cell6436:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩
theorem check6436:EarlyJoinBridgeThreeRule.check cell6436 (2:Fin 18)=true:=by decide +kernel
def cell6437:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6437:EarlyJoinBridgeThreeRule.check cell6437 (2:Fin 18)=true:=by decide +kernel
def cell6438:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6438:EarlyJoinBridgeThreeRule.check cell6438 (2:Fin 18)=true:=by decide +kernel
def cell6439:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6439:EarlyJoinBridgeThreeRule.check cell6439 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2850

-- Source: Research6969.PairReceipts322
section Z6969Source2851
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6440:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6440:EarlyJoinBridgeThreeRule.check cell6440 (2:Fin 18)=true:=by decide +kernel
def cell6441:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6441:EarlyJoinBridgeThreeRule.check cell6441 (2:Fin 18)=true:=by decide +kernel
private def rows6442 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨51,51,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6442 : EarlyJoinBridgeStockPairs.checked rows6442 = true := by decide +kernel
theorem route6442 (i : Fin 13) : (rows6442.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6442 i

def cell6453:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6453:EarlyJoinBridgeThreeRule.check cell6453 (2:Fin 18)=true:=by decide +kernel
def cell6454:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6454:EarlyJoinBridgeThreeRule.check cell6454 (2:Fin 18)=true:=by decide +kernel
def cell6455:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6455:EarlyJoinBridgeThreeRule.check cell6455 (2:Fin 18)=true:=by decide +kernel
def cell6456:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6456:EarlyJoinBridgeThreeRule.check cell6456 (2:Fin 18)=true:=by decide +kernel
def cell6457:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6457:EarlyJoinBridgeThreeRule.check cell6457 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2851

-- Source: Research6969.PairReceipts323
section Z6969Source2852
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6460 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨52,52,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6460 : EarlyJoinBridgeStockPairs.checked rows6460 = true := by decide +kernel
theorem route6460 (i : Fin 15) : (rows6460.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6460 i

def cell6469:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6469:EarlyJoinBridgeThreeRule.check cell6469 (2:Fin 18)=true:=by decide +kernel
def cell6470:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6470:EarlyJoinBridgeThreeRule.check cell6470 (2:Fin 18)=true:=by decide +kernel
def cell6471:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6471:EarlyJoinBridgeThreeRule.check cell6471 (2:Fin 18)=true:=by decide +kernel
def cell6472:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6472:EarlyJoinBridgeThreeRule.check cell6472 (2:Fin 18)=true:=by decide +kernel
def cell6473:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6473:EarlyJoinBridgeThreeRule.check cell6473 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2852

-- Source: Research6969.PairReceipts324
section Z6969Source2853
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6480 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨53,53,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6480 : EarlyJoinBridgeStockPairs.checked rows6480 = true := by decide +kernel
theorem route6480 (i : Fin 15) : (rows6480.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6480 i

def cell6485:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6485:EarlyJoinBridgeThreeRule.check cell6485 (2:Fin 18)=true:=by decide +kernel
def cell6486:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6486:EarlyJoinBridgeThreeRule.check cell6486 (2:Fin 18)=true:=by decide +kernel
def cell6487:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6487:EarlyJoinBridgeThreeRule.check cell6487 (2:Fin 18)=true:=by decide +kernel
def cell6488:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6488:EarlyJoinBridgeThreeRule.check cell6488 (2:Fin 18)=true:=by decide +kernel
def cell6489:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6489:EarlyJoinBridgeThreeRule.check cell6489 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2853

-- Source: Research6969.PairReceipts325
section Z6969Source2854
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6500 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨54,54,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6500 : EarlyJoinBridgeStockPairs.checked rows6500 = true := by decide +kernel
theorem route6500 (i : Fin 12) : (rows6500.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6500 i
def cell6501:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6501:EarlyJoinBridgeThreeRule.check cell6501 (2:Fin 18)=true:=by decide +kernel
def cell6502:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6502:EarlyJoinBridgeThreeRule.check cell6502 (2:Fin 18)=true:=by decide +kernel
def cell6503:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6503:EarlyJoinBridgeThreeRule.check cell6503 (2:Fin 18)=true:=by decide +kernel
def cell6504:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6504:EarlyJoinBridgeThreeRule.check cell6504 (2:Fin 18)=true:=by decide +kernel
def cell6505:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6505:EarlyJoinBridgeThreeRule.check cell6505 (2:Fin 18)=true:=by decide +kernel

def cell6517:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6517:EarlyJoinBridgeThreeRule.check cell6517 (2:Fin 18)=true:=by decide +kernel
def cell6518:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6518:EarlyJoinBridgeThreeRule.check cell6518 (2:Fin 18)=true:=by decide +kernel
def cell6519:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6519:EarlyJoinBridgeThreeRule.check cell6519 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2854

-- Source: Research6969.PairReceipts326
section Z6969Source2855
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6520:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6520:EarlyJoinBridgeThreeRule.check cell6520 (2:Fin 18)=true:=by decide +kernel
def cell6521:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6521:EarlyJoinBridgeThreeRule.check cell6521 (2:Fin 18)=true:=by decide +kernel
private def rows6522 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨56,56,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6522 : EarlyJoinBridgeStockPairs.checked rows6522 = true := by decide +kernel
theorem route6522 (i : Fin 14) : (rows6522.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6522 i

def cell6534:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6534:EarlyJoinBridgeThreeRule.check cell6534 (2:Fin 18)=true:=by decide +kernel
def cell6535:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6535:EarlyJoinBridgeThreeRule.check cell6535 (2:Fin 18)=true:=by decide +kernel
def cell6536:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6536:EarlyJoinBridgeThreeRule.check cell6536 (2:Fin 18)=true:=by decide +kernel
def cell6537:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6537:EarlyJoinBridgeThreeRule.check cell6537 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2855

-- Source: Research6969.PairReceipts327
section Z6969Source2856
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6540 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨57,57,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6540 : EarlyJoinBridgeStockPairs.checked rows6540 = true := by decide +kernel
theorem route6540 (i : Fin 16) : (rows6540.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6540 i

def cell6550:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6550:EarlyJoinBridgeThreeRule.check cell6550 (2:Fin 18)=true:=by decide +kernel
def cell6551:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6551:EarlyJoinBridgeThreeRule.check cell6551 (2:Fin 18)=true:=by decide +kernel
def cell6552:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6552:EarlyJoinBridgeThreeRule.check cell6552 (2:Fin 18)=true:=by decide +kernel
def cell6553:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6553:EarlyJoinBridgeThreeRule.check cell6553 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2856

-- Source: Research6969.PairReceipts328
section Z6969Source2857
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6560 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨58,58,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6560 : EarlyJoinBridgeStockPairs.checked rows6560 = true := by decide +kernel
theorem route6560 (i : Fin 16) : (rows6560.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6560 i

def cell6566:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6566:EarlyJoinBridgeThreeRule.check cell6566 (2:Fin 18)=true:=by decide +kernel
def cell6567:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6567:EarlyJoinBridgeThreeRule.check cell6567 (2:Fin 18)=true:=by decide +kernel
def cell6568:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6568:EarlyJoinBridgeThreeRule.check cell6568 (2:Fin 18)=true:=by decide +kernel
def cell6569:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6569:EarlyJoinBridgeThreeRule.check cell6569 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2857

-- Source: Research6969.PairReceipts329
section Z6969Source2858
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6580 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨59,59,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6580 : EarlyJoinBridgeStockPairs.checked rows6580 = true := by decide +kernel
theorem route6580 (i : Fin 14) : (rows6580.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6580 i

def cell6582:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6582:EarlyJoinBridgeThreeRule.check cell6582 (2:Fin 18)=true:=by decide +kernel
def cell6583:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6583:EarlyJoinBridgeThreeRule.check cell6583 (2:Fin 18)=true:=by decide +kernel
def cell6584:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6584:EarlyJoinBridgeThreeRule.check cell6584 (2:Fin 18)=true:=by decide +kernel
def cell6585:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6585:EarlyJoinBridgeThreeRule.check cell6585 (2:Fin 18)=true:=by decide +kernel

def cell6598:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6598:EarlyJoinBridgeThreeRule.check cell6598 (2:Fin 18)=true:=by decide +kernel
def cell6599:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6599:EarlyJoinBridgeThreeRule.check cell6599 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2858

-- Source: Research6969.PairReceipts330
section Z6969Source2859
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6600:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6600:EarlyJoinBridgeThreeRule.check cell6600 (2:Fin 18)=true:=by decide +kernel
def cell6601:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6601:EarlyJoinBridgeThreeRule.check cell6601 (2:Fin 18)=true:=by decide +kernel
private def rows6602 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨61,61,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6602 : EarlyJoinBridgeStockPairs.checked rows6602 = true := by decide +kernel
theorem route6602 (i : Fin 14) : (rows6602.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6602 i

def cell6614:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6614:EarlyJoinBridgeThreeRule.check cell6614 (2:Fin 18)=true:=by decide +kernel
def cell6615:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6615:EarlyJoinBridgeThreeRule.check cell6615 (2:Fin 18)=true:=by decide +kernel
def cell6616:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6616:EarlyJoinBridgeThreeRule.check cell6616 (2:Fin 18)=true:=by decide +kernel
def cell6617:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6617:EarlyJoinBridgeThreeRule.check cell6617 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2859

-- Source: Research6969.PairReceipts331
section Z6969Source2860
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6620 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨62,62,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6620 : EarlyJoinBridgeStockPairs.checked rows6620 = true := by decide +kernel
theorem route6620 (i : Fin 16) : (rows6620.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6620 i

def cell6630:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6630:EarlyJoinBridgeThreeRule.check cell6630 (2:Fin 18)=true:=by decide +kernel
def cell6631:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6631:EarlyJoinBridgeThreeRule.check cell6631 (2:Fin 18)=true:=by decide +kernel
def cell6632:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6632:EarlyJoinBridgeThreeRule.check cell6632 (2:Fin 18)=true:=by decide +kernel
def cell6633:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6633:EarlyJoinBridgeThreeRule.check cell6633 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2860

-- Source: Research6969.PairReceipts161
section Z6969Source2862
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3220 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,36,some 36,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1068],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,35,some 35,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1055],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,34,some 34,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1042],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 33,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,31,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1005],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,30,some 30,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test990],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 29,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,28,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test966],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,27,some 27,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,26,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test939],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid3220 : EarlyJoinBridgeStockPairs.checked rows3220 = true := by decide +kernel
theorem route3220 (i : Fin 20) : (rows3220.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3220 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2862

-- Source: Research6969.EarlyJoinBridgeHardFit3At150
section Z6969Source2863
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At150
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes51:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,25,some 25⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 25 ⟨
    (EarlyJoinBridgePairReceipts.route3220 10),
    (EarlyJoinBridgePairReceipts.route3220 11),
    (EarlyJoinBridgePairReceipts.route3220 12),
    (EarlyJoinBridgePairReceipts.route3220 13),
    (EarlyJoinBridgePairReceipts.route3220 14),
    (EarlyJoinBridgePairReceipts.route3220 15),
    (EarlyJoinBridgePairReceipts.route3220 16),
    (EarlyJoinBridgePairReceipts.route3220 17),
    (EarlyJoinBridgePairReceipts.route3220 18),
    (EarlyJoinBridgePairReceipts.route3220 19),
    (EarlyJoinBridgePairReceipts.route3240 0),
    (EarlyJoinBridgePairReceipts.route3240 1),
    (EarlyJoinBridgePairReceipts.route3240 2),
    (EarlyJoinBridgePairReceipts.route3240 3),
    (EarlyJoinBridgePairReceipts.route3240 4),
    (EarlyJoinBridgePairReceipts.route3240 5),
    (EarlyJoinBridgePairReceipts.route3240 6),
    (EarlyJoinBridgePairReceipts.route3240 7),
    (EarlyJoinBridgePairReceipts.route3240 8),
    (EarlyJoinBridgePairReceipts.route3240 9),
    (EarlyJoinBridgePairReceipts.route3240 10),
    (EarlyJoinBridgePairReceipts.route3240 11),
    (EarlyJoinBridgePairReceipts.route3240 12),
    (EarlyJoinBridgePairReceipts.route3240 13),
    (EarlyJoinBridgePairReceipts.route3240 14),
    (EarlyJoinBridgePairReceipts.route3240 15),
    trivial⟩)
theorem case150: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,25,some 25⟩:=EarlyJoinBridgePairRoute.start _ allAxes51
private def leaf52 := (EarlyJoinBridgePairReceipts.route3220 9)
theorem case151: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,26,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf52
private def leaf53 := (EarlyJoinBridgePairReceipts.route3220 8)
theorem case152: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,27,some 27⟩:=EarlyJoinBridgePairRoute.start _ leaf53
private def leaf54 := (EarlyJoinBridgePairReceipts.route3220 7)
theorem case153: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,28,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf54
private def leaf55 := (EarlyJoinBridgePairReceipts.route3220 6)
theorem case154: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,29,some 29⟩:=EarlyJoinBridgePairRoute.start _ leaf55
private def leaf56 := (EarlyJoinBridgePairReceipts.route3220 5)
theorem case155: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,30,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf56
private def leaf57 := (EarlyJoinBridgePairReceipts.route3220 4)
theorem case156: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf57
private def leaf58 := (EarlyJoinBridgePairReceipts.route3220 3)
theorem case157: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,33,some 33⟩:=EarlyJoinBridgePairRoute.start _ leaf58
private def leaf59 := (EarlyJoinBridgePairReceipts.route3220 2)
theorem case158: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,34,some 34⟩:=EarlyJoinBridgePairRoute.start _ leaf59
private def leaf60 := (EarlyJoinBridgePairReceipts.route3220 1)
theorem case159: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,35,some 35⟩:=EarlyJoinBridgePairRoute.start _ leaf60
end Research6969.EarlyJoinBridgeHardFit3At150
end Z6969Source2863

-- Source: Research6969.PairReceipts158
section Z6969Source2864
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3160 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,39,some 39,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩,2,markedAxisIntersection⟩]
private theorem paid3160 : EarlyJoinBridgeStockPairs.checked rows3160 = true := by decide +kernel
theorem route3160 (i : Fin 12) : (rows3160.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3160 i

def cell3172:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check3172:(cell3172.cap (2:Fin 18)).grade<cell3172.lowerGrade-cell3172.off:=by decide +kernel
def cell3173:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check3173:(cell3173.cap (2:Fin 18)).grade<cell3173.lowerGrade-cell3173.off:=by decide +kernel
def cell3174:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check3174:(cell3174.cap (2:Fin 18)).grade<cell3174.lowerGrade-cell3174.off:=by decide +kernel
def cell3175:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check3175:(cell3175.cap (2:Fin 18)).grade<cell3175.lowerGrade-cell3175.off:=by decide +kernel
def cell3176:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check3176:(cell3176.cap (2:Fin 18)).grade<cell3176.lowerGrade-cell3176.off:=by decide +kernel
def cell3177:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check3177:(cell3177.cap (2:Fin 18)).grade<cell3177.lowerGrade-cell3177.off:=by decide +kernel
def cell3178:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check3178:(cell3178.cap (2:Fin 18)).grade<cell3178.lowerGrade-cell3178.off:=by decide +kernel
def cell3179:EarlyJoinBridgePairCell.Row:=⟨50,63,10,3,39,some 39,38,some 38,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1859]⟩
theorem check3179:(cell3179.cap (2:Fin 18)).grade<cell3179.lowerGrade-cell3179.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2864
