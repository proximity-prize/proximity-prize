import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes28
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts262
section Z6969Source2732
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5240 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨54,54,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨54,54,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩]
private theorem paid5240 : EarlyJoinStockPairs.checked rows5240 = true := by decide +kernel
theorem route5240 (i : Fin 15) : (rows5240.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5240 i

def cell5251:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check5251:EarlyJoinThreeRule.check cell5251 (1:Fin 18)=true:=by decide +kernel
def cell5252:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5252:EarlyJoinThreeRule.check cell5252 (1:Fin 18)=true:=by decide +kernel
def cell5253:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5253:EarlyJoinThreeRule.check cell5253 (1:Fin 18)=true:=by decide +kernel
def cell5254:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5254:EarlyJoinThreeRule.check cell5254 (1:Fin 18)=true:=by decide +kernel
def cell5255:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5255:EarlyJoinThreeRule.check cell5255 (1:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2732

-- Source: Research6969.PairReceipts263
section Z6969Source2733
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5260 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨55,55,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨55,55,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid5260 : EarlyJoinStockPairs.checked rows5260 = true := by decide +kernel
theorem route5260 (i : Fin 15) : (rows5260.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5260 i

def cell5267:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check5267:EarlyJoinThreeRule.check cell5267 (1:Fin 18)=true:=by decide +kernel
def cell5268:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5268:EarlyJoinThreeRule.check cell5268 (1:Fin 18)=true:=by decide +kernel
def cell5269:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5269:EarlyJoinThreeRule.check cell5269 (1:Fin 18)=true:=by decide +kernel
def cell5270:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5270:EarlyJoinThreeRule.check cell5270 (1:Fin 18)=true:=by decide +kernel
def cell5271:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5271:EarlyJoinThreeRule.check cell5271 (1:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2733

-- Source: Research6969.PairReceipts264
section Z6969Source2734
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5280 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨56,56,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨56,56,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨57,57,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩]
private theorem paid5280 : EarlyJoinStockPairs.checked rows5280 = true := by decide +kernel
theorem route5280 (i : Fin 15) : (rows5280.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5280 i

def cell5283:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check5283:EarlyJoinThreeRule.check cell5283 (1:Fin 18)=true:=by decide +kernel
def cell5284:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5284:EarlyJoinThreeRule.check cell5284 (1:Fin 18)=true:=by decide +kernel
def cell5285:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5285:EarlyJoinThreeRule.check cell5285 (1:Fin 18)=true:=by decide +kernel
def cell5286:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5286:EarlyJoinThreeRule.check cell5286 (1:Fin 18)=true:=by decide +kernel
def cell5287:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5287:EarlyJoinThreeRule.check cell5287 (1:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2734

-- Source: Research6969.PairReceipts265
section Z6969Source2735
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5300:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5300:EarlyJoinThreeRule.check cell5300 (1:Fin 18)=true:=by decide +kernel
def cell5301:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5301:EarlyJoinThreeRule.check cell5301 (1:Fin 18)=true:=by decide +kernel
def cell5302:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5302:EarlyJoinThreeRule.check cell5302 (1:Fin 18)=true:=by decide +kernel
def cell5303:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5303:EarlyJoinThreeRule.check cell5303 (1:Fin 18)=true:=by decide +kernel
private def rows5304 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨58,58,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨58,58,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩]
private theorem paid5304 : EarlyJoinStockPairs.checked rows5304 = true := by decide +kernel
theorem route5304 (i : Fin 12) : (rows5304.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5304 i

def cell5316:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5316:EarlyJoinThreeRule.check cell5316 (1:Fin 18)=true:=by decide +kernel
def cell5317:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5317:EarlyJoinThreeRule.check cell5317 (1:Fin 18)=true:=by decide +kernel
def cell5318:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5318:EarlyJoinThreeRule.check cell5318 (1:Fin 18)=true:=by decide +kernel
def cell5319:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5319:EarlyJoinThreeRule.check cell5319 (1:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2735

-- Source: Research6969.PairReceipts266
section Z6969Source2736
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5320 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨59,59,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨59,59,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩]
private theorem paid5320 : EarlyJoinStockPairs.checked rows5320 = true := by decide +kernel
theorem route5320 (i : Fin 16) : (rows5320.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5320 i

def cell5332:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5332:EarlyJoinThreeRule.check cell5332 (1:Fin 18)=true:=by decide +kernel
def cell5333:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5333:EarlyJoinThreeRule.check cell5333 (1:Fin 18)=true:=by decide +kernel
def cell5334:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5334:EarlyJoinThreeRule.check cell5334 (1:Fin 18)=true:=by decide +kernel
def cell5335:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5335:EarlyJoinThreeRule.check cell5335 (1:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2736

-- Source: Research6969.PairReceipts267
section Z6969Source2737
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5340 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨60,60,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨60,60,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid5340 : EarlyJoinStockPairs.checked rows5340 = true := by decide +kernel
theorem route5340 (i : Fin 16) : (rows5340.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5340 i

def cell5348:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5348:EarlyJoinThreeRule.check cell5348 (1:Fin 18)=true:=by decide +kernel
def cell5349:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5349:EarlyJoinThreeRule.check cell5349 (1:Fin 18)=true:=by decide +kernel
def cell5350:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5350:EarlyJoinThreeRule.check cell5350 (1:Fin 18)=true:=by decide +kernel
def cell5351:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5351:EarlyJoinThreeRule.check cell5351 (1:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2737

-- Source: Research6969.PairReceipts268
section Z6969Source2738
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5360 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨61,61,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨61,61,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨62,62,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩]
private theorem paid5360 : EarlyJoinStockPairs.checked rows5360 = true := by decide +kernel
theorem route5360 (i : Fin 16) : (rows5360.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5360 i

def cell5364:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5364:EarlyJoinThreeRule.check cell5364 (1:Fin 18)=true:=by decide +kernel
def cell5365:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5365:EarlyJoinThreeRule.check cell5365 (1:Fin 18)=true:=by decide +kernel
def cell5366:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5366:EarlyJoinThreeRule.check cell5366 (1:Fin 18)=true:=by decide +kernel
def cell5367:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5367:EarlyJoinThreeRule.check cell5367 (1:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2738

-- Source: Research6969.PairReceipts269
section Z6969Source2739
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5380:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5380:EarlyJoinThreeRule.check cell5380 (1:Fin 18)=true:=by decide +kernel
def cell5381:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5381:EarlyJoinThreeRule.check cell5381 (1:Fin 18)=true:=by decide +kernel
def cell5382:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5382:EarlyJoinThreeRule.check cell5382 (1:Fin 18)=true:=by decide +kernel
def cell5383:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5383:EarlyJoinThreeRule.check cell5383 (1:Fin 18)=true:=by decide +kernel
private def rows5384 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨63,63,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨63,63,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩]
private theorem paid5384 : EarlyJoinStockPairs.checked rows5384 = true := by decide +kernel
theorem route5384 (i : Fin 12) : (rows5384.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5384 i

def cell5396:EarlyJoinPairCell.Row:=⟨63,63,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check5396:EarlyJoinThreeRule.check cell5396 (1:Fin 18)=true:=by decide +kernel
def cell5397:EarlyJoinPairCell.Row:=⟨63,63,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check5397:EarlyJoinThreeRule.check cell5397 (1:Fin 18)=true:=by decide +kernel
def cell5398:EarlyJoinPairCell.Row:=⟨63,63,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check5398:EarlyJoinThreeRule.check cell5398 (1:Fin 18)=true:=by decide +kernel
def cell5399:EarlyJoinPairCell.Row:=⟨63,63,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check5399:EarlyJoinThreeRule.check cell5399 (1:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2739

-- Source: Research6969.EarlyJoinHardFit2At150
section Z6969Source2740
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At150
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route2020 8)
theorem case150: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,59,some 60⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route2020 7)
theorem case151: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,61,some 64⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route2300 15)
theorem case152: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route2300 14)
theorem case153: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route2300 13)
theorem case154: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route2300 12)
theorem case155: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,14,some 14⟩:=EarlyJoinPairRoute.start _ leaf5
private theorem allAxes37:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨50,50,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5160 5),
    (EarlyJoinPairReceipts.route5160 6),
    (EarlyJoinPairReceipts.route5160 7),
    (EarlyJoinPairReceipts.route5160 8),
    (EarlyJoinPairReceipts.route5180 0),
    (EarlyJoinPairReceipts.route5180 1),
    (EarlyJoinPairReceipts.route5180 2),
    (EarlyJoinPairReceipts.route5180 3),
    (EarlyJoinPairReceipts.route5180 4),
    (EarlyJoinPairReceipts.route5180 5),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5186 EarlyJoinPairReceipts.check5186 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5187 EarlyJoinPairReceipts.check5187 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5188 EarlyJoinPairReceipts.check5188 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5189 EarlyJoinPairReceipts.check5189 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5190 EarlyJoinPairReceipts.check5190 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5191 EarlyJoinPairReceipts.check5191 (by decide) (none),
    trivial⟩)
private theorem allAxes69:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨51,51,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5180 6),
    (EarlyJoinPairReceipts.route5180 7),
    (EarlyJoinPairReceipts.route5180 8),
    (EarlyJoinPairReceipts.route5180 9),
    (EarlyJoinPairReceipts.route5180 10),
    (EarlyJoinPairReceipts.route5180 11),
    (EarlyJoinPairReceipts.route5180 12),
    (EarlyJoinPairReceipts.route5180 13),
    (EarlyJoinPairReceipts.route5200 0),
    (EarlyJoinPairReceipts.route5200 1),
    (EarlyJoinPairReceipts.route5200 2),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5203 EarlyJoinPairReceipts.check5203 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5204 EarlyJoinPairReceipts.check5204 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5205 EarlyJoinPairReceipts.check5205 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5206 EarlyJoinPairReceipts.check5206 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5207 EarlyJoinPairReceipts.check5207 (by decide) (none),
    trivial⟩)
private theorem allAxes101:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨52,52,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5200 3),
    (EarlyJoinPairReceipts.route5200 4),
    (EarlyJoinPairReceipts.route5200 5),
    (EarlyJoinPairReceipts.route5200 6),
    (EarlyJoinPairReceipts.route5200 7),
    (EarlyJoinPairReceipts.route5200 8),
    (EarlyJoinPairReceipts.route5200 9),
    (EarlyJoinPairReceipts.route5200 10),
    (EarlyJoinPairReceipts.route5200 11),
    (EarlyJoinPairReceipts.route5200 12),
    (EarlyJoinPairReceipts.route5200 13),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5219 EarlyJoinPairReceipts.check5219 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5220 EarlyJoinPairReceipts.check5220 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5221 EarlyJoinPairReceipts.check5221 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5222 EarlyJoinPairReceipts.check5222 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5223 EarlyJoinPairReceipts.check5223 (by decide) (none),
    trivial⟩)
private theorem allAxes133:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨53,53,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5224 0),
    (EarlyJoinPairReceipts.route5224 1),
    (EarlyJoinPairReceipts.route5224 2),
    (EarlyJoinPairReceipts.route5224 3),
    (EarlyJoinPairReceipts.route5224 4),
    (EarlyJoinPairReceipts.route5224 5),
    (EarlyJoinPairReceipts.route5224 6),
    (EarlyJoinPairReceipts.route5224 7),
    (EarlyJoinPairReceipts.route5224 8),
    (EarlyJoinPairReceipts.route5224 9),
    (EarlyJoinPairReceipts.route5224 10),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5235 EarlyJoinPairReceipts.check5235 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5236 EarlyJoinPairReceipts.check5236 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5237 EarlyJoinPairReceipts.check5237 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5238 EarlyJoinPairReceipts.check5238 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5239 EarlyJoinPairReceipts.check5239 (by decide) (none),
    trivial⟩)
private theorem allAxes165:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨54,54,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5240 0),
    (EarlyJoinPairReceipts.route5240 1),
    (EarlyJoinPairReceipts.route5240 2),
    (EarlyJoinPairReceipts.route5240 3),
    (EarlyJoinPairReceipts.route5240 4),
    (EarlyJoinPairReceipts.route5240 5),
    (EarlyJoinPairReceipts.route5240 6),
    (EarlyJoinPairReceipts.route5240 7),
    (EarlyJoinPairReceipts.route5240 8),
    (EarlyJoinPairReceipts.route5240 9),
    (EarlyJoinPairReceipts.route5240 10),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5251 EarlyJoinPairReceipts.check5251 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5252 EarlyJoinPairReceipts.check5252 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5253 EarlyJoinPairReceipts.check5253 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5254 EarlyJoinPairReceipts.check5254 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5255 EarlyJoinPairReceipts.check5255 (by decide) (none),
    trivial⟩)
private theorem allAxes197:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨55,55,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5240 11),
    (EarlyJoinPairReceipts.route5240 12),
    (EarlyJoinPairReceipts.route5240 13),
    (EarlyJoinPairReceipts.route5240 14),
    (EarlyJoinPairReceipts.route5260 0),
    (EarlyJoinPairReceipts.route5260 1),
    (EarlyJoinPairReceipts.route5260 2),
    (EarlyJoinPairReceipts.route5260 3),
    (EarlyJoinPairReceipts.route5260 4),
    (EarlyJoinPairReceipts.route5260 5),
    (EarlyJoinPairReceipts.route5260 6),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5267 EarlyJoinPairReceipts.check5267 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5268 EarlyJoinPairReceipts.check5268 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5269 EarlyJoinPairReceipts.check5269 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5270 EarlyJoinPairReceipts.check5270 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5271 EarlyJoinPairReceipts.check5271 (by decide) (none),
    trivial⟩)
private theorem allAxes229:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨56,56,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5260 7),
    (EarlyJoinPairReceipts.route5260 8),
    (EarlyJoinPairReceipts.route5260 9),
    (EarlyJoinPairReceipts.route5260 10),
    (EarlyJoinPairReceipts.route5260 11),
    (EarlyJoinPairReceipts.route5260 12),
    (EarlyJoinPairReceipts.route5260 13),
    (EarlyJoinPairReceipts.route5260 14),
    (EarlyJoinPairReceipts.route5280 0),
    (EarlyJoinPairReceipts.route5280 1),
    (EarlyJoinPairReceipts.route5280 2),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5283 EarlyJoinPairReceipts.check5283 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5284 EarlyJoinPairReceipts.check5284 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5285 EarlyJoinPairReceipts.check5285 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5286 EarlyJoinPairReceipts.check5286 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5287 EarlyJoinPairReceipts.check5287 (by decide) (none),
    trivial⟩)
private theorem allAxes261:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨57,57,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5280 3),
    (EarlyJoinPairReceipts.route5280 4),
    (EarlyJoinPairReceipts.route5280 5),
    (EarlyJoinPairReceipts.route5280 6),
    (EarlyJoinPairReceipts.route5280 7),
    (EarlyJoinPairReceipts.route5280 8),
    (EarlyJoinPairReceipts.route5280 9),
    (EarlyJoinPairReceipts.route5280 10),
    (EarlyJoinPairReceipts.route5280 11),
    (EarlyJoinPairReceipts.route5280 12),
    (EarlyJoinPairReceipts.route5280 13),
    (EarlyJoinPairReceipts.route5280 14),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5300 EarlyJoinPairReceipts.check5300 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5301 EarlyJoinPairReceipts.check5301 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5302 EarlyJoinPairReceipts.check5302 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5303 EarlyJoinPairReceipts.check5303 (by decide) (none),
    trivial⟩)
private theorem allAxes293:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨58,58,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5304 0),
    (EarlyJoinPairReceipts.route5304 1),
    (EarlyJoinPairReceipts.route5304 2),
    (EarlyJoinPairReceipts.route5304 3),
    (EarlyJoinPairReceipts.route5304 4),
    (EarlyJoinPairReceipts.route5304 5),
    (EarlyJoinPairReceipts.route5304 6),
    (EarlyJoinPairReceipts.route5304 7),
    (EarlyJoinPairReceipts.route5304 8),
    (EarlyJoinPairReceipts.route5304 9),
    (EarlyJoinPairReceipts.route5304 10),
    (EarlyJoinPairReceipts.route5304 11),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5316 EarlyJoinPairReceipts.check5316 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5317 EarlyJoinPairReceipts.check5317 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5318 EarlyJoinPairReceipts.check5318 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5319 EarlyJoinPairReceipts.check5319 (by decide) (none),
    trivial⟩)
private theorem allAxes325:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨59,59,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5320 0),
    (EarlyJoinPairReceipts.route5320 1),
    (EarlyJoinPairReceipts.route5320 2),
    (EarlyJoinPairReceipts.route5320 3),
    (EarlyJoinPairReceipts.route5320 4),
    (EarlyJoinPairReceipts.route5320 5),
    (EarlyJoinPairReceipts.route5320 6),
    (EarlyJoinPairReceipts.route5320 7),
    (EarlyJoinPairReceipts.route5320 8),
    (EarlyJoinPairReceipts.route5320 9),
    (EarlyJoinPairReceipts.route5320 10),
    (EarlyJoinPairReceipts.route5320 11),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5332 EarlyJoinPairReceipts.check5332 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5333 EarlyJoinPairReceipts.check5333 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5334 EarlyJoinPairReceipts.check5334 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5335 EarlyJoinPairReceipts.check5335 (by decide) (none),
    trivial⟩)
private theorem allAxes357:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨60,60,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5320 12),
    (EarlyJoinPairReceipts.route5320 13),
    (EarlyJoinPairReceipts.route5320 14),
    (EarlyJoinPairReceipts.route5320 15),
    (EarlyJoinPairReceipts.route5340 0),
    (EarlyJoinPairReceipts.route5340 1),
    (EarlyJoinPairReceipts.route5340 2),
    (EarlyJoinPairReceipts.route5340 3),
    (EarlyJoinPairReceipts.route5340 4),
    (EarlyJoinPairReceipts.route5340 5),
    (EarlyJoinPairReceipts.route5340 6),
    (EarlyJoinPairReceipts.route5340 7),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5348 EarlyJoinPairReceipts.check5348 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5349 EarlyJoinPairReceipts.check5349 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5350 EarlyJoinPairReceipts.check5350 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5351 EarlyJoinPairReceipts.check5351 (by decide) (none),
    trivial⟩)
private theorem allAxes389:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨61,61,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5340 8),
    (EarlyJoinPairReceipts.route5340 9),
    (EarlyJoinPairReceipts.route5340 10),
    (EarlyJoinPairReceipts.route5340 11),
    (EarlyJoinPairReceipts.route5340 12),
    (EarlyJoinPairReceipts.route5340 13),
    (EarlyJoinPairReceipts.route5340 14),
    (EarlyJoinPairReceipts.route5340 15),
    (EarlyJoinPairReceipts.route5360 0),
    (EarlyJoinPairReceipts.route5360 1),
    (EarlyJoinPairReceipts.route5360 2),
    (EarlyJoinPairReceipts.route5360 3),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5364 EarlyJoinPairReceipts.check5364 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5365 EarlyJoinPairReceipts.check5365 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5366 EarlyJoinPairReceipts.check5366 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5367 EarlyJoinPairReceipts.check5367 (by decide) (none),
    trivial⟩)
private theorem allAxes421:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨62,62,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5360 4),
    (EarlyJoinPairReceipts.route5360 5),
    (EarlyJoinPairReceipts.route5360 6),
    (EarlyJoinPairReceipts.route5360 7),
    (EarlyJoinPairReceipts.route5360 8),
    (EarlyJoinPairReceipts.route5360 9),
    (EarlyJoinPairReceipts.route5360 10),
    (EarlyJoinPairReceipts.route5360 11),
    (EarlyJoinPairReceipts.route5360 12),
    (EarlyJoinPairReceipts.route5360 13),
    (EarlyJoinPairReceipts.route5360 14),
    (EarlyJoinPairReceipts.route5360 15),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5380 EarlyJoinPairReceipts.check5380 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5381 EarlyJoinPairReceipts.check5381 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5382 EarlyJoinPairReceipts.check5382 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5383 EarlyJoinPairReceipts.check5383 (by decide) (none),
    trivial⟩)
private theorem allAxes453:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨63,63,10,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route5384 0),
    (EarlyJoinPairReceipts.route5384 1),
    (EarlyJoinPairReceipts.route5384 2),
    (EarlyJoinPairReceipts.route5384 3),
    (EarlyJoinPairReceipts.route5384 4),
    (EarlyJoinPairReceipts.route5384 5),
    (EarlyJoinPairReceipts.route5384 6),
    (EarlyJoinPairReceipts.route5384 7),
    (EarlyJoinPairReceipts.route5384 8),
    (EarlyJoinPairReceipts.route5384 9),
    (EarlyJoinPairReceipts.route5384 10),
    (EarlyJoinPairReceipts.route5384 11),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5396 EarlyJoinPairReceipts.check5396 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5397 EarlyJoinPairReceipts.check5397 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5398 EarlyJoinPairReceipts.check5398 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5399 EarlyJoinPairReceipts.check5399 (by decide) (none),
    trivial⟩)
private def grade454 := EarlyJoinPairRoute.grade 62 allAxes421 allAxes453
private def grade455 := EarlyJoinPairRoute.grade 61 allAxes389 grade454
private def grade456 := EarlyJoinPairRoute.grade 60 allAxes357 grade455
private def grade457 := EarlyJoinPairRoute.grade 59 allAxes325 grade456
private def grade458 := EarlyJoinPairRoute.grade 58 allAxes293 grade457
private def grade459 := EarlyJoinPairRoute.grade 57 allAxes261 grade458
private def grade460 := EarlyJoinPairRoute.grade 56 allAxes229 grade459
private def grade461 := EarlyJoinPairRoute.grade 55 allAxes197 grade460
private def grade462 := EarlyJoinPairRoute.grade 54 allAxes165 grade461
private def grade463 := EarlyJoinPairRoute.grade 53 allAxes133 grade462
private def grade464 := EarlyJoinPairRoute.grade 52 allAxes101 grade463
private def grade465 := EarlyJoinPairRoute.grade 51 allAxes69 grade464
private def grade466 := EarlyJoinPairRoute.grade 50 allAxes37 grade465
theorem case156: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,15,some 15⟩:=EarlyJoinPairRoute.start _ grade466
private theorem allAxes500:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route2280 15),
    (EarlyJoinPairReceipts.route2280 16),
    (EarlyJoinPairReceipts.route2280 17),
    (EarlyJoinPairReceipts.route2280 18),
    (EarlyJoinPairReceipts.route2280 19),
    (EarlyJoinPairReceipts.route2300 0),
    (EarlyJoinPairReceipts.route2300 1),
    (EarlyJoinPairReceipts.route2300 2),
    (EarlyJoinPairReceipts.route2300 3),
    (EarlyJoinPairReceipts.route2300 4),
    (EarlyJoinPairReceipts.route2300 5),
    (EarlyJoinPairReceipts.route2300 6),
    (EarlyJoinPairReceipts.route2300 7),
    (EarlyJoinPairReceipts.route2300 8),
    (EarlyJoinPairReceipts.route2300 9),
    (EarlyJoinPairReceipts.route2300 10),
    (EarlyJoinPairReceipts.route2300 11),
    trivial⟩)
theorem case157: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes500
private theorem allAxes536:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route2260 17),
    (EarlyJoinPairReceipts.route2260 18),
    (EarlyJoinPairReceipts.route2260 19),
    (EarlyJoinPairReceipts.route2280 0),
    (EarlyJoinPairReceipts.route2280 1),
    (EarlyJoinPairReceipts.route2280 2),
    (EarlyJoinPairReceipts.route2280 3),
    (EarlyJoinPairReceipts.route2280 4),
    (EarlyJoinPairReceipts.route2280 5),
    (EarlyJoinPairReceipts.route2280 6),
    (EarlyJoinPairReceipts.route2280 7),
    (EarlyJoinPairReceipts.route2280 8),
    (EarlyJoinPairReceipts.route2280 9),
    (EarlyJoinPairReceipts.route2280 10),
    (EarlyJoinPairReceipts.route2280 11),
    (EarlyJoinPairReceipts.route2280 12),
    (EarlyJoinPairReceipts.route2280 13),
    (EarlyJoinPairReceipts.route2280 14),
    trivial⟩)
theorem case158: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes536
private theorem allAxes574:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route2240 18),
    (EarlyJoinPairReceipts.route2240 19),
    (EarlyJoinPairReceipts.route2260 0),
    (EarlyJoinPairReceipts.route2260 1),
    (EarlyJoinPairReceipts.route2260 2),
    (EarlyJoinPairReceipts.route2260 3),
    (EarlyJoinPairReceipts.route2260 4),
    (EarlyJoinPairReceipts.route2260 5),
    (EarlyJoinPairReceipts.route2260 6),
    (EarlyJoinPairReceipts.route2260 7),
    (EarlyJoinPairReceipts.route2260 8),
    (EarlyJoinPairReceipts.route2260 9),
    (EarlyJoinPairReceipts.route2260 10),
    (EarlyJoinPairReceipts.route2260 11),
    (EarlyJoinPairReceipts.route2260 12),
    (EarlyJoinPairReceipts.route2260 13),
    (EarlyJoinPairReceipts.route2260 14),
    (EarlyJoinPairReceipts.route2260 15),
    (EarlyJoinPairReceipts.route2260 16),
    trivial⟩)
theorem case159: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes574
end Research6969.EarlyJoinHardFit2At150
end Z6969Source2740

-- Source: Research6969.PairReceipts109
section Z6969Source2741
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2180 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,22,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1833]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1834]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1835]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩]
private theorem paid2180 : EarlyJoinStockPairs.checked rows2180 = true := by decide +kernel
theorem route2180 (i : Fin 20) : (rows2180.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2180 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2741

-- Source: Research6969.PairReceipts110
section Z6969Source2742
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2200 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩]
private theorem paid2200 : EarlyJoinStockPairs.checked rows2200 = true := by decide +kernel
theorem route2200 (i : Fin 20) : (rows2200.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2200 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2742

-- Source: Research6969.PairReceipts111
section Z6969Source2743
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2220 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩]
private theorem paid2220 : EarlyJoinStockPairs.checked rows2220 = true := by decide +kernel
theorem route2220 (i : Fin 20) : (rows2220.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2220 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2743
