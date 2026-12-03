import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes37
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b
set_option Elab.async false

-- merge9 module CP_EarlyJoinStockRoutes38
section Merged_CP_EarlyJoinStockRoutes38

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts311
section Z6969Source2840
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6220:EarlyJoinPairCell.Row:=⟨51,51,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6220:EarlyJoinThreeRule.check cell6220 (2:Fin 18)=true:=by decide +kernel
def cell6221:EarlyJoinPairCell.Row:=⟨51,51,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6221:EarlyJoinThreeRule.check cell6221 (2:Fin 18)=true:=by decide +kernel
private def rows6222 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨52,52,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩]
private theorem paid6222 : EarlyJoinStockPairs.checked rows6222 = true := by decide +kernel
theorem route6222 (i : Fin 12) : (rows6222.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6222 i

def cell6233:EarlyJoinPairCell.Row:=⟨52,52,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩
theorem check6233:EarlyJoinThreeRule.check cell6233 (2:Fin 18)=true:=by decide +kernel
def cell6234:EarlyJoinPairCell.Row:=⟨52,52,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6234:EarlyJoinThreeRule.check cell6234 (2:Fin 18)=true:=by decide +kernel
def cell6235:EarlyJoinPairCell.Row:=⟨52,52,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6235:EarlyJoinThreeRule.check cell6235 (2:Fin 18)=true:=by decide +kernel
def cell6236:EarlyJoinPairCell.Row:=⟨52,52,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6236:EarlyJoinThreeRule.check cell6236 (2:Fin 18)=true:=by decide +kernel
def cell6237:EarlyJoinPairCell.Row:=⟨52,52,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6237:EarlyJoinThreeRule.check cell6237 (2:Fin 18)=true:=by decide +kernel
def cell6238:EarlyJoinPairCell.Row:=⟨52,52,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6238:EarlyJoinThreeRule.check cell6238 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2840

-- Source: Research6969.PairReceipts312
section Z6969Source2841
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6240 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨53,53,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid6240 : EarlyJoinStockPairs.checked rows6240 = true := by decide +kernel
theorem route6240 (i : Fin 14) : (rows6240.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6240 i

def cell6250:EarlyJoinPairCell.Row:=⟨53,53,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩
theorem check6250:EarlyJoinThreeRule.check cell6250 (2:Fin 18)=true:=by decide +kernel
def cell6251:EarlyJoinPairCell.Row:=⟨53,53,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6251:EarlyJoinThreeRule.check cell6251 (2:Fin 18)=true:=by decide +kernel
def cell6252:EarlyJoinPairCell.Row:=⟨53,53,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6252:EarlyJoinThreeRule.check cell6252 (2:Fin 18)=true:=by decide +kernel
def cell6253:EarlyJoinPairCell.Row:=⟨53,53,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6253:EarlyJoinThreeRule.check cell6253 (2:Fin 18)=true:=by decide +kernel
def cell6254:EarlyJoinPairCell.Row:=⟨53,53,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6254:EarlyJoinThreeRule.check cell6254 (2:Fin 18)=true:=by decide +kernel
def cell6255:EarlyJoinPairCell.Row:=⟨53,53,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6255:EarlyJoinThreeRule.check cell6255 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2841

-- Source: Research6969.PairReceipts313
section Z6969Source2842
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6260 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨54,54,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩]
private theorem paid6260 : EarlyJoinStockPairs.checked rows6260 = true := by decide +kernel
theorem route6260 (i : Fin 14) : (rows6260.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6260 i

def cell6267:EarlyJoinPairCell.Row:=⟨54,54,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩
theorem check6267:EarlyJoinThreeRule.check cell6267 (2:Fin 18)=true:=by decide +kernel
def cell6268:EarlyJoinPairCell.Row:=⟨54,54,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6268:EarlyJoinThreeRule.check cell6268 (2:Fin 18)=true:=by decide +kernel
def cell6269:EarlyJoinPairCell.Row:=⟨54,54,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6269:EarlyJoinThreeRule.check cell6269 (2:Fin 18)=true:=by decide +kernel
def cell6270:EarlyJoinPairCell.Row:=⟨54,54,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6270:EarlyJoinThreeRule.check cell6270 (2:Fin 18)=true:=by decide +kernel
def cell6271:EarlyJoinPairCell.Row:=⟨54,54,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6271:EarlyJoinThreeRule.check cell6271 (2:Fin 18)=true:=by decide +kernel
def cell6272:EarlyJoinPairCell.Row:=⟨54,54,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6272:EarlyJoinThreeRule.check cell6272 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2842

-- Source: Research6969.PairReceipts314
section Z6969Source2843
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6280 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨55,55,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6280 : EarlyJoinStockPairs.checked rows6280 = true := by decide +kernel
theorem route6280 (i : Fin 14) : (rows6280.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6280 i

def cell6284:EarlyJoinPairCell.Row:=⟨55,55,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩
theorem check6284:EarlyJoinThreeRule.check cell6284 (2:Fin 18)=true:=by decide +kernel
def cell6285:EarlyJoinPairCell.Row:=⟨55,55,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6285:EarlyJoinThreeRule.check cell6285 (2:Fin 18)=true:=by decide +kernel
def cell6286:EarlyJoinPairCell.Row:=⟨55,55,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6286:EarlyJoinThreeRule.check cell6286 (2:Fin 18)=true:=by decide +kernel
def cell6287:EarlyJoinPairCell.Row:=⟨55,55,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6287:EarlyJoinThreeRule.check cell6287 (2:Fin 18)=true:=by decide +kernel
def cell6288:EarlyJoinPairCell.Row:=⟨55,55,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6288:EarlyJoinThreeRule.check cell6288 (2:Fin 18)=true:=by decide +kernel
def cell6289:EarlyJoinPairCell.Row:=⟨55,55,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6289:EarlyJoinThreeRule.check cell6289 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2843

-- Source: Research6969.PairReceipts315
section Z6969Source2844
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6300 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨56,56,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6300 : EarlyJoinStockPairs.checked rows6300 = true := by decide +kernel
theorem route6300 (i : Fin 14) : (rows6300.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6300 i

def cell6302:EarlyJoinPairCell.Row:=⟨56,56,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6302:EarlyJoinThreeRule.check cell6302 (2:Fin 18)=true:=by decide +kernel
def cell6303:EarlyJoinPairCell.Row:=⟨56,56,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6303:EarlyJoinThreeRule.check cell6303 (2:Fin 18)=true:=by decide +kernel
def cell6304:EarlyJoinPairCell.Row:=⟨56,56,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6304:EarlyJoinThreeRule.check cell6304 (2:Fin 18)=true:=by decide +kernel
def cell6305:EarlyJoinPairCell.Row:=⟨56,56,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6305:EarlyJoinThreeRule.check cell6305 (2:Fin 18)=true:=by decide +kernel
def cell6306:EarlyJoinPairCell.Row:=⟨56,56,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6306:EarlyJoinThreeRule.check cell6306 (2:Fin 18)=true:=by decide +kernel

def cell6319:EarlyJoinPairCell.Row:=⟨57,57,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6319:EarlyJoinThreeRule.check cell6319 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2844

-- Source: Research6969.PairReceipts316
section Z6969Source2845
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6320:EarlyJoinPairCell.Row:=⟨57,57,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6320:EarlyJoinThreeRule.check cell6320 (2:Fin 18)=true:=by decide +kernel
def cell6321:EarlyJoinPairCell.Row:=⟨57,57,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6321:EarlyJoinThreeRule.check cell6321 (2:Fin 18)=true:=by decide +kernel
def cell6322:EarlyJoinPairCell.Row:=⟨57,57,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6322:EarlyJoinThreeRule.check cell6322 (2:Fin 18)=true:=by decide +kernel
def cell6323:EarlyJoinPairCell.Row:=⟨57,57,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6323:EarlyJoinThreeRule.check cell6323 (2:Fin 18)=true:=by decide +kernel
private def rows6324 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨58,58,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6324 : EarlyJoinStockPairs.checked rows6324 = true := by decide +kernel
theorem route6324 (i : Fin 12) : (rows6324.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6324 i

def cell6336:EarlyJoinPairCell.Row:=⟨58,58,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6336:EarlyJoinThreeRule.check cell6336 (2:Fin 18)=true:=by decide +kernel
def cell6337:EarlyJoinPairCell.Row:=⟨58,58,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6337:EarlyJoinThreeRule.check cell6337 (2:Fin 18)=true:=by decide +kernel
def cell6338:EarlyJoinPairCell.Row:=⟨58,58,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6338:EarlyJoinThreeRule.check cell6338 (2:Fin 18)=true:=by decide +kernel
def cell6339:EarlyJoinPairCell.Row:=⟨58,58,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6339:EarlyJoinThreeRule.check cell6339 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2845

-- Source: Research6969.PairReceipts317
section Z6969Source2846
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6340:EarlyJoinPairCell.Row:=⟨58,58,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6340:EarlyJoinThreeRule.check cell6340 (2:Fin 18)=true:=by decide +kernel
private def rows6341 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨59,59,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6341 : EarlyJoinStockPairs.checked rows6341 = true := by decide +kernel
theorem route6341 (i : Fin 14) : (rows6341.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6341 i

def cell6353:EarlyJoinPairCell.Row:=⟨59,59,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6353:EarlyJoinThreeRule.check cell6353 (2:Fin 18)=true:=by decide +kernel
def cell6354:EarlyJoinPairCell.Row:=⟨59,59,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6354:EarlyJoinThreeRule.check cell6354 (2:Fin 18)=true:=by decide +kernel
def cell6355:EarlyJoinPairCell.Row:=⟨59,59,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6355:EarlyJoinThreeRule.check cell6355 (2:Fin 18)=true:=by decide +kernel
def cell6356:EarlyJoinPairCell.Row:=⟨59,59,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6356:EarlyJoinThreeRule.check cell6356 (2:Fin 18)=true:=by decide +kernel
def cell6357:EarlyJoinPairCell.Row:=⟨59,59,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6357:EarlyJoinThreeRule.check cell6357 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2846

-- Source: Research6969.PairReceipts318
section Z6969Source2847
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6360 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨60,60,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩]
private theorem paid6360 : EarlyJoinStockPairs.checked rows6360 = true := by decide +kernel
theorem route6360 (i : Fin 15) : (rows6360.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6360 i

def cell6370:EarlyJoinPairCell.Row:=⟨60,60,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6370:EarlyJoinThreeRule.check cell6370 (2:Fin 18)=true:=by decide +kernel
def cell6371:EarlyJoinPairCell.Row:=⟨60,60,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6371:EarlyJoinThreeRule.check cell6371 (2:Fin 18)=true:=by decide +kernel
def cell6372:EarlyJoinPairCell.Row:=⟨60,60,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6372:EarlyJoinThreeRule.check cell6372 (2:Fin 18)=true:=by decide +kernel
def cell6373:EarlyJoinPairCell.Row:=⟨60,60,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6373:EarlyJoinThreeRule.check cell6373 (2:Fin 18)=true:=by decide +kernel
def cell6374:EarlyJoinPairCell.Row:=⟨60,60,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6374:EarlyJoinThreeRule.check cell6374 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2847

-- Source: Research6969.PairReceipts319
section Z6969Source2848
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6380 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨61,61,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid6380 : EarlyJoinStockPairs.checked rows6380 = true := by decide +kernel
theorem route6380 (i : Fin 15) : (rows6380.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6380 i

def cell6387:EarlyJoinPairCell.Row:=⟨61,61,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6387:EarlyJoinThreeRule.check cell6387 (2:Fin 18)=true:=by decide +kernel
def cell6388:EarlyJoinPairCell.Row:=⟨61,61,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6388:EarlyJoinThreeRule.check cell6388 (2:Fin 18)=true:=by decide +kernel
def cell6389:EarlyJoinPairCell.Row:=⟨61,61,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6389:EarlyJoinThreeRule.check cell6389 (2:Fin 18)=true:=by decide +kernel
def cell6390:EarlyJoinPairCell.Row:=⟨61,61,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6390:EarlyJoinThreeRule.check cell6390 (2:Fin 18)=true:=by decide +kernel
def cell6391:EarlyJoinPairCell.Row:=⟨61,61,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6391:EarlyJoinThreeRule.check cell6391 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2848

-- Source: Research6969.PairReceipts320
section Z6969Source2849
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6400 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨62,62,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6400 : EarlyJoinStockPairs.checked rows6400 = true := by decide +kernel
theorem route6400 (i : Fin 15) : (rows6400.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6400 i

def cell6404:EarlyJoinPairCell.Row:=⟨62,62,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6404:EarlyJoinThreeRule.check cell6404 (2:Fin 18)=true:=by decide +kernel
def cell6405:EarlyJoinPairCell.Row:=⟨62,62,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6405:EarlyJoinThreeRule.check cell6405 (2:Fin 18)=true:=by decide +kernel
def cell6406:EarlyJoinPairCell.Row:=⟨62,62,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6406:EarlyJoinThreeRule.check cell6406 (2:Fin 18)=true:=by decide +kernel
def cell6407:EarlyJoinPairCell.Row:=⟨62,62,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6407:EarlyJoinThreeRule.check cell6407 (2:Fin 18)=true:=by decide +kernel
def cell6408:EarlyJoinPairCell.Row:=⟨62,62,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6408:EarlyJoinThreeRule.check cell6408 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2849

-- Source: Research6969.PairReceipts321
section Z6969Source2850
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6420 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨63,63,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6420 : EarlyJoinStockPairs.checked rows6420 = true := by decide +kernel
theorem route6420 (i : Fin 11) : (rows6420.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6420 i
def cell6421:EarlyJoinPairCell.Row:=⟨63,63,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6421:EarlyJoinThreeRule.check cell6421 (2:Fin 18)=true:=by decide +kernel
def cell6422:EarlyJoinPairCell.Row:=⟨63,63,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6422:EarlyJoinThreeRule.check cell6422 (2:Fin 18)=true:=by decide +kernel
def cell6423:EarlyJoinPairCell.Row:=⟨63,63,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6423:EarlyJoinThreeRule.check cell6423 (2:Fin 18)=true:=by decide +kernel
def cell6424:EarlyJoinPairCell.Row:=⟨63,63,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6424:EarlyJoinThreeRule.check cell6424 (2:Fin 18)=true:=by decide +kernel
def cell6425:EarlyJoinPairCell.Row:=⟨63,63,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6425:EarlyJoinThreeRule.check cell6425 (2:Fin 18)=true:=by decide +kernel

def cell6436:EarlyJoinPairCell.Row:=⟨50,50,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩
theorem check6436:EarlyJoinThreeRule.check cell6436 (2:Fin 18)=true:=by decide +kernel
def cell6437:EarlyJoinPairCell.Row:=⟨50,50,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check6437:EarlyJoinThreeRule.check cell6437 (2:Fin 18)=true:=by decide +kernel
def cell6438:EarlyJoinPairCell.Row:=⟨50,50,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6438:EarlyJoinThreeRule.check cell6438 (2:Fin 18)=true:=by decide +kernel
def cell6439:EarlyJoinPairCell.Row:=⟨50,50,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6439:EarlyJoinThreeRule.check cell6439 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2850

-- Source: Research6969.PairReceipts322
section Z6969Source2851
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6440:EarlyJoinPairCell.Row:=⟨50,50,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6440:EarlyJoinThreeRule.check cell6440 (2:Fin 18)=true:=by decide +kernel
def cell6441:EarlyJoinPairCell.Row:=⟨50,50,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6441:EarlyJoinThreeRule.check cell6441 (2:Fin 18)=true:=by decide +kernel
private def rows6442 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨51,51,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6442 : EarlyJoinStockPairs.checked rows6442 = true := by decide +kernel
theorem route6442 (i : Fin 13) : (rows6442.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6442 i

def cell6453:EarlyJoinPairCell.Row:=⟨51,51,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check6453:EarlyJoinThreeRule.check cell6453 (2:Fin 18)=true:=by decide +kernel
def cell6454:EarlyJoinPairCell.Row:=⟨51,51,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6454:EarlyJoinThreeRule.check cell6454 (2:Fin 18)=true:=by decide +kernel
def cell6455:EarlyJoinPairCell.Row:=⟨51,51,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6455:EarlyJoinThreeRule.check cell6455 (2:Fin 18)=true:=by decide +kernel
def cell6456:EarlyJoinPairCell.Row:=⟨51,51,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6456:EarlyJoinThreeRule.check cell6456 (2:Fin 18)=true:=by decide +kernel
def cell6457:EarlyJoinPairCell.Row:=⟨51,51,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6457:EarlyJoinThreeRule.check cell6457 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2851

end Merged_CP_EarlyJoinStockRoutes38

-- merge9 module CP_EarlyJoinStockRoutes39
section Merged_CP_EarlyJoinStockRoutes39

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts323
section Z6969Source2852
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6460 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨52,52,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6460 : EarlyJoinStockPairs.checked rows6460 = true := by decide +kernel
theorem route6460 (i : Fin 15) : (rows6460.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6460 i

def cell6469:EarlyJoinPairCell.Row:=⟨52,52,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check6469:EarlyJoinThreeRule.check cell6469 (2:Fin 18)=true:=by decide +kernel
def cell6470:EarlyJoinPairCell.Row:=⟨52,52,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6470:EarlyJoinThreeRule.check cell6470 (2:Fin 18)=true:=by decide +kernel
def cell6471:EarlyJoinPairCell.Row:=⟨52,52,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6471:EarlyJoinThreeRule.check cell6471 (2:Fin 18)=true:=by decide +kernel
def cell6472:EarlyJoinPairCell.Row:=⟨52,52,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6472:EarlyJoinThreeRule.check cell6472 (2:Fin 18)=true:=by decide +kernel
def cell6473:EarlyJoinPairCell.Row:=⟨52,52,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6473:EarlyJoinThreeRule.check cell6473 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2852

-- Source: Research6969.PairReceipts324
section Z6969Source2853
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨53,53,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6480 : EarlyJoinStockPairs.checked rows6480 = true := by decide +kernel
theorem route6480 (i : Fin 15) : (rows6480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6480 i

def cell6485:EarlyJoinPairCell.Row:=⟨53,53,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check6485:EarlyJoinThreeRule.check cell6485 (2:Fin 18)=true:=by decide +kernel
def cell6486:EarlyJoinPairCell.Row:=⟨53,53,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6486:EarlyJoinThreeRule.check cell6486 (2:Fin 18)=true:=by decide +kernel
def cell6487:EarlyJoinPairCell.Row:=⟨53,53,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6487:EarlyJoinThreeRule.check cell6487 (2:Fin 18)=true:=by decide +kernel
def cell6488:EarlyJoinPairCell.Row:=⟨53,53,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6488:EarlyJoinThreeRule.check cell6488 (2:Fin 18)=true:=by decide +kernel
def cell6489:EarlyJoinPairCell.Row:=⟨53,53,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6489:EarlyJoinThreeRule.check cell6489 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2853

-- Source: Research6969.PairReceipts325
section Z6969Source2854
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6500 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨54,54,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6500 : EarlyJoinStockPairs.checked rows6500 = true := by decide +kernel
theorem route6500 (i : Fin 12) : (rows6500.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6500 i
def cell6501:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check6501:EarlyJoinThreeRule.check cell6501 (2:Fin 18)=true:=by decide +kernel
def cell6502:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6502:EarlyJoinThreeRule.check cell6502 (2:Fin 18)=true:=by decide +kernel
def cell6503:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6503:EarlyJoinThreeRule.check cell6503 (2:Fin 18)=true:=by decide +kernel
def cell6504:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6504:EarlyJoinThreeRule.check cell6504 (2:Fin 18)=true:=by decide +kernel
def cell6505:EarlyJoinPairCell.Row:=⟨54,54,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6505:EarlyJoinThreeRule.check cell6505 (2:Fin 18)=true:=by decide +kernel

def cell6517:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩
theorem check6517:EarlyJoinThreeRule.check cell6517 (2:Fin 18)=true:=by decide +kernel
def cell6518:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6518:EarlyJoinThreeRule.check cell6518 (2:Fin 18)=true:=by decide +kernel
def cell6519:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6519:EarlyJoinThreeRule.check cell6519 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2854

-- Source: Research6969.PairReceipts326
section Z6969Source2855
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6520:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6520:EarlyJoinThreeRule.check cell6520 (2:Fin 18)=true:=by decide +kernel
def cell6521:EarlyJoinPairCell.Row:=⟨55,55,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6521:EarlyJoinThreeRule.check cell6521 (2:Fin 18)=true:=by decide +kernel
private def rows6522 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨56,56,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6522 : EarlyJoinStockPairs.checked rows6522 = true := by decide +kernel
theorem route6522 (i : Fin 14) : (rows6522.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6522 i

def cell6534:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6534:EarlyJoinThreeRule.check cell6534 (2:Fin 18)=true:=by decide +kernel
def cell6535:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6535:EarlyJoinThreeRule.check cell6535 (2:Fin 18)=true:=by decide +kernel
def cell6536:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6536:EarlyJoinThreeRule.check cell6536 (2:Fin 18)=true:=by decide +kernel
def cell6537:EarlyJoinPairCell.Row:=⟨56,56,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6537:EarlyJoinThreeRule.check cell6537 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2855

-- Source: Research6969.PairReceipts327
section Z6969Source2856
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6540 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨57,57,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6540 : EarlyJoinStockPairs.checked rows6540 = true := by decide +kernel
theorem route6540 (i : Fin 16) : (rows6540.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6540 i

def cell6550:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6550:EarlyJoinThreeRule.check cell6550 (2:Fin 18)=true:=by decide +kernel
def cell6551:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6551:EarlyJoinThreeRule.check cell6551 (2:Fin 18)=true:=by decide +kernel
def cell6552:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6552:EarlyJoinThreeRule.check cell6552 (2:Fin 18)=true:=by decide +kernel
def cell6553:EarlyJoinPairCell.Row:=⟨57,57,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6553:EarlyJoinThreeRule.check cell6553 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2856

-- Source: Research6969.PairReceipts328
section Z6969Source2857
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6560 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨58,58,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6560 : EarlyJoinStockPairs.checked rows6560 = true := by decide +kernel
theorem route6560 (i : Fin 16) : (rows6560.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6560 i

def cell6566:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6566:EarlyJoinThreeRule.check cell6566 (2:Fin 18)=true:=by decide +kernel
def cell6567:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6567:EarlyJoinThreeRule.check cell6567 (2:Fin 18)=true:=by decide +kernel
def cell6568:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6568:EarlyJoinThreeRule.check cell6568 (2:Fin 18)=true:=by decide +kernel
def cell6569:EarlyJoinPairCell.Row:=⟨58,58,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6569:EarlyJoinThreeRule.check cell6569 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2857

-- Source: Research6969.PairReceipts329
section Z6969Source2858
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6580 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨59,59,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6580 : EarlyJoinStockPairs.checked rows6580 = true := by decide +kernel
theorem route6580 (i : Fin 14) : (rows6580.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6580 i

def cell6582:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6582:EarlyJoinThreeRule.check cell6582 (2:Fin 18)=true:=by decide +kernel
def cell6583:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6583:EarlyJoinThreeRule.check cell6583 (2:Fin 18)=true:=by decide +kernel
def cell6584:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6584:EarlyJoinThreeRule.check cell6584 (2:Fin 18)=true:=by decide +kernel
def cell6585:EarlyJoinPairCell.Row:=⟨59,59,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6585:EarlyJoinThreeRule.check cell6585 (2:Fin 18)=true:=by decide +kernel

def cell6598:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6598:EarlyJoinThreeRule.check cell6598 (2:Fin 18)=true:=by decide +kernel
def cell6599:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6599:EarlyJoinThreeRule.check cell6599 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2858

-- Source: Research6969.PairReceipts330
section Z6969Source2859
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6600:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6600:EarlyJoinThreeRule.check cell6600 (2:Fin 18)=true:=by decide +kernel
def cell6601:EarlyJoinPairCell.Row:=⟨60,60,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6601:EarlyJoinThreeRule.check cell6601 (2:Fin 18)=true:=by decide +kernel
private def rows6602 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨61,61,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6602 : EarlyJoinStockPairs.checked rows6602 = true := by decide +kernel
theorem route6602 (i : Fin 14) : (rows6602.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6602 i

def cell6614:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6614:EarlyJoinThreeRule.check cell6614 (2:Fin 18)=true:=by decide +kernel
def cell6615:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6615:EarlyJoinThreeRule.check cell6615 (2:Fin 18)=true:=by decide +kernel
def cell6616:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6616:EarlyJoinThreeRule.check cell6616 (2:Fin 18)=true:=by decide +kernel
def cell6617:EarlyJoinPairCell.Row:=⟨61,61,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6617:EarlyJoinThreeRule.check cell6617 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2859

-- Source: Research6969.PairReceipts331
section Z6969Source2860
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6620 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨62,62,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6620 : EarlyJoinStockPairs.checked rows6620 = true := by decide +kernel
theorem route6620 (i : Fin 16) : (rows6620.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6620 i

def cell6630:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩
theorem check6630:EarlyJoinThreeRule.check cell6630 (2:Fin 18)=true:=by decide +kernel
def cell6631:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩
theorem check6631:EarlyJoinThreeRule.check cell6631 (2:Fin 18)=true:=by decide +kernel
def cell6632:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩
theorem check6632:EarlyJoinThreeRule.check cell6632 (2:Fin 18)=true:=by decide +kernel
def cell6633:EarlyJoinPairCell.Row:=⟨62,62,10,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩
theorem check6633:EarlyJoinThreeRule.check cell6633 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2860

-- Source: Research6969.PairReceipts161
section Z6969Source2862
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3220 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,36,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1068],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,35,some 35,0,none,385979,[EarlyJoinMeasuredChoices.test1055],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,34,some 34,0,none,385979,[EarlyJoinMeasuredChoices.test1042],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 33,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,31,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test1005],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,30,some 30,0,none,385979,[EarlyJoinMeasuredChoices.test990],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 29,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,28,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test966],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,27,some 27,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,26,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test939],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,0,some 0,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,1,some 1,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,2,some 2,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,3,some 3,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,4,some 4,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,5,some 5,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,6,some 6,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,7,some 7,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,8,some 8,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,9,some 9,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid3220 : EarlyJoinStockPairs.checked rows3220 = true := by decide +kernel
theorem route3220 (i : Fin 20) : (rows3220.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3220 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2862

-- Source: Research6969.EarlyJoinHardFit3At150
section Z6969Source2863
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At150
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes51:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,25,some 25⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 25 ⟨
    (EarlyJoinPairReceipts.route3220 10),
    (EarlyJoinPairReceipts.route3220 11),
    (EarlyJoinPairReceipts.route3220 12),
    (EarlyJoinPairReceipts.route3220 13),
    (EarlyJoinPairReceipts.route3220 14),
    (EarlyJoinPairReceipts.route3220 15),
    (EarlyJoinPairReceipts.route3220 16),
    (EarlyJoinPairReceipts.route3220 17),
    (EarlyJoinPairReceipts.route3220 18),
    (EarlyJoinPairReceipts.route3220 19),
    (EarlyJoinPairReceipts.route3240 0),
    (EarlyJoinPairReceipts.route3240 1),
    (EarlyJoinPairReceipts.route3240 2),
    (EarlyJoinPairReceipts.route3240 3),
    (EarlyJoinPairReceipts.route3240 4),
    (EarlyJoinPairReceipts.route3240 5),
    (EarlyJoinPairReceipts.route3240 6),
    (EarlyJoinPairReceipts.route3240 7),
    (EarlyJoinPairReceipts.route3240 8),
    (EarlyJoinPairReceipts.route3240 9),
    (EarlyJoinPairReceipts.route3240 10),
    (EarlyJoinPairReceipts.route3240 11),
    (EarlyJoinPairReceipts.route3240 12),
    (EarlyJoinPairReceipts.route3240 13),
    (EarlyJoinPairReceipts.route3240 14),
    (EarlyJoinPairReceipts.route3240 15),
    trivial⟩)
theorem case150: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,25,some 25⟩:=EarlyJoinPairRoute.start _ allAxes51
private def leaf52 := (EarlyJoinPairReceipts.route3220 9)
theorem case151: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,26,some 26⟩:=EarlyJoinPairRoute.start _ leaf52
private def leaf53 := (EarlyJoinPairReceipts.route3220 8)
theorem case152: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,27,some 27⟩:=EarlyJoinPairRoute.start _ leaf53
private def leaf54 := (EarlyJoinPairReceipts.route3220 7)
theorem case153: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,28,some 28⟩:=EarlyJoinPairRoute.start _ leaf54
private def leaf55 := (EarlyJoinPairReceipts.route3220 6)
theorem case154: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,29,some 29⟩:=EarlyJoinPairRoute.start _ leaf55
private def leaf56 := (EarlyJoinPairReceipts.route3220 5)
theorem case155: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,30,some 30⟩:=EarlyJoinPairRoute.start _ leaf56
private def leaf57 := (EarlyJoinPairReceipts.route3220 4)
theorem case156: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf57
private def leaf58 := (EarlyJoinPairReceipts.route3220 3)
theorem case157: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,33,some 33⟩:=EarlyJoinPairRoute.start _ leaf58
private def leaf59 := (EarlyJoinPairReceipts.route3220 2)
theorem case158: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,34,some 34⟩:=EarlyJoinPairRoute.start _ leaf59
private def leaf60 := (EarlyJoinPairReceipts.route3220 1)
theorem case159: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,35,some 35⟩:=EarlyJoinPairRoute.start _ leaf60
end Research6969.EarlyJoinHardFit3At150
end Z6969Source2863

-- Source: Research6969.PairReceipts158
section Z6969Source2864
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3160 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,39,some 39,19,some 19,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,20,some 20,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,21,some 21,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,22,some 22,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,23,some 23,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,24,some 24,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,25,some 25,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,26,some 26,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,27,some 27,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,28,some 28,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,29,some 29,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,30,some 30,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩,2,markedAxisIntersection⟩]
private theorem paid3160 : EarlyJoinStockPairs.checked rows3160 = true := by decide +kernel
theorem route3160 (i : Fin 12) : (rows3160.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3160 i

def cell3172:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,31,some 31,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1852]⟩
theorem check3172:(cell3172.cap (2:Fin 18)).grade<cell3172.lowerGrade-cell3172.off:=by decide +kernel
def cell3173:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,32,some 32,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1853]⟩
theorem check3173:(cell3173.cap (2:Fin 18)).grade<cell3173.lowerGrade-cell3173.off:=by decide +kernel
def cell3174:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,33,some 33,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1854]⟩
theorem check3174:(cell3174.cap (2:Fin 18)).grade<cell3174.lowerGrade-cell3174.off:=by decide +kernel
def cell3175:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,34,some 34,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check3175:(cell3175.cap (2:Fin 18)).grade<cell3175.lowerGrade-cell3175.off:=by decide +kernel
def cell3176:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,35,some 35,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check3176:(cell3176.cap (2:Fin 18)).grade<cell3176.lowerGrade-cell3176.off:=by decide +kernel
def cell3177:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,36,some 36,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check3177:(cell3177.cap (2:Fin 18)).grade<cell3177.lowerGrade-cell3177.off:=by decide +kernel
def cell3178:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,37,some 37,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check3178:(cell3178.cap (2:Fin 18)).grade<cell3178.lowerGrade-cell3178.off:=by decide +kernel
def cell3179:EarlyJoinPairCell.Row:=⟨50,63,10,3,39,some 39,38,some 38,385979,[EarlyJoinMeasuredChoices.test1105],[EarlyJoinAxisChoices.test1859]⟩
theorem check3179:(cell3179.cap (2:Fin 18)).grade<cell3179.lowerGrade-cell3179.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2864

end Merged_CP_EarlyJoinStockRoutes39
