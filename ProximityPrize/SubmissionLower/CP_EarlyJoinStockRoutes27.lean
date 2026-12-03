import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes26
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts095
section Z6969Source2708
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1900 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid1900 : EarlyJoinStockPairs.checked rows1900 = true := by decide +kernel
theorem route1900 (i : Fin 20) : (rows1900.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1900 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2708

-- Source: Research6969.PairReceipts096
section Z6969Source2709
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1920 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1920 : EarlyJoinStockPairs.checked rows1920 = true := by decide +kernel
theorem route1920 (i : Fin 20) : (rows1920.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1920 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2709

-- Source: Research6969.PairReceipts097
section Z6969Source2710
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1940 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1940 : EarlyJoinStockPairs.checked rows1940 = true := by decide +kernel
theorem route1940 (i : Fin 20) : (rows1940.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1940 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2710

-- Source: Research6969.PairReceipts098
section Z6969Source2711
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1960 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid1960 : EarlyJoinStockPairs.checked rows1960 = true := by decide +kernel
theorem route1960 (i : Fin 20) : (rows1960.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1960 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2711

-- Source: Research6969.PairReceipts099
section Z6969Source2712
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1980 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1980 : EarlyJoinStockPairs.checked rows1980 = true := by decide +kernel
theorem route1980 (i : Fin 20) : (rows1980.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1980 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2712

-- Source: Research6969.PairReceipts100
section Z6969Source2713
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2000 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid2000 : EarlyJoinStockPairs.checked rows2000 = true := by decide +kernel
theorem route2000 (i : Fin 20) : (rows2000.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2000 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2713

-- Source: Research6969.EarlyJoinHardFit2At110
section Z6969Source2714
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At110
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route2020 4)
theorem case110: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route2020 3)
theorem case111: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ leaf1
private theorem allAxes33:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route2000 7),
    (EarlyJoinPairReceipts.route2000 8),
    (EarlyJoinPairReceipts.route2000 9),
    (EarlyJoinPairReceipts.route2000 10),
    (EarlyJoinPairReceipts.route2000 11),
    (EarlyJoinPairReceipts.route2000 12),
    (EarlyJoinPairReceipts.route2000 13),
    (EarlyJoinPairReceipts.route2000 14),
    (EarlyJoinPairReceipts.route2000 15),
    (EarlyJoinPairReceipts.route2000 16),
    (EarlyJoinPairReceipts.route2000 17),
    (EarlyJoinPairReceipts.route2000 18),
    (EarlyJoinPairReceipts.route2000 19),
    (EarlyJoinPairReceipts.route2020 0),
    (EarlyJoinPairReceipts.route2020 1),
    (EarlyJoinPairReceipts.route2020 2),
    trivial⟩)
theorem case112: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes33
private theorem allAxes67:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route1980 10),
    (EarlyJoinPairReceipts.route1980 11),
    (EarlyJoinPairReceipts.route1980 12),
    (EarlyJoinPairReceipts.route1980 13),
    (EarlyJoinPairReceipts.route1980 14),
    (EarlyJoinPairReceipts.route1980 15),
    (EarlyJoinPairReceipts.route1980 16),
    (EarlyJoinPairReceipts.route1980 17),
    (EarlyJoinPairReceipts.route1980 18),
    (EarlyJoinPairReceipts.route1980 19),
    (EarlyJoinPairReceipts.route2000 0),
    (EarlyJoinPairReceipts.route2000 1),
    (EarlyJoinPairReceipts.route2000 2),
    (EarlyJoinPairReceipts.route2000 3),
    (EarlyJoinPairReceipts.route2000 4),
    (EarlyJoinPairReceipts.route2000 5),
    (EarlyJoinPairReceipts.route2000 6),
    trivial⟩)
theorem case113: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes67
private theorem allAxes103:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route1960 12),
    (EarlyJoinPairReceipts.route1960 13),
    (EarlyJoinPairReceipts.route1960 14),
    (EarlyJoinPairReceipts.route1960 15),
    (EarlyJoinPairReceipts.route1960 16),
    (EarlyJoinPairReceipts.route1960 17),
    (EarlyJoinPairReceipts.route1960 18),
    (EarlyJoinPairReceipts.route1960 19),
    (EarlyJoinPairReceipts.route1980 0),
    (EarlyJoinPairReceipts.route1980 1),
    (EarlyJoinPairReceipts.route1980 2),
    (EarlyJoinPairReceipts.route1980 3),
    (EarlyJoinPairReceipts.route1980 4),
    (EarlyJoinPairReceipts.route1980 5),
    (EarlyJoinPairReceipts.route1980 6),
    (EarlyJoinPairReceipts.route1980 7),
    (EarlyJoinPairReceipts.route1980 8),
    (EarlyJoinPairReceipts.route1980 9),
    trivial⟩)
theorem case114: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes103
private theorem allAxes141:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route1940 13),
    (EarlyJoinPairReceipts.route1940 14),
    (EarlyJoinPairReceipts.route1940 15),
    (EarlyJoinPairReceipts.route1940 16),
    (EarlyJoinPairReceipts.route1940 17),
    (EarlyJoinPairReceipts.route1940 18),
    (EarlyJoinPairReceipts.route1940 19),
    (EarlyJoinPairReceipts.route1960 0),
    (EarlyJoinPairReceipts.route1960 1),
    (EarlyJoinPairReceipts.route1960 2),
    (EarlyJoinPairReceipts.route1960 3),
    (EarlyJoinPairReceipts.route1960 4),
    (EarlyJoinPairReceipts.route1960 5),
    (EarlyJoinPairReceipts.route1960 6),
    (EarlyJoinPairReceipts.route1960 7),
    (EarlyJoinPairReceipts.route1960 8),
    (EarlyJoinPairReceipts.route1960 9),
    (EarlyJoinPairReceipts.route1960 10),
    (EarlyJoinPairReceipts.route1960 11),
    trivial⟩)
theorem case115: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes141
private theorem allAxes181:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route1920 13),
    (EarlyJoinPairReceipts.route1920 14),
    (EarlyJoinPairReceipts.route1920 15),
    (EarlyJoinPairReceipts.route1920 16),
    (EarlyJoinPairReceipts.route1920 17),
    (EarlyJoinPairReceipts.route1920 18),
    (EarlyJoinPairReceipts.route1920 19),
    (EarlyJoinPairReceipts.route1940 0),
    (EarlyJoinPairReceipts.route1940 1),
    (EarlyJoinPairReceipts.route1940 2),
    (EarlyJoinPairReceipts.route1940 3),
    (EarlyJoinPairReceipts.route1940 4),
    (EarlyJoinPairReceipts.route1940 5),
    (EarlyJoinPairReceipts.route1940 6),
    (EarlyJoinPairReceipts.route1940 7),
    (EarlyJoinPairReceipts.route1940 8),
    (EarlyJoinPairReceipts.route1940 9),
    (EarlyJoinPairReceipts.route1940 10),
    (EarlyJoinPairReceipts.route1940 11),
    (EarlyJoinPairReceipts.route1940 12),
    trivial⟩)
theorem case116: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes181
private theorem allAxes223:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route1900 12),
    (EarlyJoinPairReceipts.route1900 13),
    (EarlyJoinPairReceipts.route1900 14),
    (EarlyJoinPairReceipts.route1900 15),
    (EarlyJoinPairReceipts.route1900 16),
    (EarlyJoinPairReceipts.route1900 17),
    (EarlyJoinPairReceipts.route1900 18),
    (EarlyJoinPairReceipts.route1900 19),
    (EarlyJoinPairReceipts.route1920 0),
    (EarlyJoinPairReceipts.route1920 1),
    (EarlyJoinPairReceipts.route1920 2),
    (EarlyJoinPairReceipts.route1920 3),
    (EarlyJoinPairReceipts.route1920 4),
    (EarlyJoinPairReceipts.route1920 5),
    (EarlyJoinPairReceipts.route1920 6),
    (EarlyJoinPairReceipts.route1920 7),
    (EarlyJoinPairReceipts.route1920 8),
    (EarlyJoinPairReceipts.route1920 9),
    (EarlyJoinPairReceipts.route1920 10),
    (EarlyJoinPairReceipts.route1920 11),
    (EarlyJoinPairReceipts.route1920 12),
    trivial⟩)
theorem case117: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes223
private theorem allAxes267:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,21,some 21⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinPairReceipts.route1880 10),
    (EarlyJoinPairReceipts.route1880 11),
    (EarlyJoinPairReceipts.route1880 12),
    (EarlyJoinPairReceipts.route1880 13),
    (EarlyJoinPairReceipts.route1880 14),
    (EarlyJoinPairReceipts.route1880 15),
    (EarlyJoinPairReceipts.route1880 16),
    (EarlyJoinPairReceipts.route1880 17),
    (EarlyJoinPairReceipts.route1880 18),
    (EarlyJoinPairReceipts.route1880 19),
    (EarlyJoinPairReceipts.route1900 0),
    (EarlyJoinPairReceipts.route1900 1),
    (EarlyJoinPairReceipts.route1900 2),
    (EarlyJoinPairReceipts.route1900 3),
    (EarlyJoinPairReceipts.route1900 4),
    (EarlyJoinPairReceipts.route1900 5),
    (EarlyJoinPairReceipts.route1900 6),
    (EarlyJoinPairReceipts.route1900 7),
    (EarlyJoinPairReceipts.route1900 8),
    (EarlyJoinPairReceipts.route1900 9),
    (EarlyJoinPairReceipts.route1900 10),
    (EarlyJoinPairReceipts.route1900 11),
    trivial⟩)
theorem case118: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,21,some 21⟩:=EarlyJoinPairRoute.start _ allAxes267
private theorem allAxes313:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,22,some 22⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinPairReceipts.route1860 7),
    (EarlyJoinPairReceipts.route1860 8),
    (EarlyJoinPairReceipts.route1860 9),
    (EarlyJoinPairReceipts.route1860 10),
    (EarlyJoinPairReceipts.route1860 11),
    (EarlyJoinPairReceipts.route1860 12),
    (EarlyJoinPairReceipts.route1860 13),
    (EarlyJoinPairReceipts.route1860 14),
    (EarlyJoinPairReceipts.route1860 15),
    (EarlyJoinPairReceipts.route1860 16),
    (EarlyJoinPairReceipts.route1860 17),
    (EarlyJoinPairReceipts.route1860 18),
    (EarlyJoinPairReceipts.route1860 19),
    (EarlyJoinPairReceipts.route1880 0),
    (EarlyJoinPairReceipts.route1880 1),
    (EarlyJoinPairReceipts.route1880 2),
    (EarlyJoinPairReceipts.route1880 3),
    (EarlyJoinPairReceipts.route1880 4),
    (EarlyJoinPairReceipts.route1880 5),
    (EarlyJoinPairReceipts.route1880 6),
    (EarlyJoinPairReceipts.route1880 7),
    (EarlyJoinPairReceipts.route1880 8),
    (EarlyJoinPairReceipts.route1880 9),
    trivial⟩)
theorem case119: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,22,some 22⟩:=EarlyJoinPairRoute.start _ allAxes313
end Research6969.EarlyJoinHardFit2At110
end Z6969Source2714

-- Source: Research6969.EarlyJoinHardFit2At120
section Z6969Source2715
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At120
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1860 6)
theorem case120: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,23,some 23⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1860 5)
theorem case121: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,24,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1860 4)
theorem case122: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,25,some 25⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1860 3)
theorem case123: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,26,some 26⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1860 2)
theorem case124: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1860 1)
theorem case125: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,29,some 30⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1860 0)
theorem case126: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1846 13)
theorem case127: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,33,some 34⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1846 12)
theorem case128: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,35,some 36⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1846 11)
theorem case129: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,37,some 38⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit2At120
end Z6969Source2715

-- Source: Research6969.PairReceipts107
section Z6969Source2716
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2140:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,51,some 51,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check2140:(cell2140.cap (1:Fin 18)).grade<cell2140.lowerGrade-cell2140.off:=by decide +kernel
def cell2141:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,52,some 52,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check2141:(cell2141.cap (1:Fin 18)).grade<cell2141.lowerGrade-cell2141.off:=by decide +kernel
def cell2142:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,53,some 53,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check2142:(cell2142.cap (1:Fin 18)).grade<cell2142.lowerGrade-cell2142.off:=by decide +kernel
def cell2143:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,54,some 54,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check2143:(cell2143.cap (1:Fin 18)).grade<cell2143.lowerGrade-cell2143.off:=by decide +kernel
def cell2144:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,55,some 55,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check2144:(cell2144.cap (1:Fin 18)).grade<cell2144.lowerGrade-cell2144.off:=by decide +kernel
def cell2145:EarlyJoinPairCell.Row:=⟨50,63,10,2,56,some 56,56,some 56,257319,[EarlyJoinMeasuredChoices.test77],[EarlyJoinAxisChoices.test1819]⟩
theorem check2145:(cell2145.cap (1:Fin 18)).grade<cell2145.lowerGrade-cell2145.off:=by decide +kernel
private def rows2146 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,55,some 55,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test74],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,53,some 54,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,1,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test114],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,1,⟨(.node 8040722489174878),.intersection,.impossible,291368⟩⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,291368,[EarlyJoinMeasuredChoices.test125],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,1,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,1,surfaceWhole⟩]
private theorem paid2146 : EarlyJoinStockPairs.checked rows2146 = true := by decide +kernel
theorem route2146 (i : Fin 14) : (rows2146.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2146 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2716

-- Source: Research6969.PairReceipts108
section Z6969Source2717
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2160 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,4,some 8,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,39,some 39,0,none,385979,[EarlyJoinMeasuredChoices.test1105],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,37,some 37,0,none,385979,[EarlyJoinMeasuredChoices.test1080],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,38,some 38,0,none,385979,[EarlyJoinMeasuredChoices.test1093],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,35,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1055],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,33,some 34,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,31,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test1005],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,29,some 30,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,26,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test939],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,25,some 25,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,24,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,23,some 23,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid2160 : EarlyJoinStockPairs.checked rows2160 = true := by decide +kernel
theorem route2160 (i : Fin 21) : (rows2160.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2160 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2717

-- Source: Research6969.EarlyJoinHardFit2At130
section Z6969Source2718
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At130
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1846 10)
theorem case130: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,39,some 40⟩:=EarlyJoinPairRoute.start _ leaf0
private theorem leaf1:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,41,some 44⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5175 EarlyJoinPairReceipts.check5175 (by decide) (none)
theorem case131: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,41,some 44⟩:=EarlyJoinPairRoute.start _ leaf1
private theorem leaf2:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,45,some 48⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5174 EarlyJoinPairReceipts.check5174 (by decide) (none)
theorem case132: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,45,some 48⟩:=EarlyJoinPairRoute.start _ leaf2
private theorem leaf3:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,49,some 64⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5173 EarlyJoinPairReceipts.check5173 (by decide) (none)
theorem case133: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf3
private theorem leaf4:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,65,some 96⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5172 EarlyJoinPairReceipts.check5172 (by decide) (none)
theorem case134: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route2160 0)
theorem case135: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route2146 13)
theorem case136: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route2146 12)
theorem case137: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route2146 11)
theorem case138: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route2146 10)
theorem case139: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit2At130
end Z6969Source2718

-- Source: Research6969.PairReceipts102
section Z6969Source2719
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2040 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1774]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1775]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1776]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1777]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1778]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1779]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1780]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1781]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1782]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1783]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,21,some 21,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,22,some 22,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,23,some 23,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,24,some 24,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1787]⟩,1,markedAxisWhole⟩]
private theorem paid2040 : EarlyJoinStockPairs.checked rows2040 = true := by decide +kernel
theorem route2040 (i : Fin 16) : (rows2040.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2040 i

def cell2056:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,25,some 25,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788]⟩
theorem check2056:(cell2056.cap (1:Fin 18)).grade<cell2056.lowerGrade-cell2056.off:=by decide +kernel
def cell2057:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,26,some 26,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check2057:(cell2057.cap (1:Fin 18)).grade<cell2057.lowerGrade-cell2057.off:=by decide +kernel
def cell2058:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,27,some 27,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check2058:(cell2058.cap (1:Fin 18)).grade<cell2058.lowerGrade-cell2058.off:=by decide +kernel
def cell2059:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,28,some 28,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791]⟩
theorem check2059:(cell2059.cap (1:Fin 18)).grade<cell2059.lowerGrade-cell2059.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2719
