import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes30
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts121
section Z6969Source2756
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2420 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,21,some 24,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,22,some 22,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,23,some 23,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,24,some 24,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩]
private theorem paid2420 : EarlyJoinStockPairs.checked rows2420 = true := by decide +kernel
theorem route2420 (i : Fin 20) : (rows2420.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2420 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2756

-- Source: Research6969.PairReceipts122
section Z6969Source2757
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2440 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,19,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩]
private theorem paid2440 : EarlyJoinStockPairs.checked rows2440 = true := by decide +kernel
theorem route2440 (i : Fin 20) : (rows2440.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2440 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2757

-- Source: Research6969.PairReceipts123
section Z6969Source2758
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2460 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩]
private theorem paid2460 : EarlyJoinStockPairs.checked rows2460 = true := by decide +kernel
theorem route2460 (i : Fin 20) : (rows2460.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2460 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2758

-- Source: Research6969.PairReceipts124
section Z6969Source2759
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩]
private theorem paid2480 : EarlyJoinStockPairs.checked rows2480 = true := by decide +kernel
theorem route2480 (i : Fin 20) : (rows2480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2480 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2759

-- Source: Research6969.PairReceipts125
section Z6969Source2760
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2500 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩]
private theorem paid2500 : EarlyJoinStockPairs.checked rows2500 = true := by decide +kernel
theorem route2500 (i : Fin 20) : (rows2500.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2500 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2760

-- Source: Research6969.PairReceipts126
section Z6969Source2761
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2520 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,2,⟨(.node 10116328902306902),.intersection,.impossible,303779⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,303779,[EarlyJoinMeasuredChoices.test172],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,23,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test29],[]⟩,2,⟨(.node 12208611400043231),.intersection,.impossible,305579⟩⟩,
  ⟨⟨28,32,9,2,23,some 24,0,none,305579,[EarlyJoinMeasuredChoices.test900299],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257319,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,22,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test882],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 21,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid2520 : EarlyJoinStockPairs.checked rows2520 = true := by decide +kernel
theorem route2520 (i : Fin 20) : (rows2520.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2520 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2761

-- Source: Research6969.EarlyJoinHardFit3At020
section Z6969Source2762
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route2380 15)
theorem case20: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route2520 3)
theorem case21: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route2520 2)
theorem case22: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route2520 1)
theorem case23: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf3
private theorem allAxes35:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route2500 5),
    (EarlyJoinPairReceipts.route2500 6),
    (EarlyJoinPairReceipts.route2500 7),
    (EarlyJoinPairReceipts.route2500 8),
    (EarlyJoinPairReceipts.route2500 9),
    (EarlyJoinPairReceipts.route2500 10),
    (EarlyJoinPairReceipts.route2500 11),
    (EarlyJoinPairReceipts.route2500 12),
    (EarlyJoinPairReceipts.route2500 13),
    (EarlyJoinPairReceipts.route2500 14),
    (EarlyJoinPairReceipts.route2500 15),
    (EarlyJoinPairReceipts.route2500 16),
    (EarlyJoinPairReceipts.route2500 17),
    (EarlyJoinPairReceipts.route2500 18),
    (EarlyJoinPairReceipts.route2500 19),
    (EarlyJoinPairReceipts.route2520 0),
    trivial⟩)
theorem case24: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes35
private theorem allAxes69:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route2480 8),
    (EarlyJoinPairReceipts.route2480 9),
    (EarlyJoinPairReceipts.route2480 10),
    (EarlyJoinPairReceipts.route2480 11),
    (EarlyJoinPairReceipts.route2480 12),
    (EarlyJoinPairReceipts.route2480 13),
    (EarlyJoinPairReceipts.route2480 14),
    (EarlyJoinPairReceipts.route2480 15),
    (EarlyJoinPairReceipts.route2480 16),
    (EarlyJoinPairReceipts.route2480 17),
    (EarlyJoinPairReceipts.route2480 18),
    (EarlyJoinPairReceipts.route2480 19),
    (EarlyJoinPairReceipts.route2500 0),
    (EarlyJoinPairReceipts.route2500 1),
    (EarlyJoinPairReceipts.route2500 2),
    (EarlyJoinPairReceipts.route2500 3),
    (EarlyJoinPairReceipts.route2500 4),
    trivial⟩)
theorem case25: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes69
private theorem allAxes105:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route2460 10),
    (EarlyJoinPairReceipts.route2460 11),
    (EarlyJoinPairReceipts.route2460 12),
    (EarlyJoinPairReceipts.route2460 13),
    (EarlyJoinPairReceipts.route2460 14),
    (EarlyJoinPairReceipts.route2460 15),
    (EarlyJoinPairReceipts.route2460 16),
    (EarlyJoinPairReceipts.route2460 17),
    (EarlyJoinPairReceipts.route2460 18),
    (EarlyJoinPairReceipts.route2460 19),
    (EarlyJoinPairReceipts.route2480 0),
    (EarlyJoinPairReceipts.route2480 1),
    (EarlyJoinPairReceipts.route2480 2),
    (EarlyJoinPairReceipts.route2480 3),
    (EarlyJoinPairReceipts.route2480 4),
    (EarlyJoinPairReceipts.route2480 5),
    (EarlyJoinPairReceipts.route2480 6),
    (EarlyJoinPairReceipts.route2480 7),
    trivial⟩)
theorem case26: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes105
private theorem allAxes143:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route2440 11),
    (EarlyJoinPairReceipts.route2440 12),
    (EarlyJoinPairReceipts.route2440 13),
    (EarlyJoinPairReceipts.route2440 14),
    (EarlyJoinPairReceipts.route2440 15),
    (EarlyJoinPairReceipts.route2440 16),
    (EarlyJoinPairReceipts.route2440 17),
    (EarlyJoinPairReceipts.route2440 18),
    (EarlyJoinPairReceipts.route2440 19),
    (EarlyJoinPairReceipts.route2460 0),
    (EarlyJoinPairReceipts.route2460 1),
    (EarlyJoinPairReceipts.route2460 2),
    (EarlyJoinPairReceipts.route2460 3),
    (EarlyJoinPairReceipts.route2460 4),
    (EarlyJoinPairReceipts.route2460 5),
    (EarlyJoinPairReceipts.route2460 6),
    (EarlyJoinPairReceipts.route2460 7),
    (EarlyJoinPairReceipts.route2460 8),
    (EarlyJoinPairReceipts.route2460 9),
    trivial⟩)
theorem case27: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes143
private theorem allAxes185:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,19,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route2420 10),
    (EarlyJoinPairReceipts.route2420 11),
    (EarlyJoinPairReceipts.route2420 12),
    (EarlyJoinPairReceipts.route2420 13),
    (EarlyJoinPairReceipts.route2420 14),
    (EarlyJoinPairReceipts.route2420 15),
    (EarlyJoinPairReceipts.route2420 16),
    (EarlyJoinPairReceipts.route2420 17),
    (EarlyJoinPairReceipts.route2420 18),
    (EarlyJoinPairReceipts.route2420 19),
    (EarlyJoinPairReceipts.route2440 0),
    (EarlyJoinPairReceipts.route2440 1),
    (EarlyJoinPairReceipts.route2440 2),
    (EarlyJoinPairReceipts.route2440 3),
    (EarlyJoinPairReceipts.route2440 4),
    (EarlyJoinPairReceipts.route2440 5),
    (EarlyJoinPairReceipts.route2440 6),
    (EarlyJoinPairReceipts.route2440 7),
    (EarlyJoinPairReceipts.route2440 8),
    (EarlyJoinPairReceipts.route2440 9),
    (EarlyJoinPairReceipts.route2440 10),
    trivial⟩)
theorem case28: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ allAxes185
private theorem allAxes235:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,21,some 24⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 24 ⟨
    (EarlyJoinPairReceipts.route2400 5),
    (EarlyJoinPairReceipts.route2400 6),
    (EarlyJoinPairReceipts.route2400 7),
    (EarlyJoinPairReceipts.route2400 8),
    (EarlyJoinPairReceipts.route2400 9),
    (EarlyJoinPairReceipts.route2400 10),
    (EarlyJoinPairReceipts.route2400 11),
    (EarlyJoinPairReceipts.route2400 12),
    (EarlyJoinPairReceipts.route2400 13),
    (EarlyJoinPairReceipts.route2400 14),
    (EarlyJoinPairReceipts.route2400 15),
    (EarlyJoinPairReceipts.route2400 16),
    (EarlyJoinPairReceipts.route2400 17),
    (EarlyJoinPairReceipts.route2400 18),
    (EarlyJoinPairReceipts.route2400 19),
    (EarlyJoinPairReceipts.route2420 0),
    (EarlyJoinPairReceipts.route2420 1),
    (EarlyJoinPairReceipts.route2420 2),
    (EarlyJoinPairReceipts.route2420 3),
    (EarlyJoinPairReceipts.route2420 4),
    (EarlyJoinPairReceipts.route2420 5),
    (EarlyJoinPairReceipts.route2420 6),
    (EarlyJoinPairReceipts.route2420 7),
    (EarlyJoinPairReceipts.route2420 8),
    (EarlyJoinPairReceipts.route2420 9),
    trivial⟩)
theorem case29: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ allAxes235
end Research6969.EarlyJoinHardFit3At020
end Z6969Source2762

-- Source: Research6969.PairReceipts130
section Z6969Source2763
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2600 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,15,some 15,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,65,some 96,0,none,257319,[EarlyJoinMeasuredChoices.test87],[]⟩,2,markedIntersection⟩]
private theorem paid2600 : EarlyJoinStockPairs.checked rows2600 = true := by decide +kernel
theorem route2600 (i : Fin 20) : (rows2600.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2600 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2763

-- Source: Research6969.EarlyJoinHardFit3At030
section Z6969Source2764
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route2520 14)
theorem case30: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route2520 13)
theorem case31: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route2520 12)
theorem case32: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route2520 11)
theorem case33: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route2520 10)
theorem case34: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route2520 8)
private def leaf6 := (EarlyJoinPairReceipts.route2520 9)
private def weight7 := EarlyJoinPairRoute.weight 305579 leaf5 leaf6
theorem case35: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,23,some 24⟩:=EarlyJoinPairRoute.start _ weight7
private def leaf8 := (EarlyJoinPairReceipts.route2520 6)
private def leaf9 := (EarlyJoinPairReceipts.route2520 7)
private def weight10 := EarlyJoinPairRoute.weight 303779 leaf8 leaf9
theorem case36: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight10
private def leaf11 := (EarlyJoinPairReceipts.route2520 5)
theorem case37: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf11
private def leaf12 := (EarlyJoinPairReceipts.route2520 4)
theorem case38: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf12
private def leaf13 := (EarlyJoinPairReceipts.route2600 18)
theorem case39: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf13
end Research6969.EarlyJoinHardFit3At030
end Z6969Source2764

-- Source: Research6969.PairReceipts127
section Z6969Source2765
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2540 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩]
private theorem paid2540 : EarlyJoinStockPairs.checked rows2540 = true := by decide +kernel
theorem route2540 (i : Fin 20) : (rows2540.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2540 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2765

-- Source: Research6969.PairReceipts128
section Z6969Source2766
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2560 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,18,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test831],[]⟩,2,surfaceIntersection⟩]
private theorem paid2560 : EarlyJoinStockPairs.checked rows2560 = true := by decide +kernel
theorem route2560 (i : Fin 20) : (rows2560.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2560 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2766

-- Source: Research6969.PairReceipts129
section Z6969Source2767
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2580 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid2580 : EarlyJoinStockPairs.checked rows2580 = true := by decide +kernel
theorem route2580 (i : Fin 20) : (rows2580.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2580 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2767
