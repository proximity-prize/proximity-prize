import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes24
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit2At060
section Z6969Source2684
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1520 14)
theorem case60: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1520 13)
theorem case61: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1520 12)
theorem case62: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1520 11)
theorem case63: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1520 9)
private def leaf5 := (EarlyJoinPairReceipts.route1520 10)
private def weight6 := EarlyJoinPairRoute.weight 302619 leaf4 leaf5
theorem case64: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight6
private def leaf7 := (EarlyJoinPairReceipts.route1520 8)
theorem case65: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1520 7)
theorem case66: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1520 6)
theorem case67: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route1520 5)
theorem case68: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route1520 4)
theorem case69: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit2At060
end Z6969Source2684

-- Source: Research6969.PairReceipts079
section Z6969Source2685
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1580 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1580 : EarlyJoinStockPairs.checked rows1580 = true := by decide +kernel
theorem route1580 (i : Fin 20) : (rows1580.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1580 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2685

-- Source: Research6969.PairReceipts080
section Z6969Source2686
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1600 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩]
private theorem paid1600 : EarlyJoinStockPairs.checked rows1600 = true := by decide +kernel
theorem route1600 (i : Fin 20) : (rows1600.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1600 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2686

-- Source: Research6969.PairReceipts081
section Z6969Source2687
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1620 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩]
private theorem paid1620 : EarlyJoinStockPairs.checked rows1620 = true := by decide +kernel
theorem route1620 (i : Fin 20) : (rows1620.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1620 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2687

-- Source: Research6969.PairReceipts082
section Z6969Source2688
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1640 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1640 : EarlyJoinStockPairs.checked rows1640 = true := by decide +kernel
theorem route1640 (i : Fin 20) : (rows1640.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1640 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2688

-- Source: Research6969.PairReceipts083
section Z6969Source2689
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1660 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩]
private theorem paid1660 : EarlyJoinStockPairs.checked rows1660 = true := by decide +kernel
theorem route1660 (i : Fin 20) : (rows1660.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1660 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2689

-- Source: Research6969.PairReceipts084
section Z6969Source2690
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1680 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩]
private theorem paid1680 : EarlyJoinStockPairs.checked rows1680 = true := by decide +kernel
theorem route1680 (i : Fin 20) : (rows1680.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1680 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2690

-- Source: Research6969.PairReceipts085
section Z6969Source2691
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1700 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,0,some 0,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,1,some 1,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,2,some 2,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,3,some 3,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,4,some 4,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,5,some 5,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,6,some 6,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,7,some 7,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,8,some 8,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,9,some 9,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,10,some 10,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,11,some 11,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,12,some 12,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,13,some 13,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,14,some 14,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,13,some 13,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,4,29,some 32,0,none,514639,[EarlyJoinMeasuredChoices.test1285],[]⟩,1,markedIntersection⟩]
private theorem paid1700 : EarlyJoinStockPairs.checked rows1700 = true := by decide +kernel
theorem route1700 (i : Fin 20) : (rows1700.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1700 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2691

-- Source: Research6969.EarlyJoinHardFit2At070
section Z6969Source2692
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1700 18)
theorem case70: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1700 17)
theorem case71: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1700 16)
theorem case72: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf2
private theorem allAxes32:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route1700 1),
    (EarlyJoinPairReceipts.route1700 2),
    (EarlyJoinPairReceipts.route1700 3),
    (EarlyJoinPairReceipts.route1700 4),
    (EarlyJoinPairReceipts.route1700 5),
    (EarlyJoinPairReceipts.route1700 6),
    (EarlyJoinPairReceipts.route1700 7),
    (EarlyJoinPairReceipts.route1700 8),
    (EarlyJoinPairReceipts.route1700 9),
    (EarlyJoinPairReceipts.route1700 10),
    (EarlyJoinPairReceipts.route1700 11),
    (EarlyJoinPairReceipts.route1700 12),
    (EarlyJoinPairReceipts.route1700 13),
    (EarlyJoinPairReceipts.route1700 14),
    (EarlyJoinPairReceipts.route1700 15),
    trivial⟩)
theorem case73: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ allAxes32
private theorem allAxes64:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route1680 5),
    (EarlyJoinPairReceipts.route1680 6),
    (EarlyJoinPairReceipts.route1680 7),
    (EarlyJoinPairReceipts.route1680 8),
    (EarlyJoinPairReceipts.route1680 9),
    (EarlyJoinPairReceipts.route1680 10),
    (EarlyJoinPairReceipts.route1680 11),
    (EarlyJoinPairReceipts.route1680 12),
    (EarlyJoinPairReceipts.route1680 13),
    (EarlyJoinPairReceipts.route1680 14),
    (EarlyJoinPairReceipts.route1680 15),
    (EarlyJoinPairReceipts.route1680 16),
    (EarlyJoinPairReceipts.route1680 17),
    (EarlyJoinPairReceipts.route1680 18),
    (EarlyJoinPairReceipts.route1680 19),
    (EarlyJoinPairReceipts.route1700 0),
    trivial⟩)
theorem case74: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes64
private theorem allAxes98:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route1660 8),
    (EarlyJoinPairReceipts.route1660 9),
    (EarlyJoinPairReceipts.route1660 10),
    (EarlyJoinPairReceipts.route1660 11),
    (EarlyJoinPairReceipts.route1660 12),
    (EarlyJoinPairReceipts.route1660 13),
    (EarlyJoinPairReceipts.route1660 14),
    (EarlyJoinPairReceipts.route1660 15),
    (EarlyJoinPairReceipts.route1660 16),
    (EarlyJoinPairReceipts.route1660 17),
    (EarlyJoinPairReceipts.route1660 18),
    (EarlyJoinPairReceipts.route1660 19),
    (EarlyJoinPairReceipts.route1680 0),
    (EarlyJoinPairReceipts.route1680 1),
    (EarlyJoinPairReceipts.route1680 2),
    (EarlyJoinPairReceipts.route1680 3),
    (EarlyJoinPairReceipts.route1680 4),
    trivial⟩)
theorem case75: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes98
private theorem allAxes134:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route1640 10),
    (EarlyJoinPairReceipts.route1640 11),
    (EarlyJoinPairReceipts.route1640 12),
    (EarlyJoinPairReceipts.route1640 13),
    (EarlyJoinPairReceipts.route1640 14),
    (EarlyJoinPairReceipts.route1640 15),
    (EarlyJoinPairReceipts.route1640 16),
    (EarlyJoinPairReceipts.route1640 17),
    (EarlyJoinPairReceipts.route1640 18),
    (EarlyJoinPairReceipts.route1640 19),
    (EarlyJoinPairReceipts.route1660 0),
    (EarlyJoinPairReceipts.route1660 1),
    (EarlyJoinPairReceipts.route1660 2),
    (EarlyJoinPairReceipts.route1660 3),
    (EarlyJoinPairReceipts.route1660 4),
    (EarlyJoinPairReceipts.route1660 5),
    (EarlyJoinPairReceipts.route1660 6),
    (EarlyJoinPairReceipts.route1660 7),
    trivial⟩)
theorem case76: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes134
private theorem allAxes172:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route1620 11),
    (EarlyJoinPairReceipts.route1620 12),
    (EarlyJoinPairReceipts.route1620 13),
    (EarlyJoinPairReceipts.route1620 14),
    (EarlyJoinPairReceipts.route1620 15),
    (EarlyJoinPairReceipts.route1620 16),
    (EarlyJoinPairReceipts.route1620 17),
    (EarlyJoinPairReceipts.route1620 18),
    (EarlyJoinPairReceipts.route1620 19),
    (EarlyJoinPairReceipts.route1640 0),
    (EarlyJoinPairReceipts.route1640 1),
    (EarlyJoinPairReceipts.route1640 2),
    (EarlyJoinPairReceipts.route1640 3),
    (EarlyJoinPairReceipts.route1640 4),
    (EarlyJoinPairReceipts.route1640 5),
    (EarlyJoinPairReceipts.route1640 6),
    (EarlyJoinPairReceipts.route1640 7),
    (EarlyJoinPairReceipts.route1640 8),
    (EarlyJoinPairReceipts.route1640 9),
    trivial⟩)
theorem case77: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes172
private theorem allAxes212:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route1600 11),
    (EarlyJoinPairReceipts.route1600 12),
    (EarlyJoinPairReceipts.route1600 13),
    (EarlyJoinPairReceipts.route1600 14),
    (EarlyJoinPairReceipts.route1600 15),
    (EarlyJoinPairReceipts.route1600 16),
    (EarlyJoinPairReceipts.route1600 17),
    (EarlyJoinPairReceipts.route1600 18),
    (EarlyJoinPairReceipts.route1600 19),
    (EarlyJoinPairReceipts.route1620 0),
    (EarlyJoinPairReceipts.route1620 1),
    (EarlyJoinPairReceipts.route1620 2),
    (EarlyJoinPairReceipts.route1620 3),
    (EarlyJoinPairReceipts.route1620 4),
    (EarlyJoinPairReceipts.route1620 5),
    (EarlyJoinPairReceipts.route1620 6),
    (EarlyJoinPairReceipts.route1620 7),
    (EarlyJoinPairReceipts.route1620 8),
    (EarlyJoinPairReceipts.route1620 9),
    (EarlyJoinPairReceipts.route1620 10),
    trivial⟩)
theorem case78: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes212
private theorem allAxes254:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route1580 10),
    (EarlyJoinPairReceipts.route1580 11),
    (EarlyJoinPairReceipts.route1580 12),
    (EarlyJoinPairReceipts.route1580 13),
    (EarlyJoinPairReceipts.route1580 14),
    (EarlyJoinPairReceipts.route1580 15),
    (EarlyJoinPairReceipts.route1580 16),
    (EarlyJoinPairReceipts.route1580 17),
    (EarlyJoinPairReceipts.route1580 18),
    (EarlyJoinPairReceipts.route1580 19),
    (EarlyJoinPairReceipts.route1600 0),
    (EarlyJoinPairReceipts.route1600 1),
    (EarlyJoinPairReceipts.route1600 2),
    (EarlyJoinPairReceipts.route1600 3),
    (EarlyJoinPairReceipts.route1600 4),
    (EarlyJoinPairReceipts.route1600 5),
    (EarlyJoinPairReceipts.route1600 6),
    (EarlyJoinPairReceipts.route1600 7),
    (EarlyJoinPairReceipts.route1600 8),
    (EarlyJoinPairReceipts.route1600 9),
    (EarlyJoinPairReceipts.route1600 10),
    trivial⟩)
theorem case79: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes254
end Research6969.EarlyJoinHardFit2At070
end Z6969Source2692

-- Source: Research6969.PairReceipts077
section Z6969Source2693
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1540 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,26,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test939],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,25,some 25,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,24,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,23,some 23,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩]
private theorem paid1540 : EarlyJoinStockPairs.checked rows1540 = true := by decide +kernel
theorem route1540 (i : Fin 20) : (rows1540.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1540 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2693

-- Source: Research6969.PairReceipts078
section Z6969Source2694
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1560 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,22,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩]
private theorem paid1560 : EarlyJoinStockPairs.checked rows1560 = true := by decide +kernel
theorem route1560 (i : Fin 20) : (rows1560.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1560 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2694

-- Source: Research6969.EarlyJoinHardFit2At080
section Z6969Source2695
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes43:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,21,some 21⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinPairReceipts.route1560 8),
    (EarlyJoinPairReceipts.route1560 9),
    (EarlyJoinPairReceipts.route1560 10),
    (EarlyJoinPairReceipts.route1560 11),
    (EarlyJoinPairReceipts.route1560 12),
    (EarlyJoinPairReceipts.route1560 13),
    (EarlyJoinPairReceipts.route1560 14),
    (EarlyJoinPairReceipts.route1560 15),
    (EarlyJoinPairReceipts.route1560 16),
    (EarlyJoinPairReceipts.route1560 17),
    (EarlyJoinPairReceipts.route1560 18),
    (EarlyJoinPairReceipts.route1560 19),
    (EarlyJoinPairReceipts.route1580 0),
    (EarlyJoinPairReceipts.route1580 1),
    (EarlyJoinPairReceipts.route1580 2),
    (EarlyJoinPairReceipts.route1580 3),
    (EarlyJoinPairReceipts.route1580 4),
    (EarlyJoinPairReceipts.route1580 5),
    (EarlyJoinPairReceipts.route1580 6),
    (EarlyJoinPairReceipts.route1580 7),
    (EarlyJoinPairReceipts.route1580 8),
    (EarlyJoinPairReceipts.route1580 9),
    trivial⟩)
theorem case80: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,21,some 21⟩:=EarlyJoinPairRoute.start _ allAxes43
private theorem allAxes89:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,22,some 22⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinPairReceipts.route1540 5),
    (EarlyJoinPairReceipts.route1540 6),
    (EarlyJoinPairReceipts.route1540 7),
    (EarlyJoinPairReceipts.route1540 8),
    (EarlyJoinPairReceipts.route1540 9),
    (EarlyJoinPairReceipts.route1540 10),
    (EarlyJoinPairReceipts.route1540 11),
    (EarlyJoinPairReceipts.route1540 12),
    (EarlyJoinPairReceipts.route1540 13),
    (EarlyJoinPairReceipts.route1540 14),
    (EarlyJoinPairReceipts.route1540 15),
    (EarlyJoinPairReceipts.route1540 16),
    (EarlyJoinPairReceipts.route1540 17),
    (EarlyJoinPairReceipts.route1540 18),
    (EarlyJoinPairReceipts.route1540 19),
    (EarlyJoinPairReceipts.route1560 0),
    (EarlyJoinPairReceipts.route1560 1),
    (EarlyJoinPairReceipts.route1560 2),
    (EarlyJoinPairReceipts.route1560 3),
    (EarlyJoinPairReceipts.route1560 4),
    (EarlyJoinPairReceipts.route1560 5),
    (EarlyJoinPairReceipts.route1560 6),
    (EarlyJoinPairReceipts.route1560 7),
    trivial⟩)
theorem case81: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,22,some 22⟩:=EarlyJoinPairRoute.start _ allAxes89
private def leaf90 := (EarlyJoinPairReceipts.route1540 4)
theorem case82: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,23,some 23⟩:=EarlyJoinPairRoute.start _ leaf90
private def leaf91 := (EarlyJoinPairReceipts.route1540 3)
theorem case83: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,24,some 24⟩:=EarlyJoinPairRoute.start _ leaf91
private def leaf92 := (EarlyJoinPairReceipts.route1540 2)
theorem case84: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,25,some 25⟩:=EarlyJoinPairRoute.start _ leaf92
private def leaf93 := (EarlyJoinPairReceipts.route1540 1)
theorem case85: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,26,some 26⟩:=EarlyJoinPairRoute.start _ leaf93
private def leaf94 := (EarlyJoinPairReceipts.route1540 0)
theorem case86: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf94
private def leaf95 := (EarlyJoinPairReceipts.route1520 19)
theorem case87: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,29,some 30⟩:=EarlyJoinPairRoute.start _ leaf95
private def leaf96 := (EarlyJoinPairReceipts.route1520 18)
theorem case88: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf96
private theorem leaf97:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,33,some 40⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5171 EarlyJoinPairReceipts.check5171 (by decide) (none)
theorem case89: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf97
end Research6969.EarlyJoinHardFit2At080
end Z6969Source2695
