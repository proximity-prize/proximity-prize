import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes25
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts245
section Z6969Source3008
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4900 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,2,17,some 20,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩]
private theorem paid4900 : EarlyJoinBridgeStockPairs.checked rows4900 = true := by decide +kernel
theorem route4900 (i : Fin 20) : (rows4900.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4900 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3008

-- Source: Research6969.EarlyJoinBridgeHardFit7At000
section Z6969Source3009
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4900 2)
theorem case0: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4900 1)
theorem case1: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4900 0)
theorem case2: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4880 19)
theorem case3: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4880 18)
theorem case4: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4900 4)
theorem case5: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4900 3)
theorem case6: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨25,27,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4900 9)
theorem case7: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4900 8)
theorem case8: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4900 7)
theorem case9: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit7At000
end Z6969Source3009

-- Source: Research6969.EarlyJoinBridgeHardFit7At010
section Z6969Source3010
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4900 6)
theorem case10: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4900 5)
theorem case11: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4900 13)
theorem case12: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4900 12)
theorem case13: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4900 11)
theorem case14: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4900 10)
theorem case15: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4900 18)
theorem case16: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4900 17)
theorem case17: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4900 16)
theorem case18: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4900 15)
theorem case19: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit7At010
end Z6969Source3010

-- Source: Research6969.PairReceipts246
section Z6969Source3011
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4920 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,6,⟨(.node 16083668121972727),.intersection,.impossible,293221⟩⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,293221,[EarlyJoinBridgeMeasuredChoices.test126],[]⟩,6,markedIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,41,some 48,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,57,some 60,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test63],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,53,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test69],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩]
private theorem paid4920 : EarlyJoinBridgeStockPairs.checked rows4920 = true := by decide +kernel
theorem route4920 (i : Fin 21) : (rows4920.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4920 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3011

-- Source: Research6969.EarlyJoinBridgeHardFit7At020
section Z6969Source3012
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4900 14)
theorem case20: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4920 2)
theorem case21: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4920 1)
theorem case22: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4920 0)
theorem case23: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4900 19)
theorem case24: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4920 9)
theorem case25: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4920 8)
theorem case26: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4920 7)
theorem case27: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4920 6)
theorem case28: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4920 5)
theorem case29: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit7At020
end Z6969Source3012

-- Source: Research6969.PairReceipts247
section Z6969Source3013
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4940 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,52,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test69],[]⟩,6,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,706,12,2,51,some 51,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩]
private theorem paid4940 : EarlyJoinBridgeStockPairs.checked rows4940 = true := by decide +kernel
theorem route4940 (i : Fin 19) : (rows4940.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4940 i

def cell4952:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,52,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test116,EarlyJoinBridgeMeasuredChoices.test117],[]⟩
theorem check4952:(cell4952.cap (6:Fin 18)).grade<cell4952.lowerGrade-cell4952.off:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3013

-- Source: Research6969.EarlyJoinBridgeHardFit7At030
section Z6969Source3014
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4920 3)
private def leaf1 := (EarlyJoinBridgePairReceipts.route4920 4)
private def weight2 := EarlyJoinBridgePairRoute.weight 293221 leaf0 leaf1
theorem case30: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4920 15)
theorem case31: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4920 14)
theorem case32: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4920 13)
theorem case33: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4920 12)
theorem case34: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4920 11)
theorem case35: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4920 10)
theorem case36: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4940 3)
theorem case37: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route4940 2)
theorem case38: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route4940 1)
theorem case39: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf11
end Research6969.EarlyJoinBridgeHardFit7At030
end Z6969Source3014

-- Source: Research6969.EarlyJoinBridgeHardFit7At040
section Z6969Source3015
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4940 0)
theorem case40: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4920 20)
theorem case41: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4920 19)
theorem case42: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def terminalLeaf7070 := (EarlyJoinBridgePairReceipts.route4920 17)
private def terminalLeaf7071 := (EarlyJoinBridgePairReceipts.route4920 18)
private def leaf3 := EarlyJoinBridgePairRoute.splitSeed 52 terminalLeaf7070 terminalLeaf7071
theorem case43: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4920 16)
theorem case44: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,57,some 60⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4940 10)
theorem case45: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4940 9)
theorem case46: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4940 8)
theorem case47: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4940 7)
theorem case48: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4940 6)
theorem case49: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit7At040
end Z6969Source3015

-- Source: Research6969.PairReceipts253
section Z6969Source3016
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5060 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,706,12,2,45,some 46,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,6,⟨(.node 8042552035299629),.intersection,.impossible,294050⟩⟩,
  ⟨⟨64,706,12,2,41,some 44,0,none,294050,[EarlyJoinBridgeMeasuredChoices.test124,EarlyJoinBridgeMeasuredChoices.test140],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,6,⟨(.node 8044989044962216),.intersection,.impossible,296537⟩⟩,
  ⟨⟨64,706,12,2,37,some 40,0,none,296537,[EarlyJoinBridgeMeasuredChoices.test158],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,6,⟨(.node 8048174067813451),.intersection,.impossible,298787⟩⟩,
  ⟨⟨64,706,12,2,33,some 36,0,none,298787,[EarlyJoinBridgeMeasuredChoices.test156,EarlyJoinBridgeMeasuredChoices.test161],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,6,⟨(.node 8052473072710244),.intersection,.impossible,300800⟩⟩,
  ⟨⟨64,706,12,2,29,some 32,0,none,300800,[EarlyJoinBridgeMeasuredChoices.test164,EarlyJoinBridgeMeasuredChoices.test165],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,27,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test37],[]⟩,6,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨64,706,12,2,27,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test168,EarlyJoinBridgeMeasuredChoices.test169],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,25,some 26,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,6,⟨(.node 8066455423319456),.intersection,.impossible,303376⟩⟩,
  ⟨⟨64,706,12,2,25,some 26,0,none,303376,[EarlyJoinBridgeMeasuredChoices.test167,EarlyJoinBridgeMeasuredChoices.test172],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29,EarlyJoinBridgeMeasuredChoices.test32],[]⟩,6,⟨(.node 30786469546942771),.intersection,.impossible,307238⟩⟩,
  ⟨⟨64,706,12,2,23,some 24,0,none,307238,[EarlyJoinBridgeMeasuredChoices.test425],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,17,some 20,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,13,some 16,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,9,some 12,0,none,257277,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩]
private theorem paid5060 : EarlyJoinBridgeStockPairs.checked rows5060 = true := by decide +kernel
theorem route5060 (i : Fin 20) : (rows5060.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5060 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3016

-- Source: Research6969.EarlyJoinBridgeHardFit7At050
section Z6969Source3017
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4940 5)
theorem case50: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4940 4)
theorem case51: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5060 18)
theorem case52: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5060 17)
theorem case53: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5060 16)
theorem case54: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5060 15)
theorem case55: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5060 13)
private def leaf7 := (EarlyJoinBridgePairReceipts.route5060 14)
private def weight8 := EarlyJoinBridgePairRoute.weight 307238 leaf6 leaf7
theorem case56: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5060 11)
private def leaf10 := (EarlyJoinBridgePairReceipts.route5060 12)
private def weight11 := EarlyJoinBridgePairRoute.weight 303376 leaf9 leaf10
theorem case57: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ weight11
private def leaf12 := (EarlyJoinBridgePairReceipts.route5060 9)
private def leaf13 := (EarlyJoinBridgePairReceipts.route5060 10)
private def weight14 := EarlyJoinBridgePairRoute.weight 302577 leaf12 leaf13
theorem case58: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight14
private def leaf15 := (EarlyJoinBridgePairReceipts.route5060 7)
private def leaf16 := (EarlyJoinBridgePairReceipts.route5060 8)
private def weight17 := EarlyJoinBridgePairRoute.weight 300800 leaf15 leaf16
theorem case59: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ weight17
end Research6969.EarlyJoinBridgeHardFit7At050
end Z6969Source3017

-- Source: Research6969.PairReceipts248
section Z6969Source3018
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4960 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,706,12,2,51,some 51,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1774]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1775]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1776]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1777]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1778]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1779]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1780]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1781]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1782]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1783]⟩,6,markedAxisIntersection⟩]
private theorem paid4960 : EarlyJoinBridgeStockPairs.checked rows4960 = true := by decide +kernel
theorem route4960 (i : Fin 14) : (rows4960.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4960 i

def cell4974:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4974:(cell4974.cap (6:Fin 18)).grade<cell4974.lowerGrade-cell4974.off:=by decide +kernel
def cell4975:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4975:(cell4975.cap (6:Fin 18)).grade<cell4975.lowerGrade-cell4975.off:=by decide +kernel
def cell4976:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4976:(cell4976.cap (6:Fin 18)).grade<cell4976.lowerGrade-cell4976.off:=by decide +kernel
def cell4977:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4977:(cell4977.cap (6:Fin 18)).grade<cell4977.lowerGrade-cell4977.off:=by decide +kernel
def cell4978:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4978:(cell4978.cap (6:Fin 18)).grade<cell4978.lowerGrade-cell4978.off:=by decide +kernel
def cell4979:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4979:(cell4979.cap (6:Fin 18)).grade<cell4979.lowerGrade-cell4979.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3018

-- Source: Research6969.PairReceipts249
section Z6969Source3019
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4980:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4980:(cell4980.cap (6:Fin 18)).grade<cell4980.lowerGrade-cell4980.off:=by decide +kernel
def cell4981:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4981:(cell4981.cap (6:Fin 18)).grade<cell4981.lowerGrade-cell4981.off:=by decide +kernel
def cell4982:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4982:(cell4982.cap (6:Fin 18)).grade<cell4982.lowerGrade-cell4982.off:=by decide +kernel
def cell4983:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4983:(cell4983.cap (6:Fin 18)).grade<cell4983.lowerGrade-cell4983.off:=by decide +kernel
def cell4984:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4984:(cell4984.cap (6:Fin 18)).grade<cell4984.lowerGrade-cell4984.off:=by decide +kernel
def cell4985:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4985:(cell4985.cap (6:Fin 18)).grade<cell4985.lowerGrade-cell4985.off:=by decide +kernel
def cell4986:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4986:(cell4986.cap (6:Fin 18)).grade<cell4986.lowerGrade-cell4986.off:=by decide +kernel
def cell4987:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4987:(cell4987.cap (6:Fin 18)).grade<cell4987.lowerGrade-cell4987.off:=by decide +kernel
def cell4988:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4988:(cell4988.cap (6:Fin 18)).grade<cell4988.lowerGrade-cell4988.off:=by decide +kernel
def cell4989:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4989:(cell4989.cap (6:Fin 18)).grade<cell4989.lowerGrade-cell4989.off:=by decide +kernel
def cell4990:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4990:(cell4990.cap (6:Fin 18)).grade<cell4990.lowerGrade-cell4990.off:=by decide +kernel
def cell4991:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4991:(cell4991.cap (6:Fin 18)).grade<cell4991.lowerGrade-cell4991.off:=by decide +kernel
def cell4992:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4992:(cell4992.cap (6:Fin 18)).grade<cell4992.lowerGrade-cell4992.off:=by decide +kernel
def cell4993:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4993:(cell4993.cap (6:Fin 18)).grade<cell4993.lowerGrade-cell4993.off:=by decide +kernel
def cell4994:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4994:(cell4994.cap (6:Fin 18)).grade<cell4994.lowerGrade-cell4994.off:=by decide +kernel
def cell4995:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4995:(cell4995.cap (6:Fin 18)).grade<cell4995.lowerGrade-cell4995.off:=by decide +kernel
def cell4996:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4996:(cell4996.cap (6:Fin 18)).grade<cell4996.lowerGrade-cell4996.off:=by decide +kernel
def cell4997:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4997:(cell4997.cap (6:Fin 18)).grade<cell4997.lowerGrade-cell4997.off:=by decide +kernel
def cell4998:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4998:(cell4998.cap (6:Fin 18)).grade<cell4998.lowerGrade-cell4998.off:=by decide +kernel
def cell4999:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4999:(cell4999.cap (6:Fin 18)).grade<cell4999.lowerGrade-cell4999.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3019

-- Source: Research6969.PairReceipts250
section Z6969Source3020
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5000:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check5000:(cell5000.cap (6:Fin 18)).grade<cell5000.lowerGrade-cell5000.off:=by decide +kernel
def cell5001:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check5001:(cell5001.cap (6:Fin 18)).grade<cell5001.lowerGrade-cell5001.off:=by decide +kernel
def cell5002:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check5002:(cell5002.cap (6:Fin 18)).grade<cell5002.lowerGrade-cell5002.off:=by decide +kernel
def cell5003:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check5003:(cell5003.cap (6:Fin 18)).grade<cell5003.lowerGrade-cell5003.off:=by decide +kernel
def cell5004:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,51,some 51,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check5004:(cell5004.cap (6:Fin 18)).grade<cell5004.lowerGrade-cell5004.off:=by decide +kernel
private def rows5005 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,706,12,2,50,some 50,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1774]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1775]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1776]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1777]⟩,6,separateIntersection⟩]
private theorem paid5005 : EarlyJoinBridgeStockPairs.checked rows5005 = true := by decide +kernel
theorem route5005 (i : Fin 15) : (rows5005.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5005 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3020

-- Source: Research6969.PairReceipts251
section Z6969Source3021
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5020 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,706,12,2,50,some 50,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1778]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1779]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1780]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1781]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1782]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1783]⟩,6,markedAxisIntersection⟩]
private theorem paid5020 : EarlyJoinBridgeStockPairs.checked rows5020 = true := by decide +kernel
theorem route5020 (i : Fin 6) : (rows5020.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5020 i

def cell5026:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check5026:(cell5026.cap (6:Fin 18)).grade<cell5026.lowerGrade-cell5026.off:=by decide +kernel
def cell5027:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check5027:(cell5027.cap (6:Fin 18)).grade<cell5027.lowerGrade-cell5027.off:=by decide +kernel
def cell5028:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check5028:(cell5028.cap (6:Fin 18)).grade<cell5028.lowerGrade-cell5028.off:=by decide +kernel
def cell5029:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check5029:(cell5029.cap (6:Fin 18)).grade<cell5029.lowerGrade-cell5029.off:=by decide +kernel
def cell5030:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check5030:(cell5030.cap (6:Fin 18)).grade<cell5030.lowerGrade-cell5030.off:=by decide +kernel
def cell5031:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check5031:(cell5031.cap (6:Fin 18)).grade<cell5031.lowerGrade-cell5031.off:=by decide +kernel
def cell5032:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check5032:(cell5032.cap (6:Fin 18)).grade<cell5032.lowerGrade-cell5032.off:=by decide +kernel
def cell5033:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check5033:(cell5033.cap (6:Fin 18)).grade<cell5033.lowerGrade-cell5033.off:=by decide +kernel
def cell5034:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check5034:(cell5034.cap (6:Fin 18)).grade<cell5034.lowerGrade-cell5034.off:=by decide +kernel
def cell5035:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check5035:(cell5035.cap (6:Fin 18)).grade<cell5035.lowerGrade-cell5035.off:=by decide +kernel
def cell5036:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check5036:(cell5036.cap (6:Fin 18)).grade<cell5036.lowerGrade-cell5036.off:=by decide +kernel
def cell5037:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check5037:(cell5037.cap (6:Fin 18)).grade<cell5037.lowerGrade-cell5037.off:=by decide +kernel
def cell5038:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check5038:(cell5038.cap (6:Fin 18)).grade<cell5038.lowerGrade-cell5038.off:=by decide +kernel
def cell5039:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check5039:(cell5039.cap (6:Fin 18)).grade<cell5039.lowerGrade-cell5039.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3021

-- Source: Research6969.PairReceipts252
section Z6969Source3022
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5040:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check5040:(cell5040.cap (6:Fin 18)).grade<cell5040.lowerGrade-cell5040.off:=by decide +kernel
def cell5041:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check5041:(cell5041.cap (6:Fin 18)).grade<cell5041.lowerGrade-cell5041.off:=by decide +kernel
def cell5042:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check5042:(cell5042.cap (6:Fin 18)).grade<cell5042.lowerGrade-cell5042.off:=by decide +kernel
def cell5043:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check5043:(cell5043.cap (6:Fin 18)).grade<cell5043.lowerGrade-cell5043.off:=by decide +kernel
def cell5044:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check5044:(cell5044.cap (6:Fin 18)).grade<cell5044.lowerGrade-cell5044.off:=by decide +kernel
def cell5045:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check5045:(cell5045.cap (6:Fin 18)).grade<cell5045.lowerGrade-cell5045.off:=by decide +kernel
def cell5046:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check5046:(cell5046.cap (6:Fin 18)).grade<cell5046.lowerGrade-cell5046.off:=by decide +kernel
def cell5047:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check5047:(cell5047.cap (6:Fin 18)).grade<cell5047.lowerGrade-cell5047.off:=by decide +kernel
def cell5048:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check5048:(cell5048.cap (6:Fin 18)).grade<cell5048.lowerGrade-cell5048.off:=by decide +kernel
def cell5049:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check5049:(cell5049.cap (6:Fin 18)).grade<cell5049.lowerGrade-cell5049.off:=by decide +kernel
def cell5050:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check5050:(cell5050.cap (6:Fin 18)).grade<cell5050.lowerGrade-cell5050.off:=by decide +kernel
def cell5051:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check5051:(cell5051.cap (6:Fin 18)).grade<cell5051.lowerGrade-cell5051.off:=by decide +kernel
def cell5052:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check5052:(cell5052.cap (6:Fin 18)).grade<cell5052.lowerGrade-cell5052.off:=by decide +kernel
def cell5053:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check5053:(cell5053.cap (6:Fin 18)).grade<cell5053.lowerGrade-cell5053.off:=by decide +kernel
def cell5054:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check5054:(cell5054.cap (6:Fin 18)).grade<cell5054.lowerGrade-cell5054.off:=by decide +kernel
def cell5055:EarlyJoinBridgePairCell.Row:=⟨64,706,12,2,50,some 50,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check5055:(cell5055.cap (6:Fin 18)).grade<cell5055.lowerGrade-cell5055.off:=by decide +kernel
private def rows5056 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,706,12,2,49,some 49,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,6,⟨(.node 8040237412336816),.intersection,.impossible,290608⟩⟩,
  ⟨⟨64,706,12,2,49,some 49,0,none,290608,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test120],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,47,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test57,EarlyJoinBridgeMeasuredChoices.test58],[]⟩,6,⟨(.node 30268515783660603),.intersection,.impossible,303832⟩⟩,
  ⟨⟨64,706,12,2,47,some 48,0,none,303832,[EarlyJoinBridgeMeasuredChoices.test170,EarlyJoinBridgeMeasuredChoices.test171],[]⟩,6,surfaceIntersection⟩]
private theorem paid5056 : EarlyJoinBridgeStockPairs.checked rows5056 = true := by decide +kernel
theorem route5056 (i : Fin 4) : (rows5056.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5056 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3022

-- Source: Research6969.EarlyJoinBridgeHardFit7At060
section Z6969Source3023
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit7At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5060 5)
private def leaf1 := (EarlyJoinBridgePairReceipts.route5060 6)
private def weight2 := EarlyJoinBridgePairRoute.weight 298787 leaf0 leaf1
theorem case60: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5060 3)
private def leaf4 := (EarlyJoinBridgePairReceipts.route5060 4)
private def weight5 := EarlyJoinBridgePairRoute.weight 296537 leaf3 leaf4
theorem case61: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5060 1)
private def leaf7 := (EarlyJoinBridgePairReceipts.route5060 2)
private def weight8 := EarlyJoinBridgePairRoute.weight 294050 leaf6 leaf7
theorem case62: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5060 0)
theorem case63: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,45,some 46⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route5056 2)
private def leaf11 := (EarlyJoinBridgePairReceipts.route5056 3)
private def weight12 := EarlyJoinBridgePairRoute.weight 303832 leaf10 leaf11
theorem case64: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,47,some 48⟩:=EarlyJoinBridgePairRoute.start _ weight12
private def leaf13 := (EarlyJoinBridgePairReceipts.route5056 0)
private def leaf14 := (EarlyJoinBridgePairReceipts.route5056 1)
private def weight15 := EarlyJoinBridgePairRoute.weight 290608 leaf13 leaf14
theorem case65: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,49,some 49⟩:=EarlyJoinBridgePairRoute.start _ weight15
private theorem allAxes117:EarlyJoinBridgePairRoute.Done (6:Fin 18) ⟨⟨64,706,12,2,50,some 50⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinBridgePairReceipts.route5005 0),
    (EarlyJoinBridgePairReceipts.route5005 1),
    (EarlyJoinBridgePairReceipts.route5005 2),
    (EarlyJoinBridgePairReceipts.route5005 3),
    (EarlyJoinBridgePairReceipts.route5005 4),
    (EarlyJoinBridgePairReceipts.route5005 5),
    (EarlyJoinBridgePairReceipts.route5005 6),
    (EarlyJoinBridgePairReceipts.route5005 7),
    (EarlyJoinBridgePairReceipts.route5005 8),
    (EarlyJoinBridgePairReceipts.route5005 9),
    (EarlyJoinBridgePairReceipts.route5005 10),
    (EarlyJoinBridgePairReceipts.route5005 11),
    (EarlyJoinBridgePairReceipts.route5005 12),
    (EarlyJoinBridgePairReceipts.route5005 13),
    (EarlyJoinBridgePairReceipts.route5005 14),
    (EarlyJoinBridgePairReceipts.route5020 0),
    (EarlyJoinBridgePairReceipts.route5020 1),
    (EarlyJoinBridgePairReceipts.route5020 2),
    (EarlyJoinBridgePairReceipts.route5020 3),
    (EarlyJoinBridgePairReceipts.route5020 4),
    (EarlyJoinBridgePairReceipts.route5020 5),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5026 EarlyJoinBridgePairReceipts.check5026 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5027 EarlyJoinBridgePairReceipts.check5027 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5028 EarlyJoinBridgePairReceipts.check5028 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5029 EarlyJoinBridgePairReceipts.check5029 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5030 EarlyJoinBridgePairReceipts.check5030 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5031 EarlyJoinBridgePairReceipts.check5031 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5032 EarlyJoinBridgePairReceipts.check5032 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5033 EarlyJoinBridgePairReceipts.check5033 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5034 EarlyJoinBridgePairReceipts.check5034 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5035 EarlyJoinBridgePairReceipts.check5035 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5036 EarlyJoinBridgePairReceipts.check5036 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5037 EarlyJoinBridgePairReceipts.check5037 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5038 EarlyJoinBridgePairReceipts.check5038 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5039 EarlyJoinBridgePairReceipts.check5039 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5040 EarlyJoinBridgePairReceipts.check5040 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5041 EarlyJoinBridgePairReceipts.check5041 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5042 EarlyJoinBridgePairReceipts.check5042 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5043 EarlyJoinBridgePairReceipts.check5043 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5044 EarlyJoinBridgePairReceipts.check5044 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5045 EarlyJoinBridgePairReceipts.check5045 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5046 EarlyJoinBridgePairReceipts.check5046 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5047 EarlyJoinBridgePairReceipts.check5047 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5048 EarlyJoinBridgePairReceipts.check5048 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5049 EarlyJoinBridgePairReceipts.check5049 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5050 EarlyJoinBridgePairReceipts.check5050 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5051 EarlyJoinBridgePairReceipts.check5051 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5052 EarlyJoinBridgePairReceipts.check5052 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5053 EarlyJoinBridgePairReceipts.check5053 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5054 EarlyJoinBridgePairReceipts.check5054 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5055 EarlyJoinBridgePairReceipts.check5055 (none),
    trivial⟩)
theorem case66: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,50,some 50⟩:=EarlyJoinBridgePairRoute.start _ allAxes117
private theorem allAxes221:EarlyJoinBridgePairRoute.Done (6:Fin 18) ⟨⟨64,706,12,2,51,some 51⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinBridgePairReceipts.route4940 12),
    (EarlyJoinBridgePairReceipts.route4940 13),
    (EarlyJoinBridgePairReceipts.route4940 14),
    (EarlyJoinBridgePairReceipts.route4940 15),
    (EarlyJoinBridgePairReceipts.route4940 16),
    (EarlyJoinBridgePairReceipts.route4940 17),
    (EarlyJoinBridgePairReceipts.route4940 18),
    (EarlyJoinBridgePairReceipts.route4960 0),
    (EarlyJoinBridgePairReceipts.route4960 1),
    (EarlyJoinBridgePairReceipts.route4960 2),
    (EarlyJoinBridgePairReceipts.route4960 3),
    (EarlyJoinBridgePairReceipts.route4960 4),
    (EarlyJoinBridgePairReceipts.route4960 5),
    (EarlyJoinBridgePairReceipts.route4960 6),
    (EarlyJoinBridgePairReceipts.route4960 7),
    (EarlyJoinBridgePairReceipts.route4960 8),
    (EarlyJoinBridgePairReceipts.route4960 9),
    (EarlyJoinBridgePairReceipts.route4960 10),
    (EarlyJoinBridgePairReceipts.route4960 11),
    (EarlyJoinBridgePairReceipts.route4960 12),
    (EarlyJoinBridgePairReceipts.route4960 13),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4974 EarlyJoinBridgePairReceipts.check4974 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4975 EarlyJoinBridgePairReceipts.check4975 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4976 EarlyJoinBridgePairReceipts.check4976 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4977 EarlyJoinBridgePairReceipts.check4977 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4978 EarlyJoinBridgePairReceipts.check4978 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4979 EarlyJoinBridgePairReceipts.check4979 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4980 EarlyJoinBridgePairReceipts.check4980 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4981 EarlyJoinBridgePairReceipts.check4981 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4982 EarlyJoinBridgePairReceipts.check4982 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4983 EarlyJoinBridgePairReceipts.check4983 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4984 EarlyJoinBridgePairReceipts.check4984 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4985 EarlyJoinBridgePairReceipts.check4985 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4986 EarlyJoinBridgePairReceipts.check4986 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4987 EarlyJoinBridgePairReceipts.check4987 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4988 EarlyJoinBridgePairReceipts.check4988 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4989 EarlyJoinBridgePairReceipts.check4989 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4990 EarlyJoinBridgePairReceipts.check4990 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4991 EarlyJoinBridgePairReceipts.check4991 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4992 EarlyJoinBridgePairReceipts.check4992 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4993 EarlyJoinBridgePairReceipts.check4993 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4994 EarlyJoinBridgePairReceipts.check4994 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4995 EarlyJoinBridgePairReceipts.check4995 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4996 EarlyJoinBridgePairReceipts.check4996 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4997 EarlyJoinBridgePairReceipts.check4997 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4998 EarlyJoinBridgePairReceipts.check4998 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4999 EarlyJoinBridgePairReceipts.check4999 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5000 EarlyJoinBridgePairReceipts.check5000 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5001 EarlyJoinBridgePairReceipts.check5001 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5002 EarlyJoinBridgePairReceipts.check5002 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5003 EarlyJoinBridgePairReceipts.check5003 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell5004 EarlyJoinBridgePairReceipts.check5004 (none),
    trivial⟩)
theorem case67: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,51,some 51⟩:=EarlyJoinBridgePairRoute.start _ allAxes221
private def leaf222 := (EarlyJoinBridgePairReceipts.route4940 11)
private theorem leaf223:EarlyJoinBridgePairRoute.Done (6:Fin 18) ⟨⟨64,706,12,2,52,some 52⟩,0,none,288365,none⟩:=EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4952 EarlyJoinBridgePairReceipts.check4952 (none)
private def weight224 := EarlyJoinBridgePairRoute.weight 288365 leaf222 leaf223
theorem case68: EarlyJoinBridgeNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,52,some 52⟩:=EarlyJoinBridgePairRoute.start _ weight224
end Research6969.EarlyJoinBridgeHardFit7At060
end Z6969Source3023

-- Source: Research6969.EarlyJoinBridgeHardComplete7
section Z6969Source3024
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete7
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_8 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<8):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At000.case0
  · exact EarlyJoinBridgeHardFit7At000.case1
  · exact EarlyJoinBridgeHardFit7At000.case2
  · exact EarlyJoinBridgeHardFit7At000.case3
  · exact EarlyJoinBridgeHardFit7At000.case4
  · exact EarlyJoinBridgeHardFit7At000.case5
  · exact EarlyJoinBridgeHardFit7At000.case6
  · exact EarlyJoinBridgeHardFit7At000.case7
private theorem covered8_12 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:8≤j.val) (h:j.val<12):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At000.case8
  · exact EarlyJoinBridgeHardFit7At000.case9
  · exact EarlyJoinBridgeHardFit7At010.case10
  · exact EarlyJoinBridgeHardFit7At010.case11
private theorem covered12_17 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:12≤j.val) (h:j.val<17):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At010.case12
  · exact EarlyJoinBridgeHardFit7At010.case13
  · exact EarlyJoinBridgeHardFit7At010.case14
  · exact EarlyJoinBridgeHardFit7At010.case15
  · exact EarlyJoinBridgeHardFit7At010.case16
private theorem covered8_17 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:8≤j.val) (h:j.val<17):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<12
  · exact covered8_12 j l low
  · exact covered12_17 j (by omega) h
private theorem covered0_17 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<17):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<8
  · exact covered0_8 j l low
  · exact covered8_17 j (by omega) h
private theorem covered17_25 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:17≤j.val) (h:j.val<25):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At010.case17
  · exact EarlyJoinBridgeHardFit7At010.case18
  · exact EarlyJoinBridgeHardFit7At010.case19
  · exact EarlyJoinBridgeHardFit7At020.case20
  · exact EarlyJoinBridgeHardFit7At020.case21
  · exact EarlyJoinBridgeHardFit7At020.case22
  · exact EarlyJoinBridgeHardFit7At020.case23
  · exact EarlyJoinBridgeHardFit7At020.case24
private theorem covered25_29 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:25≤j.val) (h:j.val<29):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At020.case25
  · exact EarlyJoinBridgeHardFit7At020.case26
  · exact EarlyJoinBridgeHardFit7At020.case27
  · exact EarlyJoinBridgeHardFit7At020.case28
private theorem covered29_34 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:29≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At020.case29
  · exact EarlyJoinBridgeHardFit7At030.case30
  · exact EarlyJoinBridgeHardFit7At030.case31
  · exact EarlyJoinBridgeHardFit7At030.case32
  · exact EarlyJoinBridgeHardFit7At030.case33
private theorem covered25_34 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:25≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<29
  · exact covered25_29 j l low
  · exact covered29_34 j (by omega) h
private theorem covered17_34 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:17≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<25
  · exact covered17_25 j l low
  · exact covered25_34 j (by omega) h
private theorem covered0_34 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<17
  · exact covered0_17 j l low
  · exact covered17_34 j (by omega) h
private theorem covered34_42 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:34≤j.val) (h:j.val<42):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At030.case34
  · exact EarlyJoinBridgeHardFit7At030.case35
  · exact EarlyJoinBridgeHardFit7At030.case36
  · exact EarlyJoinBridgeHardFit7At030.case37
  · exact EarlyJoinBridgeHardFit7At030.case38
  · exact EarlyJoinBridgeHardFit7At030.case39
  · exact EarlyJoinBridgeHardFit7At040.case40
  · exact EarlyJoinBridgeHardFit7At040.case41
private theorem covered42_46 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:42≤j.val) (h:j.val<46):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At040.case42
  · exact EarlyJoinBridgeHardFit7At040.case43
  · exact EarlyJoinBridgeHardFit7At040.case44
  · exact EarlyJoinBridgeHardFit7At040.case45
private theorem covered46_51 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:46≤j.val) (h:j.val<51):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At040.case46
  · exact EarlyJoinBridgeHardFit7At040.case47
  · exact EarlyJoinBridgeHardFit7At040.case48
  · exact EarlyJoinBridgeHardFit7At040.case49
  · exact EarlyJoinBridgeHardFit7At050.case50
private theorem covered42_51 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:42≤j.val) (h:j.val<51):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<46
  · exact covered42_46 j l low
  · exact covered46_51 j (by omega) h
private theorem covered34_51 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:34≤j.val) (h:j.val<51):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<42
  · exact covered34_42 j l low
  · exact covered42_51 j (by omega) h
private theorem covered51_55 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:51≤j.val) (h:j.val<55):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At050.case51
  · exact EarlyJoinBridgeHardFit7At050.case52
  · exact EarlyJoinBridgeHardFit7At050.case53
  · exact EarlyJoinBridgeHardFit7At050.case54
private theorem covered55_60 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:55≤j.val) (h:j.val<60):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At050.case55
  · exact EarlyJoinBridgeHardFit7At050.case56
  · exact EarlyJoinBridgeHardFit7At050.case57
  · exact EarlyJoinBridgeHardFit7At050.case58
  · exact EarlyJoinBridgeHardFit7At050.case59
private theorem covered51_60 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:51≤j.val) (h:j.val<60):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<55
  · exact covered51_55 j l low
  · exact covered55_60 j (by omega) h
private theorem covered60_64 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:60≤j.val) (h:j.val<64):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At060.case60
  · exact EarlyJoinBridgeHardFit7At060.case61
  · exact EarlyJoinBridgeHardFit7At060.case62
  · exact EarlyJoinBridgeHardFit7At060.case63
private theorem covered64_69 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:64≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit7At060.case64
  · exact EarlyJoinBridgeHardFit7At060.case65
  · exact EarlyJoinBridgeHardFit7At060.case66
  · exact EarlyJoinBridgeHardFit7At060.case67
  · exact EarlyJoinBridgeHardFit7At060.case68
private theorem covered60_69 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:60≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<64
  · exact covered60_64 j l low
  · exact covered64_69 j (by omega) h
private theorem covered51_69 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:51≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<60
  · exact covered51_60 j l low
  · exact covered60_69 j (by omega) h
private theorem covered34_69 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:34≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<51
  · exact covered34_51 j l low
  · exact covered51_69 j (by omega) h
private theorem covered0_69 (j:Fin EarlyJoinBridgeHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinBridgeHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<34
  · exact covered0_34 j l low
  · exact covered34_69 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed7.Required:=fun j=>covered0_69 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete7
end Z6969Source3024

-- Source: Research6969.PairReceipts254
section Z6969Source3025
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5080 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,2,21,some 24,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,7,surfaceIntersection⟩]
private theorem paid5080 : EarlyJoinBridgeStockPairs.checked rows5080 = true := by decide +kernel
theorem route5080 (i : Fin 20) : (rows5080.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5080 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3025

-- Source: Research6969.EarlyJoinBridgeHardFit8At000
section Z6969Source3026
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit8At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5080 3)
theorem case0: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5080 2)
theorem case1: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5080 1)
theorem case2: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5080 0)
theorem case3: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5060 19)
theorem case4: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5080 8)
theorem case5: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5080 7)
theorem case6: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5080 6)
theorem case7: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5080 5)
theorem case8: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5080 4)
theorem case9: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit8At000
end Z6969Source3026

-- Source: Research6969.PairReceipts255
section Z6969Source3027
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5100 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,57,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,7,markedIntersection⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,7,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,722,12,2,49,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test114],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,45,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,7,surfaceIntersection⟩]
private theorem paid5100 : EarlyJoinBridgeStockPairs.checked rows5100 = true := by decide +kernel
theorem route5100 (i : Fin 20) : (rows5100.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5100 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3027

-- Source: Research6969.EarlyJoinBridgeHardFit8At010
section Z6969Source3028
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit8At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5080 9)
theorem case10: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨28,32,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5080 14)
theorem case11: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5080 13)
theorem case12: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5080 12)
theorem case13: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5080 11)
theorem case14: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5080 10)
theorem case15: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5080 15)
theorem case16: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨33,40,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5100 1)
theorem case17: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5100 0)
theorem case18: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5080 19)
theorem case19: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit8At010
end Z6969Source3028

-- Source: Research6969.EarlyJoinBridgeHardFit8At020
section Z6969Source3029
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit8At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5080 18)
theorem case20: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5080 17)
theorem case21: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5080 16)
theorem case22: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5100 2)
theorem case23: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨41,49,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5100 9)
theorem case24: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5100 8)
theorem case25: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5100 7)
theorem case26: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5100 6)
theorem case27: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5100 5)
theorem case28: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5100 4)
theorem case29: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit8At020
end Z6969Source3029

-- Source: Research6969.PairReceipts256
section Z6969Source3030
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5120 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,722,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,7,⟨(.node 8052473072710244),.intersection,.impossible,300800⟩⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,300800,[EarlyJoinBridgeMeasuredChoices.test164,EarlyJoinBridgeMeasuredChoices.test165],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,7,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166,EarlyJoinBridgeMeasuredChoices.test167],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,17,some 20,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,13,some 16,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,9,some 12,0,none,257277,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩]
private theorem paid5120 : EarlyJoinBridgeStockPairs.checked rows5120 = true := by decide +kernel
theorem route5120 (i : Fin 20) : (rows5120.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5120 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3030

-- Source: Research6969.EarlyJoinBridgeHardFit8At030
section Z6969Source3031
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit8At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5100 3)
theorem case30: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,57,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5100 13)
theorem case31: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5100 12)
theorem case32: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5100 11)
theorem case33: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5100 10)
theorem case34: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5120 7)
theorem case35: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5120 6)
theorem case36: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5120 5)
theorem case37: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5120 4)
theorem case38: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5120 2)
private def leaf10 := (EarlyJoinBridgePairReceipts.route5120 3)
private def weight11 := EarlyJoinBridgePairRoute.weight 302577 leaf9 leaf10
theorem case39: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight11
end Research6969.EarlyJoinBridgeHardFit8At030
end Z6969Source3031
