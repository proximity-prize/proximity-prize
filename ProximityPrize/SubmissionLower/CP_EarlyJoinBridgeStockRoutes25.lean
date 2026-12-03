import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes24
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit6At010
section Z6969Source2984
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4540 17)
theorem case10: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4540 16)
theorem case11: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4540 15)
theorem case12: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4560 3)
theorem case13: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4560 2)
theorem case14: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4560 1)
theorem case15: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4560 0)
theorem case16: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4560 8)
theorem case17: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4560 7)
theorem case18: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4560 6)
theorem case19: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit6At010
end Z6969Source2984

-- Source: Research6969.PairReceipts231
section Z6969Source2985
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4620:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4620:(cell4620.cap (5:Fin 18)).grade<cell4620.lowerGrade-cell4620.off:=by decide +kernel
def cell4621:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4621:(cell4621.cap (5:Fin 18)).grade<cell4621.lowerGrade-cell4621.off:=by decide +kernel
def cell4622:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4622:(cell4622.cap (5:Fin 18)).grade<cell4622.lowerGrade-cell4622.off:=by decide +kernel
def cell4623:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4623:(cell4623.cap (5:Fin 18)).grade<cell4623.lowerGrade-cell4623.off:=by decide +kernel
def cell4624:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4624:(cell4624.cap (5:Fin 18)).grade<cell4624.lowerGrade-cell4624.off:=by decide +kernel
def cell4625:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4625:(cell4625.cap (5:Fin 18)).grade<cell4625.lowerGrade-cell4625.off:=by decide +kernel
def cell4626:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check4626:(cell4626.cap (5:Fin 18)).grade<cell4626.lowerGrade-cell4626.off:=by decide +kernel
def cell4627:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check4627:(cell4627.cap (5:Fin 18)).grade<cell4627.lowerGrade-cell4627.off:=by decide +kernel
def cell4628:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check4628:(cell4628.cap (5:Fin 18)).grade<cell4628.lowerGrade-cell4628.off:=by decide +kernel
def cell4629:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check4629:(cell4629.cap (5:Fin 18)).grade<cell4629.lowerGrade-cell4629.off:=by decide +kernel
def cell4630:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,57,some 57,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4630:(cell4630.cap (5:Fin 18)).grade<cell4630.lowerGrade-cell4630.off:=by decide +kernel
def cell4631:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,58,some 58,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4631:(cell4631.cap (5:Fin 18)).grade<cell4631.lowerGrade-cell4631.off:=by decide +kernel
def cell4632:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,59,some 59,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4632:(cell4632.cap (5:Fin 18)).grade<cell4632.lowerGrade-cell4632.off:=by decide +kernel
def cell4633:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,60,some 60,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4633:(cell4633.cap (5:Fin 18)).grade<cell4633.lowerGrade-cell4633.off:=by decide +kernel
def cell4634:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,61,some 61,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4634:(cell4634.cap (5:Fin 18)).grade<cell4634.lowerGrade-cell4634.off:=by decide +kernel
def cell4635:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,62,some 62,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4635:(cell4635.cap (5:Fin 18)).grade<cell4635.lowerGrade-cell4635.off:=by decide +kernel
def cell4636:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,63,some 63,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4636:(cell4636.cap (5:Fin 18)).grade<cell4636.lowerGrade-cell4636.off:=by decide +kernel
def cell4637:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,64,some 64,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4637:(cell4637.cap (5:Fin 18)).grade<cell4637.lowerGrade-cell4637.off:=by decide +kernel
private def rows4638 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,5,surfaceIntersection⟩]
private theorem paid4638 : EarlyJoinBridgeStockPairs.checked rows4638 = true := by decide +kernel
theorem route4638 (i : Fin 2) : (rows4638.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4638 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2985

-- Source: Research6969.PairReceipts232
section Z6969Source2986
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4640 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,41,some 48,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,57,some 60,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,5,⟨(.node 12060002413807701),.intersection,.impossible,290615⟩⟩,
  ⟨⟨50,63,10,2,57,some 59,0,none,290615,[EarlyJoinBridgeMeasuredChoices.test123],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,60,some 60,0,none,290615,[EarlyJoinBridgeMeasuredChoices.test83],[]⟩,5,markedIntersection⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,⟨(.node 8037848320214368),.intersection,.impossible,285167⟩⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,285167,[EarlyJoinBridgeMeasuredChoices.test104],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,5,surfaceIntersection⟩]
private theorem paid4640 : EarlyJoinBridgeStockPairs.checked rows4640 = true := by decide +kernel
theorem route4640 (i : Fin 21) : (rows4640.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4640 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2986

-- Source: Research6969.EarlyJoinBridgeHardFit6At020
section Z6969Source2987
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4560 5)
theorem case20: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4560 4)
theorem case21: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4560 12)
theorem case22: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4560 11)
theorem case23: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4560 10)
theorem case24: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4560 9)
theorem case25: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4640 2)
theorem case26: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4640 1)
theorem case27: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4640 0)
theorem case28: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4638 1)
theorem case29: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit6At020
end Z6969Source2987

-- Source: Research6969.PairReceipts229
section Z6969Source2988
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4580 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1774]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1775]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1776]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1777]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1778]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1779]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1780]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1781]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1782]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1783]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1785]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1786]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1787]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩,5,markedAxisIntersection⟩]
private theorem paid4580 : EarlyJoinBridgeStockPairs.checked rows4580 = true := by decide +kernel
theorem route4580 (i : Fin 20) : (rows4580.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4580 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2988

-- Source: Research6969.PairReceipts230
section Z6969Source2989
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4600 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩,5,markedAxisIntersection⟩]
private theorem paid4600 : EarlyJoinBridgeStockPairs.checked rows4600 = true := by decide +kernel
theorem route4600 (i : Fin 5) : (rows4600.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4600 i

def cell4605:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4605:(cell4605.cap (5:Fin 18)).grade<cell4605.lowerGrade-cell4605.off:=by decide +kernel
def cell4606:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4606:(cell4606.cap (5:Fin 18)).grade<cell4606.lowerGrade-cell4606.off:=by decide +kernel
def cell4607:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4607:(cell4607.cap (5:Fin 18)).grade<cell4607.lowerGrade-cell4607.off:=by decide +kernel
def cell4608:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4608:(cell4608.cap (5:Fin 18)).grade<cell4608.lowerGrade-cell4608.off:=by decide +kernel
def cell4609:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4609:(cell4609.cap (5:Fin 18)).grade<cell4609.lowerGrade-cell4609.off:=by decide +kernel
def cell4610:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4610:(cell4610.cap (5:Fin 18)).grade<cell4610.lowerGrade-cell4610.off:=by decide +kernel
def cell4611:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4611:(cell4611.cap (5:Fin 18)).grade<cell4611.lowerGrade-cell4611.off:=by decide +kernel
def cell4612:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4612:(cell4612.cap (5:Fin 18)).grade<cell4612.lowerGrade-cell4612.off:=by decide +kernel
def cell4613:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4613:(cell4613.cap (5:Fin 18)).grade<cell4613.lowerGrade-cell4613.off:=by decide +kernel
def cell4614:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4614:(cell4614.cap (5:Fin 18)).grade<cell4614.lowerGrade-cell4614.off:=by decide +kernel
def cell4615:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4615:(cell4615.cap (5:Fin 18)).grade<cell4615.lowerGrade-cell4615.off:=by decide +kernel
def cell4616:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4616:(cell4616.cap (5:Fin 18)).grade<cell4616.lowerGrade-cell4616.off:=by decide +kernel
def cell4617:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4617:(cell4617.cap (5:Fin 18)).grade<cell4617.lowerGrade-cell4617.off:=by decide +kernel
def cell4618:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4618:(cell4618.cap (5:Fin 18)).grade<cell4618.lowerGrade-cell4618.off:=by decide +kernel
def cell4619:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4619:(cell4619.cap (5:Fin 18)).grade<cell4619.lowerGrade-cell4619.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2989

-- Source: Research6969.PairReceipts233
section Z6969Source2990
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4660 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,19,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test843],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,52,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test69],[]⟩,5,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,654,12,2,51,some 51,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩]
private theorem paid4660 : EarlyJoinBridgeStockPairs.checked rows4660 = true := by decide +kernel
theorem route4660 (i : Fin 19) : (rows4660.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4660 i

def cell4670:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,52,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test116,EarlyJoinBridgeMeasuredChoices.test117],[]⟩
theorem check4670:(cell4670.cap (5:Fin 18)).grade<cell4670.lowerGrade-cell4670.off:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2990

-- Source: Research6969.EarlyJoinBridgeHardFit6At030
section Z6969Source2991
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4638 0)
theorem case30: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private theorem allAxes130:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨41,49,9,2,49,some 64⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinBridgePairReceipts.route4560 13),
    (EarlyJoinBridgePairReceipts.route4560 14),
    (EarlyJoinBridgePairReceipts.route4560 15),
    (EarlyJoinBridgePairReceipts.route4560 16),
    (EarlyJoinBridgePairReceipts.route4560 17),
    (EarlyJoinBridgePairReceipts.route4560 18),
    (EarlyJoinBridgePairReceipts.route4560 19),
    (EarlyJoinBridgePairReceipts.route4580 0),
    (EarlyJoinBridgePairReceipts.route4580 1),
    (EarlyJoinBridgePairReceipts.route4580 2),
    (EarlyJoinBridgePairReceipts.route4580 3),
    (EarlyJoinBridgePairReceipts.route4580 4),
    (EarlyJoinBridgePairReceipts.route4580 5),
    (EarlyJoinBridgePairReceipts.route4580 6),
    (EarlyJoinBridgePairReceipts.route4580 7),
    (EarlyJoinBridgePairReceipts.route4580 8),
    (EarlyJoinBridgePairReceipts.route4580 9),
    (EarlyJoinBridgePairReceipts.route4580 10),
    (EarlyJoinBridgePairReceipts.route4580 11),
    (EarlyJoinBridgePairReceipts.route4580 12),
    (EarlyJoinBridgePairReceipts.route4580 13),
    (EarlyJoinBridgePairReceipts.route4580 14),
    (EarlyJoinBridgePairReceipts.route4580 15),
    (EarlyJoinBridgePairReceipts.route4580 16),
    (EarlyJoinBridgePairReceipts.route4580 17),
    (EarlyJoinBridgePairReceipts.route4580 18),
    (EarlyJoinBridgePairReceipts.route4580 19),
    (EarlyJoinBridgePairReceipts.route4600 0),
    (EarlyJoinBridgePairReceipts.route4600 1),
    (EarlyJoinBridgePairReceipts.route4600 2),
    (EarlyJoinBridgePairReceipts.route4600 3),
    (EarlyJoinBridgePairReceipts.route4600 4),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4605 EarlyJoinBridgePairReceipts.check4605 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4606 EarlyJoinBridgePairReceipts.check4606 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4607 EarlyJoinBridgePairReceipts.check4607 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4608 EarlyJoinBridgePairReceipts.check4608 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4609 EarlyJoinBridgePairReceipts.check4609 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4610 EarlyJoinBridgePairReceipts.check4610 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4611 EarlyJoinBridgePairReceipts.check4611 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4612 EarlyJoinBridgePairReceipts.check4612 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4613 EarlyJoinBridgePairReceipts.check4613 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4614 EarlyJoinBridgePairReceipts.check4614 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4615 EarlyJoinBridgePairReceipts.check4615 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4616 EarlyJoinBridgePairReceipts.check4616 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4617 EarlyJoinBridgePairReceipts.check4617 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4618 EarlyJoinBridgePairReceipts.check4618 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4619 EarlyJoinBridgePairReceipts.check4619 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4620 EarlyJoinBridgePairReceipts.check4620 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4621 EarlyJoinBridgePairReceipts.check4621 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4622 EarlyJoinBridgePairReceipts.check4622 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4623 EarlyJoinBridgePairReceipts.check4623 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4624 EarlyJoinBridgePairReceipts.check4624 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4625 EarlyJoinBridgePairReceipts.check4625 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4626 EarlyJoinBridgePairReceipts.check4626 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4627 EarlyJoinBridgePairReceipts.check4627 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4628 EarlyJoinBridgePairReceipts.check4628 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4629 EarlyJoinBridgePairReceipts.check4629 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4630 EarlyJoinBridgePairReceipts.check4630 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4631 EarlyJoinBridgePairReceipts.check4631 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4632 EarlyJoinBridgePairReceipts.check4632 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4633 EarlyJoinBridgePairReceipts.check4633 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4634 EarlyJoinBridgePairReceipts.check4634 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4635 EarlyJoinBridgePairReceipts.check4635 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4636 EarlyJoinBridgePairReceipts.check4636 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4637 EarlyJoinBridgePairReceipts.check4637 (none),
    trivial⟩)
theorem case31: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ allAxes130
private def leaf131 := (EarlyJoinBridgePairReceipts.route4640 8)
theorem case32: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf131
private def leaf132 := (EarlyJoinBridgePairReceipts.route4640 7)
theorem case33: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf132
private def leaf133 := (EarlyJoinBridgePairReceipts.route4640 6)
theorem case34: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf133
private def leaf134 := (EarlyJoinBridgePairReceipts.route4640 5)
theorem case35: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf134
private def leaf135 := (EarlyJoinBridgePairReceipts.route4640 4)
theorem case36: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf135
private def leaf136 := (EarlyJoinBridgePairReceipts.route4640 3)
theorem case37: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf136
private def leaf137 := (EarlyJoinBridgePairReceipts.route4660 0)
theorem case38: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf137
private def leaf138 := (EarlyJoinBridgePairReceipts.route4640 20)
theorem case39: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf138
end Research6969.EarlyJoinBridgeHardFit6At030
end Z6969Source2991

-- Source: Research6969.EarlyJoinBridgeHardFit6At040
section Z6969Source2992
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4640 19)
theorem case40: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4640 18)
theorem case41: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4640 17)
theorem case42: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4640 16)
theorem case43: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4640 15)
theorem case44: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4640 14)
theorem case45: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4640 12)
private def leaf7 := (EarlyJoinBridgePairReceipts.route4640 13)
private def weight8 := EarlyJoinBridgePairRoute.weight 285167 leaf6 leaf7
theorem case46: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4640 9)
private def terminalLeaf7050 := (EarlyJoinBridgePairReceipts.route4640 10)
private def terminalLeaf7051 := (EarlyJoinBridgePairReceipts.route4640 11)
private def leaf10 := EarlyJoinBridgePairRoute.splitSeed 59 terminalLeaf7050 terminalLeaf7051
private def weight11 := EarlyJoinBridgePairRoute.weight 290615 leaf9 leaf10
theorem case47: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,57,some 60⟩:=EarlyJoinBridgePairRoute.start _ weight11
private def leaf12 := (EarlyJoinBridgePairReceipts.route4660 8)
theorem case48: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf12
private def leaf13 := (EarlyJoinBridgePairReceipts.route4660 7)
theorem case49: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf13
end Research6969.EarlyJoinBridgeHardFit6At040
end Z6969Source2992

-- Source: Research6969.PairReceipts244
section Z6969Source2993
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4880 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,39,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test47,EarlyJoinBridgeMeasuredChoices.test48],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,37,some 38,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,5,⟨(.node 25309255810936571),.intersection,.impossible,305310⟩⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,305310,[EarlyJoinBridgeMeasuredChoices.test276,EarlyJoinBridgeMeasuredChoices.test277],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,31,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test41,EarlyJoinBridgeMeasuredChoices.test42],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,29,some 30,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test37],[]⟩,5,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test168,EarlyJoinBridgeMeasuredChoices.test169],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,5,⟨(.node 8066455423319456),.intersection,.impossible,303376⟩⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,303376,[EarlyJoinBridgeMeasuredChoices.test167,EarlyJoinBridgeMeasuredChoices.test172],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,24,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test32,EarlyJoinBridgeMeasuredChoices.test34],[]⟩,5,⟨(.node 8075014212150647),.intersection,.impossible,304116⟩⟩,
  ⟨⟨64,654,12,2,24,some 24,0,none,304116,[EarlyJoinBridgeMeasuredChoices.test216,EarlyJoinBridgeMeasuredChoices.test217],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,23,some 23,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29,EarlyJoinBridgeMeasuredChoices.test32],[]⟩,5,⟨(.node 12169361715993978),.intersection,.impossible,305769⟩⟩,
  ⟨⟨64,654,12,2,23,some 23,0,none,305769,[EarlyJoinBridgeMeasuredChoices.test216,EarlyJoinBridgeMeasuredChoices.test312],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257277,[],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257277,[],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,9,some 12,0,none,257277,[],[]⟩,5,surfaceWhole⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257277,[],[]⟩,6,surfaceIntersection⟩]
private theorem paid4880 : EarlyJoinBridgeStockPairs.checked rows4880 = true := by decide +kernel
theorem route4880 (i : Fin 20) : (rows4880.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4880 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2993

-- Source: Research6969.EarlyJoinBridgeHardFit6At050
section Z6969Source2994
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4660 6)
theorem case50: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,17,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4660 5)
theorem case51: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,19,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4660 4)
theorem case52: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4660 3)
theorem case53: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4660 2)
theorem case54: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4660 1)
theorem case55: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4880 17)
theorem case56: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4880 16)
theorem case57: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4880 15)
theorem case58: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4880 14)
theorem case59: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit6At050
end Z6969Source2994

-- Source: Research6969.PairReceipts243
section Z6969Source2995
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4860:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4860:(cell4860.cap (5:Fin 18)).grade<cell4860.lowerGrade-cell4860.off:=by decide +kernel
def cell4861:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4861:(cell4861.cap (5:Fin 18)).grade<cell4861.lowerGrade-cell4861.off:=by decide +kernel
def cell4862:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4862:(cell4862.cap (5:Fin 18)).grade<cell4862.lowerGrade-cell4862.off:=by decide +kernel
def cell4863:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4863:(cell4863.cap (5:Fin 18)).grade<cell4863.lowerGrade-cell4863.off:=by decide +kernel
def cell4864:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4864:(cell4864.cap (5:Fin 18)).grade<cell4864.lowerGrade-cell4864.off:=by decide +kernel
def cell4865:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4865:(cell4865.cap (5:Fin 18)).grade<cell4865.lowerGrade-cell4865.off:=by decide +kernel
def cell4866:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4866:(cell4866.cap (5:Fin 18)).grade<cell4866.lowerGrade-cell4866.off:=by decide +kernel
def cell4867:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4867:(cell4867.cap (5:Fin 18)).grade<cell4867.lowerGrade-cell4867.off:=by decide +kernel
def cell4868:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4868:(cell4868.cap (5:Fin 18)).grade<cell4868.lowerGrade-cell4868.off:=by decide +kernel
def cell4869:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4869:(cell4869.cap (5:Fin 18)).grade<cell4869.lowerGrade-cell4869.off:=by decide +kernel
def cell4870:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4870:(cell4870.cap (5:Fin 18)).grade<cell4870.lowerGrade-cell4870.off:=by decide +kernel
def cell4871:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4871:(cell4871.cap (5:Fin 18)).grade<cell4871.lowerGrade-cell4871.off:=by decide +kernel
def cell4872:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4872:(cell4872.cap (5:Fin 18)).grade<cell4872.lowerGrade-cell4872.off:=by decide +kernel
private def rows4873 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,47,some 47,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test57,EarlyJoinBridgeMeasuredChoices.test58],[]⟩,5,⟨(.node 16101356789184072),.intersection,.impossible,300204⟩⟩,
  ⟨⟨64,654,12,2,47,some 47,0,some 17,300204,[EarlyJoinBridgeMeasuredChoices.test163],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,47,some 47,18,some 27,300204,[EarlyJoinBridgeMeasuredChoices.test163],[EarlyJoinBridgeAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,47,some 47,28,some 47,300204,[],[EarlyJoinBridgeAxisChoices.test1791]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,45,some 46,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,43,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test51,EarlyJoinBridgeMeasuredChoices.test52],[]⟩,5,⟨(.node 8042552035299629),.intersection,.impossible,294050⟩⟩,
  ⟨⟨64,654,12,2,43,some 44,0,none,294050,[EarlyJoinBridgeMeasuredChoices.test141,EarlyJoinBridgeMeasuredChoices.test142],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,41,some 42,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,5,⟨(.node 8043616361981557),.intersection,.impossible,295323⟩⟩,
  ⟨⟨64,654,12,2,41,some 42,0,none,295323,[EarlyJoinBridgeMeasuredChoices.test124,EarlyJoinBridgeMeasuredChoices.test144],[]⟩,5,surfaceWhole⟩]
private theorem paid4873 : EarlyJoinBridgeStockPairs.checked rows4873 = true := by decide +kernel
theorem route4873 (i : Fin 9) : (rows4873.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4873 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2995

-- Source: Research6969.EarlyJoinBridgeHardFit6At060
section Z6969Source2996
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4880 12)
private def leaf1 := (EarlyJoinBridgePairReceipts.route4880 13)
private def weight2 := EarlyJoinBridgePairRoute.weight 305769 leaf0 leaf1
theorem case60: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,23,some 23⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4880 10)
private def leaf4 := (EarlyJoinBridgePairReceipts.route4880 11)
private def weight5 := EarlyJoinBridgePairRoute.weight 304116 leaf3 leaf4
theorem case61: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,24,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4880 8)
private def leaf7 := (EarlyJoinBridgePairReceipts.route4880 9)
private def weight8 := EarlyJoinBridgePairRoute.weight 303376 leaf6 leaf7
theorem case62: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4880 6)
private def leaf10 := (EarlyJoinBridgePairReceipts.route4880 7)
private def weight11 := EarlyJoinBridgePairRoute.weight 302577 leaf9 leaf10
theorem case63: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight11
private def leaf12 := (EarlyJoinBridgePairReceipts.route4880 5)
theorem case64: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,29,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf12
private def leaf13 := (EarlyJoinBridgePairReceipts.route4880 4)
theorem case65: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf13
private def leaf14 := (EarlyJoinBridgePairReceipts.route4880 2)
private def leaf15 := (EarlyJoinBridgePairReceipts.route4880 3)
private def weight16 := EarlyJoinBridgePairRoute.weight 305310 leaf14 leaf15
theorem case66: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ weight16
private def leaf17 := (EarlyJoinBridgePairReceipts.route4880 1)
theorem case67: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,37,some 38⟩:=EarlyJoinBridgePairRoute.start _ leaf17
private def leaf18 := (EarlyJoinBridgePairReceipts.route4880 0)
theorem case68: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,39,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf18
private def leaf19 := (EarlyJoinBridgePairReceipts.route4873 7)
private def leaf20 := (EarlyJoinBridgePairReceipts.route4873 8)
private def weight21 := EarlyJoinBridgePairRoute.weight 295323 leaf19 leaf20
theorem case69: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,41,some 42⟩:=EarlyJoinBridgePairRoute.start _ weight21
end Research6969.EarlyJoinBridgeHardFit6At060
end Z6969Source2996

-- Source: Research6969.PairReceipts234
section Z6969Source2997
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4680 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,51,some 51,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1778]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1779]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1780]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4680 : EarlyJoinBridgeStockPairs.checked rows4680 = true := by decide +kernel
theorem route4680 (i : Fin 12) : (rows4680.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4680 i

def cell4692:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4692:(cell4692.cap (5:Fin 18)).grade<cell4692.lowerGrade-cell4692.off:=by decide +kernel
def cell4693:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4693:(cell4693.cap (5:Fin 18)).grade<cell4693.lowerGrade-cell4693.off:=by decide +kernel
def cell4694:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4694:(cell4694.cap (5:Fin 18)).grade<cell4694.lowerGrade-cell4694.off:=by decide +kernel
def cell4695:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4695:(cell4695.cap (5:Fin 18)).grade<cell4695.lowerGrade-cell4695.off:=by decide +kernel
def cell4696:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4696:(cell4696.cap (5:Fin 18)).grade<cell4696.lowerGrade-cell4696.off:=by decide +kernel
def cell4697:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4697:(cell4697.cap (5:Fin 18)).grade<cell4697.lowerGrade-cell4697.off:=by decide +kernel
def cell4698:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4698:(cell4698.cap (5:Fin 18)).grade<cell4698.lowerGrade-cell4698.off:=by decide +kernel
def cell4699:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4699:(cell4699.cap (5:Fin 18)).grade<cell4699.lowerGrade-cell4699.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2997

-- Source: Research6969.PairReceipts235
section Z6969Source2998
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4700:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4700:(cell4700.cap (5:Fin 18)).grade<cell4700.lowerGrade-cell4700.off:=by decide +kernel
def cell4701:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4701:(cell4701.cap (5:Fin 18)).grade<cell4701.lowerGrade-cell4701.off:=by decide +kernel
def cell4702:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4702:(cell4702.cap (5:Fin 18)).grade<cell4702.lowerGrade-cell4702.off:=by decide +kernel
def cell4703:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4703:(cell4703.cap (5:Fin 18)).grade<cell4703.lowerGrade-cell4703.off:=by decide +kernel
def cell4704:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4704:(cell4704.cap (5:Fin 18)).grade<cell4704.lowerGrade-cell4704.off:=by decide +kernel
def cell4705:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4705:(cell4705.cap (5:Fin 18)).grade<cell4705.lowerGrade-cell4705.off:=by decide +kernel
def cell4706:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4706:(cell4706.cap (5:Fin 18)).grade<cell4706.lowerGrade-cell4706.off:=by decide +kernel
def cell4707:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4707:(cell4707.cap (5:Fin 18)).grade<cell4707.lowerGrade-cell4707.off:=by decide +kernel
def cell4708:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4708:(cell4708.cap (5:Fin 18)).grade<cell4708.lowerGrade-cell4708.off:=by decide +kernel
def cell4709:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4709:(cell4709.cap (5:Fin 18)).grade<cell4709.lowerGrade-cell4709.off:=by decide +kernel
def cell4710:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4710:(cell4710.cap (5:Fin 18)).grade<cell4710.lowerGrade-cell4710.off:=by decide +kernel
def cell4711:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4711:(cell4711.cap (5:Fin 18)).grade<cell4711.lowerGrade-cell4711.off:=by decide +kernel
def cell4712:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4712:(cell4712.cap (5:Fin 18)).grade<cell4712.lowerGrade-cell4712.off:=by decide +kernel
def cell4713:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4713:(cell4713.cap (5:Fin 18)).grade<cell4713.lowerGrade-cell4713.off:=by decide +kernel
def cell4714:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4714:(cell4714.cap (5:Fin 18)).grade<cell4714.lowerGrade-cell4714.off:=by decide +kernel
def cell4715:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4715:(cell4715.cap (5:Fin 18)).grade<cell4715.lowerGrade-cell4715.off:=by decide +kernel
def cell4716:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4716:(cell4716.cap (5:Fin 18)).grade<cell4716.lowerGrade-cell4716.off:=by decide +kernel
def cell4717:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4717:(cell4717.cap (5:Fin 18)).grade<cell4717.lowerGrade-cell4717.off:=by decide +kernel
def cell4718:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4718:(cell4718.cap (5:Fin 18)).grade<cell4718.lowerGrade-cell4718.off:=by decide +kernel
def cell4719:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4719:(cell4719.cap (5:Fin 18)).grade<cell4719.lowerGrade-cell4719.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2998

-- Source: Research6969.PairReceipts236
section Z6969Source2999
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4720:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4720:(cell4720.cap (5:Fin 18)).grade<cell4720.lowerGrade-cell4720.off:=by decide +kernel
def cell4721:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4721:(cell4721.cap (5:Fin 18)).grade<cell4721.lowerGrade-cell4721.off:=by decide +kernel
def cell4722:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4722:(cell4722.cap (5:Fin 18)).grade<cell4722.lowerGrade-cell4722.off:=by decide +kernel
private def rows4723 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1778]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1779]⟩,5,separateWhole⟩]
private theorem paid4723 : EarlyJoinBridgeStockPairs.checked rows4723 = true := by decide +kernel
theorem route4723 (i : Fin 17) : (rows4723.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4723 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2999

-- Source: Research6969.PairReceipts237
section Z6969Source3000
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4740 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1780]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4740 : EarlyJoinBridgeStockPairs.checked rows4740 = true := by decide +kernel
theorem route4740 (i : Fin 4) : (rows4740.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4740 i

def cell4744:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4744:(cell4744.cap (5:Fin 18)).grade<cell4744.lowerGrade-cell4744.off:=by decide +kernel
def cell4745:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4745:(cell4745.cap (5:Fin 18)).grade<cell4745.lowerGrade-cell4745.off:=by decide +kernel
def cell4746:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4746:(cell4746.cap (5:Fin 18)).grade<cell4746.lowerGrade-cell4746.off:=by decide +kernel
def cell4747:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4747:(cell4747.cap (5:Fin 18)).grade<cell4747.lowerGrade-cell4747.off:=by decide +kernel
def cell4748:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4748:(cell4748.cap (5:Fin 18)).grade<cell4748.lowerGrade-cell4748.off:=by decide +kernel
def cell4749:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4749:(cell4749.cap (5:Fin 18)).grade<cell4749.lowerGrade-cell4749.off:=by decide +kernel
def cell4750:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4750:(cell4750.cap (5:Fin 18)).grade<cell4750.lowerGrade-cell4750.off:=by decide +kernel
def cell4751:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4751:(cell4751.cap (5:Fin 18)).grade<cell4751.lowerGrade-cell4751.off:=by decide +kernel
def cell4752:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4752:(cell4752.cap (5:Fin 18)).grade<cell4752.lowerGrade-cell4752.off:=by decide +kernel
def cell4753:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4753:(cell4753.cap (5:Fin 18)).grade<cell4753.lowerGrade-cell4753.off:=by decide +kernel
def cell4754:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4754:(cell4754.cap (5:Fin 18)).grade<cell4754.lowerGrade-cell4754.off:=by decide +kernel
def cell4755:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4755:(cell4755.cap (5:Fin 18)).grade<cell4755.lowerGrade-cell4755.off:=by decide +kernel
def cell4756:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4756:(cell4756.cap (5:Fin 18)).grade<cell4756.lowerGrade-cell4756.off:=by decide +kernel
def cell4757:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4757:(cell4757.cap (5:Fin 18)).grade<cell4757.lowerGrade-cell4757.off:=by decide +kernel
def cell4758:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4758:(cell4758.cap (5:Fin 18)).grade<cell4758.lowerGrade-cell4758.off:=by decide +kernel
def cell4759:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4759:(cell4759.cap (5:Fin 18)).grade<cell4759.lowerGrade-cell4759.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3000

-- Source: Research6969.PairReceipts238
section Z6969Source3001
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4760:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4760:(cell4760.cap (5:Fin 18)).grade<cell4760.lowerGrade-cell4760.off:=by decide +kernel
def cell4761:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4761:(cell4761.cap (5:Fin 18)).grade<cell4761.lowerGrade-cell4761.off:=by decide +kernel
def cell4762:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4762:(cell4762.cap (5:Fin 18)).grade<cell4762.lowerGrade-cell4762.off:=by decide +kernel
def cell4763:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4763:(cell4763.cap (5:Fin 18)).grade<cell4763.lowerGrade-cell4763.off:=by decide +kernel
def cell4764:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4764:(cell4764.cap (5:Fin 18)).grade<cell4764.lowerGrade-cell4764.off:=by decide +kernel
def cell4765:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4765:(cell4765.cap (5:Fin 18)).grade<cell4765.lowerGrade-cell4765.off:=by decide +kernel
def cell4766:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4766:(cell4766.cap (5:Fin 18)).grade<cell4766.lowerGrade-cell4766.off:=by decide +kernel
def cell4767:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4767:(cell4767.cap (5:Fin 18)).grade<cell4767.lowerGrade-cell4767.off:=by decide +kernel
def cell4768:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4768:(cell4768.cap (5:Fin 18)).grade<cell4768.lowerGrade-cell4768.off:=by decide +kernel
def cell4769:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4769:(cell4769.cap (5:Fin 18)).grade<cell4769.lowerGrade-cell4769.off:=by decide +kernel
def cell4770:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4770:(cell4770.cap (5:Fin 18)).grade<cell4770.lowerGrade-cell4770.off:=by decide +kernel
def cell4771:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4771:(cell4771.cap (5:Fin 18)).grade<cell4771.lowerGrade-cell4771.off:=by decide +kernel
def cell4772:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4772:(cell4772.cap (5:Fin 18)).grade<cell4772.lowerGrade-cell4772.off:=by decide +kernel
def cell4773:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4773:(cell4773.cap (5:Fin 18)).grade<cell4773.lowerGrade-cell4773.off:=by decide +kernel
private def rows4774 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 49,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩]
private theorem paid4774 : EarlyJoinBridgeStockPairs.checked rows4774 = true := by decide +kernel
theorem route4774 (i : Fin 6) : (rows4774.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4774 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3001

-- Source: Research6969.PairReceipts239
section Z6969Source3002
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4780 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 49,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1778]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1779]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1780]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4780 : EarlyJoinBridgeStockPairs.checked rows4780 = true := by decide +kernel
theorem route4780 (i : Fin 15) : (rows4780.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4780 i

def cell4795:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4795:(cell4795.cap (5:Fin 18)).grade<cell4795.lowerGrade-cell4795.off:=by decide +kernel
def cell4796:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4796:(cell4796.cap (5:Fin 18)).grade<cell4796.lowerGrade-cell4796.off:=by decide +kernel
def cell4797:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4797:(cell4797.cap (5:Fin 18)).grade<cell4797.lowerGrade-cell4797.off:=by decide +kernel
def cell4798:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4798:(cell4798.cap (5:Fin 18)).grade<cell4798.lowerGrade-cell4798.off:=by decide +kernel
def cell4799:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4799:(cell4799.cap (5:Fin 18)).grade<cell4799.lowerGrade-cell4799.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3002

-- Source: Research6969.PairReceipts240
section Z6969Source3003
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4800:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4800:(cell4800.cap (5:Fin 18)).grade<cell4800.lowerGrade-cell4800.off:=by decide +kernel
def cell4801:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4801:(cell4801.cap (5:Fin 18)).grade<cell4801.lowerGrade-cell4801.off:=by decide +kernel
def cell4802:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4802:(cell4802.cap (5:Fin 18)).grade<cell4802.lowerGrade-cell4802.off:=by decide +kernel
def cell4803:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4803:(cell4803.cap (5:Fin 18)).grade<cell4803.lowerGrade-cell4803.off:=by decide +kernel
def cell4804:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4804:(cell4804.cap (5:Fin 18)).grade<cell4804.lowerGrade-cell4804.off:=by decide +kernel
def cell4805:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4805:(cell4805.cap (5:Fin 18)).grade<cell4805.lowerGrade-cell4805.off:=by decide +kernel
def cell4806:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4806:(cell4806.cap (5:Fin 18)).grade<cell4806.lowerGrade-cell4806.off:=by decide +kernel
def cell4807:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4807:(cell4807.cap (5:Fin 18)).grade<cell4807.lowerGrade-cell4807.off:=by decide +kernel
def cell4808:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4808:(cell4808.cap (5:Fin 18)).grade<cell4808.lowerGrade-cell4808.off:=by decide +kernel
def cell4809:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4809:(cell4809.cap (5:Fin 18)).grade<cell4809.lowerGrade-cell4809.off:=by decide +kernel
def cell4810:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4810:(cell4810.cap (5:Fin 18)).grade<cell4810.lowerGrade-cell4810.off:=by decide +kernel
def cell4811:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4811:(cell4811.cap (5:Fin 18)).grade<cell4811.lowerGrade-cell4811.off:=by decide +kernel
def cell4812:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4812:(cell4812.cap (5:Fin 18)).grade<cell4812.lowerGrade-cell4812.off:=by decide +kernel
def cell4813:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4813:(cell4813.cap (5:Fin 18)).grade<cell4813.lowerGrade-cell4813.off:=by decide +kernel
def cell4814:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4814:(cell4814.cap (5:Fin 18)).grade<cell4814.lowerGrade-cell4814.off:=by decide +kernel
def cell4815:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4815:(cell4815.cap (5:Fin 18)).grade<cell4815.lowerGrade-cell4815.off:=by decide +kernel
def cell4816:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4816:(cell4816.cap (5:Fin 18)).grade<cell4816.lowerGrade-cell4816.off:=by decide +kernel
def cell4817:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4817:(cell4817.cap (5:Fin 18)).grade<cell4817.lowerGrade-cell4817.off:=by decide +kernel
def cell4818:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4818:(cell4818.cap (5:Fin 18)).grade<cell4818.lowerGrade-cell4818.off:=by decide +kernel
def cell4819:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4819:(cell4819.cap (5:Fin 18)).grade<cell4819.lowerGrade-cell4819.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3003

-- Source: Research6969.PairReceipts241
section Z6969Source3004
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4820:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4820:(cell4820.cap (5:Fin 18)).grade<cell4820.lowerGrade-cell4820.off:=by decide +kernel
def cell4821:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4821:(cell4821.cap (5:Fin 18)).grade<cell4821.lowerGrade-cell4821.off:=by decide +kernel
def cell4822:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4822:(cell4822.cap (5:Fin 18)).grade<cell4822.lowerGrade-cell4822.off:=by decide +kernel
def cell4823:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,49,some 49,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4823:(cell4823.cap (5:Fin 18)).grade<cell4823.lowerGrade-cell4823.off:=by decide +kernel
private def rows4824 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,48,some 48,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1778]⟩,5,separateWhole⟩]
private theorem paid4824 : EarlyJoinBridgeStockPairs.checked rows4824 = true := by decide +kernel
theorem route4824 (i : Fin 16) : (rows4824.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4824 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3004

-- Source: Research6969.PairReceipts242
section Z6969Source3005
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4840 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,48,some 48,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1779]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1780]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4840 : EarlyJoinBridgeStockPairs.checked rows4840 = true := by decide +kernel
theorem route4840 (i : Fin 5) : (rows4840.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4840 i

def cell4845:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4845:(cell4845.cap (5:Fin 18)).grade<cell4845.lowerGrade-cell4845.off:=by decide +kernel
def cell4846:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4846:(cell4846.cap (5:Fin 18)).grade<cell4846.lowerGrade-cell4846.off:=by decide +kernel
def cell4847:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4847:(cell4847.cap (5:Fin 18)).grade<cell4847.lowerGrade-cell4847.off:=by decide +kernel
def cell4848:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4848:(cell4848.cap (5:Fin 18)).grade<cell4848.lowerGrade-cell4848.off:=by decide +kernel
def cell4849:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4849:(cell4849.cap (5:Fin 18)).grade<cell4849.lowerGrade-cell4849.off:=by decide +kernel
def cell4850:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4850:(cell4850.cap (5:Fin 18)).grade<cell4850.lowerGrade-cell4850.off:=by decide +kernel
def cell4851:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4851:(cell4851.cap (5:Fin 18)).grade<cell4851.lowerGrade-cell4851.off:=by decide +kernel
def cell4852:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4852:(cell4852.cap (5:Fin 18)).grade<cell4852.lowerGrade-cell4852.off:=by decide +kernel
def cell4853:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4853:(cell4853.cap (5:Fin 18)).grade<cell4853.lowerGrade-cell4853.off:=by decide +kernel
def cell4854:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4854:(cell4854.cap (5:Fin 18)).grade<cell4854.lowerGrade-cell4854.off:=by decide +kernel
def cell4855:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4855:(cell4855.cap (5:Fin 18)).grade<cell4855.lowerGrade-cell4855.off:=by decide +kernel
def cell4856:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4856:(cell4856.cap (5:Fin 18)).grade<cell4856.lowerGrade-cell4856.off:=by decide +kernel
def cell4857:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4857:(cell4857.cap (5:Fin 18)).grade<cell4857.lowerGrade-cell4857.off:=by decide +kernel
def cell4858:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4858:(cell4858.cap (5:Fin 18)).grade<cell4858.lowerGrade-cell4858.off:=by decide +kernel
def cell4859:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,48,some 48,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test61],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4859:(cell4859.cap (5:Fin 18)).grade<cell4859.lowerGrade-cell4859.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3005

-- Source: Research6969.EarlyJoinBridgeHardFit6At070
section Z6969Source3006
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4873 5)
private def leaf1 := (EarlyJoinBridgePairReceipts.route4873 6)
private def weight2 := EarlyJoinBridgePairRoute.weight 294050 leaf0 leaf1
theorem case70: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,43,some 44⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4873 4)
theorem case71: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,45,some 46⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4873 0)
private def terminalLeaf7020 := (EarlyJoinBridgePairReceipts.route4873 1)
private def terminalLeaf7021 := (EarlyJoinBridgePairReceipts.route4873 2)
private def terminalLeaf7022 := (EarlyJoinBridgePairReceipts.route4873 3)
private theorem leaf5:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,47,some 47⟩,0,none,300204,none⟩:=(EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axis 17 terminalLeaf7020 (EarlyJoinBridgePairRoute.axis 27 terminalLeaf7021 terminalLeaf7022)))
private def weight6 := EarlyJoinBridgePairRoute.weight 300204 leaf4 leaf5
theorem case72: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,47,some 47⟩:=EarlyJoinBridgePairRoute.start _ weight6
private theorem allAxes104:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,48,some 48⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 48 ⟨
    (EarlyJoinBridgePairReceipts.route4824 0),
    (EarlyJoinBridgePairReceipts.route4824 1),
    (EarlyJoinBridgePairReceipts.route4824 2),
    (EarlyJoinBridgePairReceipts.route4824 3),
    (EarlyJoinBridgePairReceipts.route4824 4),
    (EarlyJoinBridgePairReceipts.route4824 5),
    (EarlyJoinBridgePairReceipts.route4824 6),
    (EarlyJoinBridgePairReceipts.route4824 7),
    (EarlyJoinBridgePairReceipts.route4824 8),
    (EarlyJoinBridgePairReceipts.route4824 9),
    (EarlyJoinBridgePairReceipts.route4824 10),
    (EarlyJoinBridgePairReceipts.route4824 11),
    (EarlyJoinBridgePairReceipts.route4824 12),
    (EarlyJoinBridgePairReceipts.route4824 13),
    (EarlyJoinBridgePairReceipts.route4824 14),
    (EarlyJoinBridgePairReceipts.route4824 15),
    (EarlyJoinBridgePairReceipts.route4840 0),
    (EarlyJoinBridgePairReceipts.route4840 1),
    (EarlyJoinBridgePairReceipts.route4840 2),
    (EarlyJoinBridgePairReceipts.route4840 3),
    (EarlyJoinBridgePairReceipts.route4840 4),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4845 EarlyJoinBridgePairReceipts.check4845 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4846 EarlyJoinBridgePairReceipts.check4846 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4847 EarlyJoinBridgePairReceipts.check4847 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4848 EarlyJoinBridgePairReceipts.check4848 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4849 EarlyJoinBridgePairReceipts.check4849 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4850 EarlyJoinBridgePairReceipts.check4850 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4851 EarlyJoinBridgePairReceipts.check4851 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4852 EarlyJoinBridgePairReceipts.check4852 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4853 EarlyJoinBridgePairReceipts.check4853 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4854 EarlyJoinBridgePairReceipts.check4854 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4855 EarlyJoinBridgePairReceipts.check4855 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4856 EarlyJoinBridgePairReceipts.check4856 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4857 EarlyJoinBridgePairReceipts.check4857 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4858 EarlyJoinBridgePairReceipts.check4858 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4859 EarlyJoinBridgePairReceipts.check4859 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4860 EarlyJoinBridgePairReceipts.check4860 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4861 EarlyJoinBridgePairReceipts.check4861 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4862 EarlyJoinBridgePairReceipts.check4862 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4863 EarlyJoinBridgePairReceipts.check4863 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4864 EarlyJoinBridgePairReceipts.check4864 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4865 EarlyJoinBridgePairReceipts.check4865 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4866 EarlyJoinBridgePairReceipts.check4866 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4867 EarlyJoinBridgePairReceipts.check4867 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4868 EarlyJoinBridgePairReceipts.check4868 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4869 EarlyJoinBridgePairReceipts.check4869 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4870 EarlyJoinBridgePairReceipts.check4870 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4871 EarlyJoinBridgePairReceipts.check4871 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4872 EarlyJoinBridgePairReceipts.check4872 (none),
    trivial⟩)
theorem case73: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,48,some 48⟩:=EarlyJoinBridgePairRoute.start _ allAxes104
private theorem allAxes204:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,49,some 49⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 49 ⟨
    (EarlyJoinBridgePairReceipts.route4774 0),
    (EarlyJoinBridgePairReceipts.route4774 1),
    (EarlyJoinBridgePairReceipts.route4774 2),
    (EarlyJoinBridgePairReceipts.route4774 3),
    (EarlyJoinBridgePairReceipts.route4774 4),
    (EarlyJoinBridgePairReceipts.route4774 5),
    (EarlyJoinBridgePairReceipts.route4780 0),
    (EarlyJoinBridgePairReceipts.route4780 1),
    (EarlyJoinBridgePairReceipts.route4780 2),
    (EarlyJoinBridgePairReceipts.route4780 3),
    (EarlyJoinBridgePairReceipts.route4780 4),
    (EarlyJoinBridgePairReceipts.route4780 5),
    (EarlyJoinBridgePairReceipts.route4780 6),
    (EarlyJoinBridgePairReceipts.route4780 7),
    (EarlyJoinBridgePairReceipts.route4780 8),
    (EarlyJoinBridgePairReceipts.route4780 9),
    (EarlyJoinBridgePairReceipts.route4780 10),
    (EarlyJoinBridgePairReceipts.route4780 11),
    (EarlyJoinBridgePairReceipts.route4780 12),
    (EarlyJoinBridgePairReceipts.route4780 13),
    (EarlyJoinBridgePairReceipts.route4780 14),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4795 EarlyJoinBridgePairReceipts.check4795 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4796 EarlyJoinBridgePairReceipts.check4796 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4797 EarlyJoinBridgePairReceipts.check4797 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4798 EarlyJoinBridgePairReceipts.check4798 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4799 EarlyJoinBridgePairReceipts.check4799 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4800 EarlyJoinBridgePairReceipts.check4800 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4801 EarlyJoinBridgePairReceipts.check4801 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4802 EarlyJoinBridgePairReceipts.check4802 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4803 EarlyJoinBridgePairReceipts.check4803 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4804 EarlyJoinBridgePairReceipts.check4804 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4805 EarlyJoinBridgePairReceipts.check4805 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4806 EarlyJoinBridgePairReceipts.check4806 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4807 EarlyJoinBridgePairReceipts.check4807 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4808 EarlyJoinBridgePairReceipts.check4808 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4809 EarlyJoinBridgePairReceipts.check4809 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4810 EarlyJoinBridgePairReceipts.check4810 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4811 EarlyJoinBridgePairReceipts.check4811 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4812 EarlyJoinBridgePairReceipts.check4812 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4813 EarlyJoinBridgePairReceipts.check4813 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4814 EarlyJoinBridgePairReceipts.check4814 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4815 EarlyJoinBridgePairReceipts.check4815 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4816 EarlyJoinBridgePairReceipts.check4816 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4817 EarlyJoinBridgePairReceipts.check4817 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4818 EarlyJoinBridgePairReceipts.check4818 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4819 EarlyJoinBridgePairReceipts.check4819 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4820 EarlyJoinBridgePairReceipts.check4820 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4821 EarlyJoinBridgePairReceipts.check4821 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4822 EarlyJoinBridgePairReceipts.check4822 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4823 EarlyJoinBridgePairReceipts.check4823 (none),
    trivial⟩)
theorem case74: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,49,some 49⟩:=EarlyJoinBridgePairRoute.start _ allAxes204
private theorem allAxes306:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,50,some 50⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinBridgePairReceipts.route4723 0),
    (EarlyJoinBridgePairReceipts.route4723 1),
    (EarlyJoinBridgePairReceipts.route4723 2),
    (EarlyJoinBridgePairReceipts.route4723 3),
    (EarlyJoinBridgePairReceipts.route4723 4),
    (EarlyJoinBridgePairReceipts.route4723 5),
    (EarlyJoinBridgePairReceipts.route4723 6),
    (EarlyJoinBridgePairReceipts.route4723 7),
    (EarlyJoinBridgePairReceipts.route4723 8),
    (EarlyJoinBridgePairReceipts.route4723 9),
    (EarlyJoinBridgePairReceipts.route4723 10),
    (EarlyJoinBridgePairReceipts.route4723 11),
    (EarlyJoinBridgePairReceipts.route4723 12),
    (EarlyJoinBridgePairReceipts.route4723 13),
    (EarlyJoinBridgePairReceipts.route4723 14),
    (EarlyJoinBridgePairReceipts.route4723 15),
    (EarlyJoinBridgePairReceipts.route4723 16),
    (EarlyJoinBridgePairReceipts.route4740 0),
    (EarlyJoinBridgePairReceipts.route4740 1),
    (EarlyJoinBridgePairReceipts.route4740 2),
    (EarlyJoinBridgePairReceipts.route4740 3),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4744 EarlyJoinBridgePairReceipts.check4744 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4745 EarlyJoinBridgePairReceipts.check4745 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4746 EarlyJoinBridgePairReceipts.check4746 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4747 EarlyJoinBridgePairReceipts.check4747 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4748 EarlyJoinBridgePairReceipts.check4748 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4749 EarlyJoinBridgePairReceipts.check4749 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4750 EarlyJoinBridgePairReceipts.check4750 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4751 EarlyJoinBridgePairReceipts.check4751 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4752 EarlyJoinBridgePairReceipts.check4752 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4753 EarlyJoinBridgePairReceipts.check4753 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4754 EarlyJoinBridgePairReceipts.check4754 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4755 EarlyJoinBridgePairReceipts.check4755 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4756 EarlyJoinBridgePairReceipts.check4756 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4757 EarlyJoinBridgePairReceipts.check4757 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4758 EarlyJoinBridgePairReceipts.check4758 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4759 EarlyJoinBridgePairReceipts.check4759 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4760 EarlyJoinBridgePairReceipts.check4760 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4761 EarlyJoinBridgePairReceipts.check4761 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4762 EarlyJoinBridgePairReceipts.check4762 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4763 EarlyJoinBridgePairReceipts.check4763 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4764 EarlyJoinBridgePairReceipts.check4764 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4765 EarlyJoinBridgePairReceipts.check4765 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4766 EarlyJoinBridgePairReceipts.check4766 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4767 EarlyJoinBridgePairReceipts.check4767 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4768 EarlyJoinBridgePairReceipts.check4768 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4769 EarlyJoinBridgePairReceipts.check4769 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4770 EarlyJoinBridgePairReceipts.check4770 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4771 EarlyJoinBridgePairReceipts.check4771 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4772 EarlyJoinBridgePairReceipts.check4772 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4773 EarlyJoinBridgePairReceipts.check4773 (none),
    trivial⟩)
theorem case75: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,50,some 50⟩:=EarlyJoinBridgePairRoute.start _ allAxes306
private theorem allAxes410:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,51,some 51⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinBridgePairReceipts.route4660 10),
    (EarlyJoinBridgePairReceipts.route4660 11),
    (EarlyJoinBridgePairReceipts.route4660 12),
    (EarlyJoinBridgePairReceipts.route4660 13),
    (EarlyJoinBridgePairReceipts.route4660 14),
    (EarlyJoinBridgePairReceipts.route4660 15),
    (EarlyJoinBridgePairReceipts.route4660 16),
    (EarlyJoinBridgePairReceipts.route4660 17),
    (EarlyJoinBridgePairReceipts.route4660 18),
    (EarlyJoinBridgePairReceipts.route4680 0),
    (EarlyJoinBridgePairReceipts.route4680 1),
    (EarlyJoinBridgePairReceipts.route4680 2),
    (EarlyJoinBridgePairReceipts.route4680 3),
    (EarlyJoinBridgePairReceipts.route4680 4),
    (EarlyJoinBridgePairReceipts.route4680 5),
    (EarlyJoinBridgePairReceipts.route4680 6),
    (EarlyJoinBridgePairReceipts.route4680 7),
    (EarlyJoinBridgePairReceipts.route4680 8),
    (EarlyJoinBridgePairReceipts.route4680 9),
    (EarlyJoinBridgePairReceipts.route4680 10),
    (EarlyJoinBridgePairReceipts.route4680 11),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4692 EarlyJoinBridgePairReceipts.check4692 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4693 EarlyJoinBridgePairReceipts.check4693 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4694 EarlyJoinBridgePairReceipts.check4694 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4695 EarlyJoinBridgePairReceipts.check4695 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4696 EarlyJoinBridgePairReceipts.check4696 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4697 EarlyJoinBridgePairReceipts.check4697 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4698 EarlyJoinBridgePairReceipts.check4698 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4699 EarlyJoinBridgePairReceipts.check4699 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4700 EarlyJoinBridgePairReceipts.check4700 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4701 EarlyJoinBridgePairReceipts.check4701 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4702 EarlyJoinBridgePairReceipts.check4702 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4703 EarlyJoinBridgePairReceipts.check4703 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4704 EarlyJoinBridgePairReceipts.check4704 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4705 EarlyJoinBridgePairReceipts.check4705 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4706 EarlyJoinBridgePairReceipts.check4706 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4707 EarlyJoinBridgePairReceipts.check4707 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4708 EarlyJoinBridgePairReceipts.check4708 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4709 EarlyJoinBridgePairReceipts.check4709 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4710 EarlyJoinBridgePairReceipts.check4710 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4711 EarlyJoinBridgePairReceipts.check4711 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4712 EarlyJoinBridgePairReceipts.check4712 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4713 EarlyJoinBridgePairReceipts.check4713 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4714 EarlyJoinBridgePairReceipts.check4714 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4715 EarlyJoinBridgePairReceipts.check4715 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4716 EarlyJoinBridgePairReceipts.check4716 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4717 EarlyJoinBridgePairReceipts.check4717 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4718 EarlyJoinBridgePairReceipts.check4718 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4719 EarlyJoinBridgePairReceipts.check4719 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4720 EarlyJoinBridgePairReceipts.check4720 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4721 EarlyJoinBridgePairReceipts.check4721 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4722 EarlyJoinBridgePairReceipts.check4722 (none),
    trivial⟩)
theorem case76: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,51,some 51⟩:=EarlyJoinBridgePairRoute.start _ allAxes410
private def leaf411 := (EarlyJoinBridgePairReceipts.route4660 9)
private theorem leaf412:EarlyJoinBridgePairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,52,some 52⟩,0,none,288365,none⟩:=EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4670 EarlyJoinBridgePairReceipts.check4670 (none)
private def weight413 := EarlyJoinBridgePairRoute.weight 288365 leaf411 leaf412
theorem case77: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,52,some 52⟩:=EarlyJoinBridgePairRoute.start _ weight413
end Research6969.EarlyJoinBridgeHardFit6At070
end Z6969Source3006

-- Source: Research6969.EarlyJoinBridgeHardComplete6
section Z6969Source3007
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete6
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_4 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<4):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At000.case0
  · exact EarlyJoinBridgeHardFit6At000.case1
  · exact EarlyJoinBridgeHardFit6At000.case2
  · exact EarlyJoinBridgeHardFit6At000.case3
private theorem covered4_9 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:4≤j.val) (h:j.val<9):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At000.case4
  · exact EarlyJoinBridgeHardFit6At000.case5
  · exact EarlyJoinBridgeHardFit6At000.case6
  · exact EarlyJoinBridgeHardFit6At000.case7
  · exact EarlyJoinBridgeHardFit6At000.case8
private theorem covered0_9 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<9):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<4
  · exact covered0_4 j l low
  · exact covered4_9 j (by omega) h
private theorem covered9_14 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:9≤j.val) (h:j.val<14):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At000.case9
  · exact EarlyJoinBridgeHardFit6At010.case10
  · exact EarlyJoinBridgeHardFit6At010.case11
  · exact EarlyJoinBridgeHardFit6At010.case12
  · exact EarlyJoinBridgeHardFit6At010.case13
private theorem covered14_19 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:14≤j.val) (h:j.val<19):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At010.case14
  · exact EarlyJoinBridgeHardFit6At010.case15
  · exact EarlyJoinBridgeHardFit6At010.case16
  · exact EarlyJoinBridgeHardFit6At010.case17
  · exact EarlyJoinBridgeHardFit6At010.case18
private theorem covered9_19 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:9≤j.val) (h:j.val<19):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<14
  · exact covered9_14 j l low
  · exact covered14_19 j (by omega) h
private theorem covered0_19 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<19):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<9
  · exact covered0_9 j l low
  · exact covered9_19 j (by omega) h
private theorem covered19_24 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:19≤j.val) (h:j.val<24):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At010.case19
  · exact EarlyJoinBridgeHardFit6At020.case20
  · exact EarlyJoinBridgeHardFit6At020.case21
  · exact EarlyJoinBridgeHardFit6At020.case22
  · exact EarlyJoinBridgeHardFit6At020.case23
private theorem covered24_29 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:24≤j.val) (h:j.val<29):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At020.case24
  · exact EarlyJoinBridgeHardFit6At020.case25
  · exact EarlyJoinBridgeHardFit6At020.case26
  · exact EarlyJoinBridgeHardFit6At020.case27
  · exact EarlyJoinBridgeHardFit6At020.case28
private theorem covered19_29 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:19≤j.val) (h:j.val<29):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<24
  · exact covered19_24 j l low
  · exact covered24_29 j (by omega) h
private theorem covered29_34 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:29≤j.val) (h:j.val<34):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At020.case29
  · exact EarlyJoinBridgeHardFit6At030.case30
  · exact EarlyJoinBridgeHardFit6At030.case31
  · exact EarlyJoinBridgeHardFit6At030.case32
  · exact EarlyJoinBridgeHardFit6At030.case33
private theorem covered34_39 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:34≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At030.case34
  · exact EarlyJoinBridgeHardFit6At030.case35
  · exact EarlyJoinBridgeHardFit6At030.case36
  · exact EarlyJoinBridgeHardFit6At030.case37
  · exact EarlyJoinBridgeHardFit6At030.case38
private theorem covered29_39 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:29≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<34
  · exact covered29_34 j l low
  · exact covered34_39 j (by omega) h
private theorem covered19_39 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:19≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<29
  · exact covered19_29 j l low
  · exact covered29_39 j (by omega) h
private theorem covered0_39 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<19
  · exact covered0_19 j l low
  · exact covered19_39 j (by omega) h
private theorem covered39_43 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<43):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At030.case39
  · exact EarlyJoinBridgeHardFit6At040.case40
  · exact EarlyJoinBridgeHardFit6At040.case41
  · exact EarlyJoinBridgeHardFit6At040.case42
private theorem covered43_48 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:43≤j.val) (h:j.val<48):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At040.case43
  · exact EarlyJoinBridgeHardFit6At040.case44
  · exact EarlyJoinBridgeHardFit6At040.case45
  · exact EarlyJoinBridgeHardFit6At040.case46
  · exact EarlyJoinBridgeHardFit6At040.case47
private theorem covered39_48 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<48):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<43
  · exact covered39_43 j l low
  · exact covered43_48 j (by omega) h
private theorem covered48_53 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:48≤j.val) (h:j.val<53):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At040.case48
  · exact EarlyJoinBridgeHardFit6At040.case49
  · exact EarlyJoinBridgeHardFit6At050.case50
  · exact EarlyJoinBridgeHardFit6At050.case51
  · exact EarlyJoinBridgeHardFit6At050.case52
private theorem covered53_58 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:53≤j.val) (h:j.val<58):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At050.case53
  · exact EarlyJoinBridgeHardFit6At050.case54
  · exact EarlyJoinBridgeHardFit6At050.case55
  · exact EarlyJoinBridgeHardFit6At050.case56
  · exact EarlyJoinBridgeHardFit6At050.case57
private theorem covered48_58 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:48≤j.val) (h:j.val<58):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<53
  · exact covered48_53 j l low
  · exact covered53_58 j (by omega) h
private theorem covered39_58 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<58):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<48
  · exact covered39_48 j l low
  · exact covered48_58 j (by omega) h
private theorem covered58_63 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:58≤j.val) (h:j.val<63):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At050.case58
  · exact EarlyJoinBridgeHardFit6At050.case59
  · exact EarlyJoinBridgeHardFit6At060.case60
  · exact EarlyJoinBridgeHardFit6At060.case61
  · exact EarlyJoinBridgeHardFit6At060.case62
private theorem covered63_68 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:63≤j.val) (h:j.val<68):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At060.case63
  · exact EarlyJoinBridgeHardFit6At060.case64
  · exact EarlyJoinBridgeHardFit6At060.case65
  · exact EarlyJoinBridgeHardFit6At060.case66
  · exact EarlyJoinBridgeHardFit6At060.case67
private theorem covered58_68 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:58≤j.val) (h:j.val<68):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<63
  · exact covered58_63 j l low
  · exact covered63_68 j (by omega) h
private theorem covered68_73 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:68≤j.val) (h:j.val<73):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At060.case68
  · exact EarlyJoinBridgeHardFit6At060.case69
  · exact EarlyJoinBridgeHardFit6At070.case70
  · exact EarlyJoinBridgeHardFit6At070.case71
  · exact EarlyJoinBridgeHardFit6At070.case72
private theorem covered73_78 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:73≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit6At070.case73
  · exact EarlyJoinBridgeHardFit6At070.case74
  · exact EarlyJoinBridgeHardFit6At070.case75
  · exact EarlyJoinBridgeHardFit6At070.case76
  · exact EarlyJoinBridgeHardFit6At070.case77
private theorem covered68_78 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:68≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<73
  · exact covered68_73 j l low
  · exact covered73_78 j (by omega) h
private theorem covered58_78 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:58≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<68
  · exact covered58_68 j l low
  · exact covered68_78 j (by omega) h
private theorem covered39_78 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<58
  · exact covered39_58 j l low
  · exact covered58_78 j (by omega) h
private theorem covered0_78 (j:Fin EarlyJoinBridgeHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinBridgeHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<39
  · exact covered0_39 j l low
  · exact covered39_78 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed6.Required:=fun j=>covered0_78 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete6
end Z6969Source3007
