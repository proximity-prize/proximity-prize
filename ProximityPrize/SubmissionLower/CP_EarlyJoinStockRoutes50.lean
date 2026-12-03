import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes49
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit6At010
section Z6969Source2984
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4540 17)
theorem case10: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4540 16)
theorem case11: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4540 15)
theorem case12: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4560 3)
theorem case13: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4560 2)
theorem case14: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4560 1)
theorem case15: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4560 0)
theorem case16: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4560 8)
theorem case17: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4560 7)
theorem case18: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4560 6)
theorem case19: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit6At010
end Z6969Source2984

-- Source: Research6969.PairReceipts231
section Z6969Source2985
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4620:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,47,some 47,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4620:(cell4620.cap (5:Fin 18)).grade<cell4620.lowerGrade-cell4620.off:=by decide +kernel
def cell4621:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,48,some 48,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4621:(cell4621.cap (5:Fin 18)).grade<cell4621.lowerGrade-cell4621.off:=by decide +kernel
def cell4622:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,49,some 49,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1812]⟩
theorem check4622:(cell4622.cap (5:Fin 18)).grade<cell4622.lowerGrade-cell4622.off:=by decide +kernel
def cell4623:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,50,some 50,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813]⟩
theorem check4623:(cell4623.cap (5:Fin 18)).grade<cell4623.lowerGrade-cell4623.off:=by decide +kernel
def cell4624:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,51,some 51,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4624:(cell4624.cap (5:Fin 18)).grade<cell4624.lowerGrade-cell4624.off:=by decide +kernel
def cell4625:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,52,some 52,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4625:(cell4625.cap (5:Fin 18)).grade<cell4625.lowerGrade-cell4625.off:=by decide +kernel
def cell4626:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,53,some 53,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check4626:(cell4626.cap (5:Fin 18)).grade<cell4626.lowerGrade-cell4626.off:=by decide +kernel
def cell4627:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,54,some 54,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check4627:(cell4627.cap (5:Fin 18)).grade<cell4627.lowerGrade-cell4627.off:=by decide +kernel
def cell4628:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,55,some 55,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check4628:(cell4628.cap (5:Fin 18)).grade<cell4628.lowerGrade-cell4628.off:=by decide +kernel
def cell4629:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,56,some 56,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819]⟩
theorem check4629:(cell4629.cap (5:Fin 18)).grade<cell4629.lowerGrade-cell4629.off:=by decide +kernel
def cell4630:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,57,some 57,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4630:(cell4630.cap (5:Fin 18)).grade<cell4630.lowerGrade-cell4630.off:=by decide +kernel
def cell4631:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,58,some 58,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4631:(cell4631.cap (5:Fin 18)).grade<cell4631.lowerGrade-cell4631.off:=by decide +kernel
def cell4632:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,59,some 59,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4632:(cell4632.cap (5:Fin 18)).grade<cell4632.lowerGrade-cell4632.off:=by decide +kernel
def cell4633:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,60,some 60,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4633:(cell4633.cap (5:Fin 18)).grade<cell4633.lowerGrade-cell4633.off:=by decide +kernel
def cell4634:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,61,some 61,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4634:(cell4634.cap (5:Fin 18)).grade<cell4634.lowerGrade-cell4634.off:=by decide +kernel
def cell4635:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,62,some 62,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4635:(cell4635.cap (5:Fin 18)).grade<cell4635.lowerGrade-cell4635.off:=by decide +kernel
def cell4636:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,63,some 63,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4636:(cell4636.cap (5:Fin 18)).grade<cell4636.lowerGrade-cell4636.off:=by decide +kernel
def cell4637:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,64,some 64,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4637:(cell4637.cap (5:Fin 18)).grade<cell4637.lowerGrade-cell4637.off:=by decide +kernel
private def rows4638 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,5,surfaceIntersection⟩]
private theorem paid4638 : EarlyJoinStockPairs.checked rows4638 = true := by decide +kernel
theorem route4638 (i : Fin 2) : (rows4638.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4638 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2985

-- Source: Research6969.PairReceipts232
section Z6969Source2986
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4640 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,41,some 48,0,none,385979,[EarlyJoinMeasuredChoices.test1133],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,57,some 60,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,5,⟨(.node 12059532385580418),.intersection,.impossible,290657⟩⟩,
  ⟨⟨50,63,10,2,57,some 59,0,none,290657,[EarlyJoinMeasuredChoices.test123],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,60,some 60,0,none,290657,[EarlyJoinMeasuredChoices.test83],[]⟩,5,markedIntersection⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,⟨(.node 8035298583173183),.intersection,.impossible,285209⟩⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,285209,[EarlyJoinMeasuredChoices.test104],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,5,surfaceIntersection⟩]
private theorem paid4640 : EarlyJoinStockPairs.checked rows4640 = true := by decide +kernel
theorem route4640 (i : Fin 21) : (rows4640.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4640 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2986

-- Source: Research6969.EarlyJoinHardFit6At020
section Z6969Source2987
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4560 5)
theorem case20: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4560 4)
theorem case21: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4560 12)
theorem case22: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4560 11)
theorem case23: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4560 10)
theorem case24: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4560 9)
theorem case25: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨33,40,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4640 2)
theorem case26: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4640 1)
theorem case27: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4640 0)
theorem case28: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4638 1)
theorem case29: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit6At020
end Z6969Source2987

-- Source: Research6969.PairReceipts229
section Z6969Source2988
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4580 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,7,some 7,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,8,some 8,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,9,some 9,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,10,some 10,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,11,some 11,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1774]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,12,some 12,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1775]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,13,some 13,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1776]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,14,some 14,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1777]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,15,some 15,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1778]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,16,some 16,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1779]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1780]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1781]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1782]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1783]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1785]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1786]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1787]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩,5,markedAxisIntersection⟩]
private theorem paid4580 : EarlyJoinStockPairs.checked rows4580 = true := by decide +kernel
theorem route4580 (i : Fin 20) : (rows4580.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4580 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2988

-- Source: Research6969.PairReceipts230
section Z6969Source2989
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4600 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩,5,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩,5,markedAxisIntersection⟩]
private theorem paid4600 : EarlyJoinStockPairs.checked rows4600 = true := by decide +kernel
theorem route4600 (i : Fin 5) : (rows4600.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4600 i

def cell4605:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795]⟩
theorem check4605:(cell4605.cap (5:Fin 18)).grade<cell4605.lowerGrade-cell4605.off:=by decide +kernel
def cell4606:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4606:(cell4606.cap (5:Fin 18)).grade<cell4606.lowerGrade-cell4606.off:=by decide +kernel
def cell4607:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4607:(cell4607.cap (5:Fin 18)).grade<cell4607.lowerGrade-cell4607.off:=by decide +kernel
def cell4608:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798]⟩
theorem check4608:(cell4608.cap (5:Fin 18)).grade<cell4608.lowerGrade-cell4608.off:=by decide +kernel
def cell4609:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4609:(cell4609.cap (5:Fin 18)).grade<cell4609.lowerGrade-cell4609.off:=by decide +kernel
def cell4610:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4610:(cell4610.cap (5:Fin 18)).grade<cell4610.lowerGrade-cell4610.off:=by decide +kernel
def cell4611:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4611:(cell4611.cap (5:Fin 18)).grade<cell4611.lowerGrade-cell4611.off:=by decide +kernel
def cell4612:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802]⟩
theorem check4612:(cell4612.cap (5:Fin 18)).grade<cell4612.lowerGrade-cell4612.off:=by decide +kernel
def cell4613:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4613:(cell4613.cap (5:Fin 18)).grade<cell4613.lowerGrade-cell4613.off:=by decide +kernel
def cell4614:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4614:(cell4614.cap (5:Fin 18)).grade<cell4614.lowerGrade-cell4614.off:=by decide +kernel
def cell4615:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,42,some 42,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4615:(cell4615.cap (5:Fin 18)).grade<cell4615.lowerGrade-cell4615.off:=by decide +kernel
def cell4616:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,43,some 43,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4616:(cell4616.cap (5:Fin 18)).grade<cell4616.lowerGrade-cell4616.off:=by decide +kernel
def cell4617:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,44,some 44,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4617:(cell4617.cap (5:Fin 18)).grade<cell4617.lowerGrade-cell4617.off:=by decide +kernel
def cell4618:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,45,some 45,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4618:(cell4618.cap (5:Fin 18)).grade<cell4618.lowerGrade-cell4618.off:=by decide +kernel
def cell4619:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,46,some 46,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4619:(cell4619.cap (5:Fin 18)).grade<cell4619.lowerGrade-cell4619.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2989

-- Source: Research6969.PairReceipts233
section Z6969Source2990
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4660 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,52,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,5,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨64,654,12,2,51,some 51,0,some 0,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,1,some 1,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,2,some 2,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,3,some 3,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,4,some 4,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,5,some 5,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,6,some 6,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,7,some 7,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,8,some 8,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩]
private theorem paid4660 : EarlyJoinStockPairs.checked rows4660 = true := by decide +kernel
theorem route4660 (i : Fin 19) : (rows4660.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4660 i

def cell4670:EarlyJoinPairCell.Row:=⟨64,654,12,2,52,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test116,EarlyJoinMeasuredChoices.test117],[]⟩
theorem check4670:(cell4670.cap (5:Fin 18)).grade<cell4670.lowerGrade-cell4670.off:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2990

-- Source: Research6969.EarlyJoinHardFit6At030
section Z6969Source2991
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4638 0)
theorem case30: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf0
private theorem allAxes130:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨41,49,9,2,49,some 64⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinPairReceipts.route4560 13),
    (EarlyJoinPairReceipts.route4560 14),
    (EarlyJoinPairReceipts.route4560 15),
    (EarlyJoinPairReceipts.route4560 16),
    (EarlyJoinPairReceipts.route4560 17),
    (EarlyJoinPairReceipts.route4560 18),
    (EarlyJoinPairReceipts.route4560 19),
    (EarlyJoinPairReceipts.route4580 0),
    (EarlyJoinPairReceipts.route4580 1),
    (EarlyJoinPairReceipts.route4580 2),
    (EarlyJoinPairReceipts.route4580 3),
    (EarlyJoinPairReceipts.route4580 4),
    (EarlyJoinPairReceipts.route4580 5),
    (EarlyJoinPairReceipts.route4580 6),
    (EarlyJoinPairReceipts.route4580 7),
    (EarlyJoinPairReceipts.route4580 8),
    (EarlyJoinPairReceipts.route4580 9),
    (EarlyJoinPairReceipts.route4580 10),
    (EarlyJoinPairReceipts.route4580 11),
    (EarlyJoinPairReceipts.route4580 12),
    (EarlyJoinPairReceipts.route4580 13),
    (EarlyJoinPairReceipts.route4580 14),
    (EarlyJoinPairReceipts.route4580 15),
    (EarlyJoinPairReceipts.route4580 16),
    (EarlyJoinPairReceipts.route4580 17),
    (EarlyJoinPairReceipts.route4580 18),
    (EarlyJoinPairReceipts.route4580 19),
    (EarlyJoinPairReceipts.route4600 0),
    (EarlyJoinPairReceipts.route4600 1),
    (EarlyJoinPairReceipts.route4600 2),
    (EarlyJoinPairReceipts.route4600 3),
    (EarlyJoinPairReceipts.route4600 4),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4605 EarlyJoinPairReceipts.check4605 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4606 EarlyJoinPairReceipts.check4606 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4607 EarlyJoinPairReceipts.check4607 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4608 EarlyJoinPairReceipts.check4608 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4609 EarlyJoinPairReceipts.check4609 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4610 EarlyJoinPairReceipts.check4610 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4611 EarlyJoinPairReceipts.check4611 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4612 EarlyJoinPairReceipts.check4612 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4613 EarlyJoinPairReceipts.check4613 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4614 EarlyJoinPairReceipts.check4614 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4615 EarlyJoinPairReceipts.check4615 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4616 EarlyJoinPairReceipts.check4616 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4617 EarlyJoinPairReceipts.check4617 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4618 EarlyJoinPairReceipts.check4618 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4619 EarlyJoinPairReceipts.check4619 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4620 EarlyJoinPairReceipts.check4620 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4621 EarlyJoinPairReceipts.check4621 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4622 EarlyJoinPairReceipts.check4622 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4623 EarlyJoinPairReceipts.check4623 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4624 EarlyJoinPairReceipts.check4624 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4625 EarlyJoinPairReceipts.check4625 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4626 EarlyJoinPairReceipts.check4626 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4627 EarlyJoinPairReceipts.check4627 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4628 EarlyJoinPairReceipts.check4628 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4629 EarlyJoinPairReceipts.check4629 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4630 EarlyJoinPairReceipts.check4630 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4631 EarlyJoinPairReceipts.check4631 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4632 EarlyJoinPairReceipts.check4632 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4633 EarlyJoinPairReceipts.check4633 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4634 EarlyJoinPairReceipts.check4634 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4635 EarlyJoinPairReceipts.check4635 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4636 EarlyJoinPairReceipts.check4636 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4637 EarlyJoinPairReceipts.check4637 (none),
    trivial⟩)
theorem case31: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ allAxes130
private def leaf131 := (EarlyJoinPairReceipts.route4640 8)
theorem case32: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf131
private def leaf132 := (EarlyJoinPairReceipts.route4640 7)
theorem case33: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf132
private def leaf133 := (EarlyJoinPairReceipts.route4640 6)
theorem case34: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf133
private def leaf134 := (EarlyJoinPairReceipts.route4640 5)
theorem case35: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf134
private def leaf135 := (EarlyJoinPairReceipts.route4640 4)
theorem case36: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf135
private def leaf136 := (EarlyJoinPairReceipts.route4640 3)
theorem case37: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨41,49,9,3,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf136
private def leaf137 := (EarlyJoinPairReceipts.route4660 0)
theorem case38: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf137
private def leaf138 := (EarlyJoinPairReceipts.route4640 20)
theorem case39: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf138
end Research6969.EarlyJoinHardFit6At030
end Z6969Source2991

-- Source: Research6969.EarlyJoinHardFit6At040
section Z6969Source2992
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4640 19)
theorem case40: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4640 18)
theorem case41: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4640 17)
theorem case42: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4640 16)
theorem case43: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4640 15)
theorem case44: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4640 14)
theorem case45: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4640 12)
private def leaf7 := (EarlyJoinPairReceipts.route4640 13)
private def weight8 := EarlyJoinPairRoute.weight 285209 leaf6 leaf7
theorem case46: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route4640 9)
private def terminalLeaf7050 := (EarlyJoinPairReceipts.route4640 10)
private def terminalLeaf7051 := (EarlyJoinPairReceipts.route4640 11)
private def leaf10 := EarlyJoinPairRoute.splitSeed 59 terminalLeaf7050 terminalLeaf7051
private def weight11 := EarlyJoinPairRoute.weight 290657 leaf9 leaf10
theorem case47: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,2,57,some 60⟩:=EarlyJoinPairRoute.start _ weight11
private def leaf12 := (EarlyJoinPairReceipts.route4660 8)
theorem case48: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf12
private def leaf13 := (EarlyJoinPairReceipts.route4660 7)
theorem case49: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf13
end Research6969.EarlyJoinHardFit6At040
end Z6969Source2992

-- Source: Research6969.PairReceipts244
section Z6969Source2993
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4880 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,39,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test47,EarlyJoinMeasuredChoices.test48],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,37,some 38,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,5,⟨(.node 25409988990554020),.intersection,.impossible,305352⟩⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,305352,[EarlyJoinMeasuredChoices.test276,EarlyJoinMeasuredChoices.test277],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,31,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test41,EarlyJoinMeasuredChoices.test42],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,29,some 30,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test37],[]⟩,5,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test168,EarlyJoinMeasuredChoices.test169],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,5,⟨(.node 8088170404923184),.intersection,.impossible,303418⟩⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,303418,[EarlyJoinMeasuredChoices.test167,EarlyJoinMeasuredChoices.test172],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,24,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test32,EarlyJoinMeasuredChoices.test34],[]⟩,5,⟨(.node 8099606472846463),.intersection,.impossible,304158⟩⟩,
  ⟨⟨64,654,12,2,24,some 24,0,none,304158,[EarlyJoinMeasuredChoices.test216,EarlyJoinMeasuredChoices.test217],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,23,some 23,0,none,257319,[EarlyJoinMeasuredChoices.test29,EarlyJoinMeasuredChoices.test32],[]⟩,5,⟨(.node 12224982115608864),.intersection,.impossible,305811⟩⟩,
  ⟨⟨64,654,12,2,23,some 23,0,none,305811,[EarlyJoinMeasuredChoices.test216,EarlyJoinMeasuredChoices.test312],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257319,[],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257319,[],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,9,some 12,0,none,257319,[],[]⟩,5,surfaceWhole⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[],[]⟩,6,surfaceIntersection⟩]
private theorem paid4880 : EarlyJoinStockPairs.checked rows4880 = true := by decide +kernel
theorem route4880 (i : Fin 20) : (rows4880.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4880 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2993

-- Source: Research6969.EarlyJoinHardFit6At050
section Z6969Source2994
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4660 6)
theorem case50: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4660 5)
theorem case51: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4660 4)
theorem case52: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4660 3)
theorem case53: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4660 2)
theorem case54: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4660 1)
theorem case55: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4880 17)
theorem case56: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4880 16)
theorem case57: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4880 15)
theorem case58: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4880 14)
theorem case59: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit6At050
end Z6969Source2994

-- Source: Research6969.PairReceipts243
section Z6969Source2995
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4860:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,36,some 36,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4860:(cell4860.cap (5:Fin 18)).grade<cell4860.lowerGrade-cell4860.off:=by decide +kernel
def cell4861:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,37,some 37,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4861:(cell4861.cap (5:Fin 18)).grade<cell4861.lowerGrade-cell4861.off:=by decide +kernel
def cell4862:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,38,some 38,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4862:(cell4862.cap (5:Fin 18)).grade<cell4862.lowerGrade-cell4862.off:=by decide +kernel
def cell4863:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,39,some 39,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802]⟩
theorem check4863:(cell4863.cap (5:Fin 18)).grade<cell4863.lowerGrade-cell4863.off:=by decide +kernel
def cell4864:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,40,some 40,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4864:(cell4864.cap (5:Fin 18)).grade<cell4864.lowerGrade-cell4864.off:=by decide +kernel
def cell4865:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,41,some 41,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4865:(cell4865.cap (5:Fin 18)).grade<cell4865.lowerGrade-cell4865.off:=by decide +kernel
def cell4866:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,42,some 42,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4866:(cell4866.cap (5:Fin 18)).grade<cell4866.lowerGrade-cell4866.off:=by decide +kernel
def cell4867:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,43,some 43,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4867:(cell4867.cap (5:Fin 18)).grade<cell4867.lowerGrade-cell4867.off:=by decide +kernel
def cell4868:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,44,some 44,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4868:(cell4868.cap (5:Fin 18)).grade<cell4868.lowerGrade-cell4868.off:=by decide +kernel
def cell4869:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,45,some 45,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4869:(cell4869.cap (5:Fin 18)).grade<cell4869.lowerGrade-cell4869.off:=by decide +kernel
def cell4870:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,46,some 46,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4870:(cell4870.cap (5:Fin 18)).grade<cell4870.lowerGrade-cell4870.off:=by decide +kernel
def cell4871:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,47,some 47,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4871:(cell4871.cap (5:Fin 18)).grade<cell4871.lowerGrade-cell4871.off:=by decide +kernel
def cell4872:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,48,some 48,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4872:(cell4872.cap (5:Fin 18)).grade<cell4872.lowerGrade-cell4872.off:=by decide +kernel
private def rows4873 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,47,some 47,0,none,257319,[EarlyJoinMeasuredChoices.test57,EarlyJoinMeasuredChoices.test58],[]⟩,5,⟨(.node 16123192586088157),.intersection,.impossible,300246⟩⟩,
  ⟨⟨64,654,12,2,47,some 47,0,some 17,300246,[EarlyJoinMeasuredChoices.test163],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,47,some 47,18,some 27,300246,[EarlyJoinMeasuredChoices.test163],[EarlyJoinAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,47,some 47,28,some 47,300246,[],[EarlyJoinAxisChoices.test1791]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,45,some 46,0,none,257319,[EarlyJoinMeasuredChoices.test55,EarlyJoinMeasuredChoices.test56],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,43,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test51,EarlyJoinMeasuredChoices.test52],[]⟩,5,⟨(.node 8044526736652215),.intersection,.impossible,294092⟩⟩,
  ⟨⟨64,654,12,2,43,some 44,0,none,294092,[EarlyJoinMeasuredChoices.test141,EarlyJoinMeasuredChoices.test142],[]⟩,5,surfaceWhole⟩,
  ⟨⟨64,654,12,2,41,some 42,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,5,⟨(.node 8046746210114631),.intersection,.impossible,295365⟩⟩,
  ⟨⟨64,654,12,2,41,some 42,0,none,295365,[EarlyJoinMeasuredChoices.test124,EarlyJoinMeasuredChoices.test144],[]⟩,5,surfaceWhole⟩]
private theorem paid4873 : EarlyJoinStockPairs.checked rows4873 = true := by decide +kernel
theorem route4873 (i : Fin 9) : (rows4873.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4873 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2995
