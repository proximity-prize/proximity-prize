import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes48
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts226
section Z6969Source2972
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4520:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,49,some 49,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1812]⟩
theorem check4520:(cell4520.cap (4:Fin 18)).grade<cell4520.lowerGrade-cell4520.off:=by decide +kernel
def cell4521:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,50,some 50,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1813]⟩
theorem check4521:(cell4521.cap (4:Fin 18)).grade<cell4521.lowerGrade-cell4521.off:=by decide +kernel
private def rows4522 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 49,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,4,⟨(.node 8039920296738998),.intersection,.impossible,290650⟩⟩,
  ⟨⟨64,654,12,2,49,some 49,0,none,290650,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test120],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,4,⟨(.node 30356177069092645),.intersection,.impossible,303874⟩⟩,
  ⟨⟨64,654,12,2,48,some 48,0,none,303874,[EarlyJoinMeasuredChoices.test170,EarlyJoinMeasuredChoices.test191],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,47,some 47,0,none,257319,[EarlyJoinMeasuredChoices.test57,EarlyJoinMeasuredChoices.test58],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,45,some 46,0,none,257319,[EarlyJoinMeasuredChoices.test55,EarlyJoinMeasuredChoices.test56],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,41,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,4,⟨(.node 8044526736652215),.intersection,.impossible,294092⟩⟩,
  ⟨⟨64,654,12,2,41,some 43,0,none,294092,[EarlyJoinMeasuredChoices.test140],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,44,some 44,0,none,294092,[EarlyJoinMeasuredChoices.test142],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,4,⟨(.node 8049453123893304),.intersection,.impossible,296579⟩⟩,
  ⟨⟨64,654,12,2,37,some 40,0,none,296579,[EarlyJoinMeasuredChoices.test158],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,4,⟨(.node 8056009602344155),.intersection,.impossible,298829⟩⟩,
  ⟨⟨64,654,12,2,33,some 35,0,none,298829,[EarlyJoinMeasuredChoices.test161],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,36,some 36,0,some 13,298829,[EarlyJoinMeasuredChoices.test161],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,36,some 36,14,some 19,298829,[EarlyJoinMeasuredChoices.test161],[EarlyJoinAxisChoices.test1777]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,36,some 36,20,some 36,298829,[],[EarlyJoinAxisChoices.test1783]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,4,⟨(.node 8065035025852054),.intersection,.impossible,300842⟩⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,300842,[EarlyJoinMeasuredChoices.test164,EarlyJoinMeasuredChoices.test165],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test37],[]⟩,4,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test168,EarlyJoinMeasuredChoices.test169],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,4,⟨(.node 8088170404923184),.intersection,.impossible,303418⟩⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,303418,[EarlyJoinMeasuredChoices.test167,EarlyJoinMeasuredChoices.test172],[]⟩,4,surfaceWhole⟩]
private theorem paid4522 : EarlyJoinStockPairs.checked rows4522 = true := by decide +kernel
theorem route4522 (i : Fin 22) : (rows4522.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4522 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2972

-- Source: Research6969.PairReceipts227
section Z6969Source2973
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4540 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,23,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test29,EarlyJoinMeasuredChoices.test32],[]⟩,4,⟨(.node 30918680379844378),.intersection,.impossible,307274⟩⟩,
  ⟨⟨64,654,12,2,23,some 24,0,none,307274,[EarlyJoinMeasuredChoices.test900425],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257319,[],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257319,[],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,9,some 12,0,none,257319,[],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,4,some 8,0,none,257319,[],[]⟩,4,⟨.surface,.whole,.surface,0⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,5,surfaceIntersection⟩]
private theorem paid4540 : EarlyJoinStockPairs.checked rows4540 = true := by decide +kernel
theorem route4540 (i : Fin 20) : (rows4540.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4540 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2973

-- Source: Research6969.EarlyJoinHardFit5At070
section Z6969Source2974
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4400 6)
theorem case70: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,37,some 40⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4540 6)
theorem case71: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4540 5)
theorem case72: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4540 4)
theorem case73: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4540 3)
theorem case74: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4540 2)
theorem case75: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4540 0)
private def leaf7 := (EarlyJoinPairReceipts.route4540 1)
private def weight8 := EarlyJoinPairRoute.weight 307274 leaf6 leaf7
theorem case76: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,23,some 24⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route4522 20)
private def leaf10 := (EarlyJoinPairReceipts.route4522 21)
private def weight11 := EarlyJoinPairRoute.weight 303418 leaf9 leaf10
theorem case77: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,25,some 26⟩:=EarlyJoinPairRoute.start _ weight11
private def leaf12 := (EarlyJoinPairReceipts.route4522 18)
private def leaf13 := (EarlyJoinPairReceipts.route4522 19)
private def weight14 := EarlyJoinPairRoute.weight 302619 leaf12 leaf13
theorem case78: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,27,some 28⟩:=EarlyJoinPairRoute.start _ weight14
private def leaf15 := (EarlyJoinPairReceipts.route4522 16)
private def leaf16 := (EarlyJoinPairReceipts.route4522 17)
private def weight17 := EarlyJoinPairRoute.weight 300842 leaf15 leaf16
theorem case79: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ weight17
end Research6969.EarlyJoinHardFit5At070
end Z6969Source2974

-- Source: Research6969.PairReceipts221
section Z6969Source2975
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4420 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,51,some 51,1,some 1,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,2,some 2,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,3,some 3,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,4,some 4,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,5,some 5,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,6,some 6,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,7,some 7,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,8,some 8,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,9,some 9,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,10,some 10,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,11,some 11,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1774]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,12,some 12,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1775]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,13,some 13,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1776]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,14,some 14,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1777]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,15,some 15,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1778]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,16,some 16,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1779]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,17,some 17,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1780]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,18,some 18,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1781]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,19,some 19,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1782]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,20,some 20,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1783]⟩,4,markedAxisWhole⟩]
private theorem paid4420 : EarlyJoinStockPairs.checked rows4420 = true := by decide +kernel
theorem route4420 (i : Fin 20) : (rows4420.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4420 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2975

-- Source: Research6969.PairReceipts222
section Z6969Source2976
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4440:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,21,some 21,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784]⟩
theorem check4440:(cell4440.cap (4:Fin 18)).grade<cell4440.lowerGrade-cell4440.off:=by decide +kernel
def cell4441:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,22,some 22,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4441:(cell4441.cap (4:Fin 18)).grade<cell4441.lowerGrade-cell4441.off:=by decide +kernel
def cell4442:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,23,some 23,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4442:(cell4442.cap (4:Fin 18)).grade<cell4442.lowerGrade-cell4442.off:=by decide +kernel
def cell4443:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,24,some 24,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1787]⟩
theorem check4443:(cell4443.cap (4:Fin 18)).grade<cell4443.lowerGrade-cell4443.off:=by decide +kernel
def cell4444:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,25,some 25,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788]⟩
theorem check4444:(cell4444.cap (4:Fin 18)).grade<cell4444.lowerGrade-cell4444.off:=by decide +kernel
def cell4445:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,26,some 26,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4445:(cell4445.cap (4:Fin 18)).grade<cell4445.lowerGrade-cell4445.off:=by decide +kernel
def cell4446:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,27,some 27,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4446:(cell4446.cap (4:Fin 18)).grade<cell4446.lowerGrade-cell4446.off:=by decide +kernel
def cell4447:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,28,some 28,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791]⟩
theorem check4447:(cell4447.cap (4:Fin 18)).grade<cell4447.lowerGrade-cell4447.off:=by decide +kernel
def cell4448:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,29,some 29,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4448:(cell4448.cap (4:Fin 18)).grade<cell4448.lowerGrade-cell4448.off:=by decide +kernel
def cell4449:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,30,some 30,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4449:(cell4449.cap (4:Fin 18)).grade<cell4449.lowerGrade-cell4449.off:=by decide +kernel
def cell4450:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,31,some 31,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4450:(cell4450.cap (4:Fin 18)).grade<cell4450.lowerGrade-cell4450.off:=by decide +kernel
def cell4451:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,32,some 32,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795]⟩
theorem check4451:(cell4451.cap (4:Fin 18)).grade<cell4451.lowerGrade-cell4451.off:=by decide +kernel
def cell4452:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,33,some 33,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4452:(cell4452.cap (4:Fin 18)).grade<cell4452.lowerGrade-cell4452.off:=by decide +kernel
def cell4453:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,34,some 34,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4453:(cell4453.cap (4:Fin 18)).grade<cell4453.lowerGrade-cell4453.off:=by decide +kernel
def cell4454:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,35,some 35,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798]⟩
theorem check4454:(cell4454.cap (4:Fin 18)).grade<cell4454.lowerGrade-cell4454.off:=by decide +kernel
def cell4455:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,36,some 36,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4455:(cell4455.cap (4:Fin 18)).grade<cell4455.lowerGrade-cell4455.off:=by decide +kernel
def cell4456:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,37,some 37,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4456:(cell4456.cap (4:Fin 18)).grade<cell4456.lowerGrade-cell4456.off:=by decide +kernel
def cell4457:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,38,some 38,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4457:(cell4457.cap (4:Fin 18)).grade<cell4457.lowerGrade-cell4457.off:=by decide +kernel
def cell4458:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,39,some 39,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802]⟩
theorem check4458:(cell4458.cap (4:Fin 18)).grade<cell4458.lowerGrade-cell4458.off:=by decide +kernel
def cell4459:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,40,some 40,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4459:(cell4459.cap (4:Fin 18)).grade<cell4459.lowerGrade-cell4459.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2976

-- Source: Research6969.PairReceipts223
section Z6969Source2977
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4460:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,41,some 41,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4460:(cell4460.cap (4:Fin 18)).grade<cell4460.lowerGrade-cell4460.off:=by decide +kernel
def cell4461:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,42,some 42,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4461:(cell4461.cap (4:Fin 18)).grade<cell4461.lowerGrade-cell4461.off:=by decide +kernel
def cell4462:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,43,some 43,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4462:(cell4462.cap (4:Fin 18)).grade<cell4462.lowerGrade-cell4462.off:=by decide +kernel
def cell4463:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,44,some 44,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4463:(cell4463.cap (4:Fin 18)).grade<cell4463.lowerGrade-cell4463.off:=by decide +kernel
def cell4464:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,45,some 45,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4464:(cell4464.cap (4:Fin 18)).grade<cell4464.lowerGrade-cell4464.off:=by decide +kernel
def cell4465:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,46,some 46,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4465:(cell4465.cap (4:Fin 18)).grade<cell4465.lowerGrade-cell4465.off:=by decide +kernel
def cell4466:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,47,some 47,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4466:(cell4466.cap (4:Fin 18)).grade<cell4466.lowerGrade-cell4466.off:=by decide +kernel
def cell4467:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,48,some 48,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4467:(cell4467.cap (4:Fin 18)).grade<cell4467.lowerGrade-cell4467.off:=by decide +kernel
def cell4468:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,49,some 49,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1812]⟩
theorem check4468:(cell4468.cap (4:Fin 18)).grade<cell4468.lowerGrade-cell4468.off:=by decide +kernel
def cell4469:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,50,some 50,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813]⟩
theorem check4469:(cell4469.cap (4:Fin 18)).grade<cell4469.lowerGrade-cell4469.off:=by decide +kernel
def cell4470:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,51,some 51,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4470:(cell4470.cap (4:Fin 18)).grade<cell4470.lowerGrade-cell4470.off:=by decide +kernel
private def rows4471 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,0,some 0,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,1,some 1,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,2,some 2,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,3,some 3,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,4,some 4,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,5,some 5,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,6,some 6,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,7,some 7,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,8,some 8,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩]
private theorem paid4471 : EarlyJoinStockPairs.checked rows4471 = true := by decide +kernel
theorem route4471 (i : Fin 9) : (rows4471.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4471 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2977

-- Source: Research6969.PairReceipts224
section Z6969Source2978
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,9,some 9,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,10,some 10,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,11,some 11,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1774]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,12,some 12,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1775]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,13,some 13,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1776]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,14,some 14,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1777]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,15,some 15,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1778]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,16,some 16,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1779]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,17,some 17,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1780]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,18,some 18,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1781]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,19,some 19,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1782]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,20,some 20,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1783]⟩,4,markedAxisWhole⟩]
private theorem paid4480 : EarlyJoinStockPairs.checked rows4480 = true := by decide +kernel
theorem route4480 (i : Fin 12) : (rows4480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4480 i

def cell4492:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,21,some 21,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784]⟩
theorem check4492:(cell4492.cap (4:Fin 18)).grade<cell4492.lowerGrade-cell4492.off:=by decide +kernel
def cell4493:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,22,some 22,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4493:(cell4493.cap (4:Fin 18)).grade<cell4493.lowerGrade-cell4493.off:=by decide +kernel
def cell4494:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,23,some 23,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4494:(cell4494.cap (4:Fin 18)).grade<cell4494.lowerGrade-cell4494.off:=by decide +kernel
def cell4495:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,24,some 24,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1787]⟩
theorem check4495:(cell4495.cap (4:Fin 18)).grade<cell4495.lowerGrade-cell4495.off:=by decide +kernel
def cell4496:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,25,some 25,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788]⟩
theorem check4496:(cell4496.cap (4:Fin 18)).grade<cell4496.lowerGrade-cell4496.off:=by decide +kernel
def cell4497:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,26,some 26,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4497:(cell4497.cap (4:Fin 18)).grade<cell4497.lowerGrade-cell4497.off:=by decide +kernel
def cell4498:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,27,some 27,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4498:(cell4498.cap (4:Fin 18)).grade<cell4498.lowerGrade-cell4498.off:=by decide +kernel
def cell4499:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,28,some 28,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791]⟩
theorem check4499:(cell4499.cap (4:Fin 18)).grade<cell4499.lowerGrade-cell4499.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2978

-- Source: Research6969.PairReceipts225
section Z6969Source2979
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4500:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,29,some 29,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4500:(cell4500.cap (4:Fin 18)).grade<cell4500.lowerGrade-cell4500.off:=by decide +kernel
def cell4501:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,30,some 30,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4501:(cell4501.cap (4:Fin 18)).grade<cell4501.lowerGrade-cell4501.off:=by decide +kernel
def cell4502:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,31,some 31,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4502:(cell4502.cap (4:Fin 18)).grade<cell4502.lowerGrade-cell4502.off:=by decide +kernel
def cell4503:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,32,some 32,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795]⟩
theorem check4503:(cell4503.cap (4:Fin 18)).grade<cell4503.lowerGrade-cell4503.off:=by decide +kernel
def cell4504:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,33,some 33,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4504:(cell4504.cap (4:Fin 18)).grade<cell4504.lowerGrade-cell4504.off:=by decide +kernel
def cell4505:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,34,some 34,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4505:(cell4505.cap (4:Fin 18)).grade<cell4505.lowerGrade-cell4505.off:=by decide +kernel
def cell4506:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,35,some 35,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798]⟩
theorem check4506:(cell4506.cap (4:Fin 18)).grade<cell4506.lowerGrade-cell4506.off:=by decide +kernel
def cell4507:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,36,some 36,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4507:(cell4507.cap (4:Fin 18)).grade<cell4507.lowerGrade-cell4507.off:=by decide +kernel
def cell4508:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,37,some 37,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4508:(cell4508.cap (4:Fin 18)).grade<cell4508.lowerGrade-cell4508.off:=by decide +kernel
def cell4509:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,38,some 38,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4509:(cell4509.cap (4:Fin 18)).grade<cell4509.lowerGrade-cell4509.off:=by decide +kernel
def cell4510:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,39,some 39,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802]⟩
theorem check4510:(cell4510.cap (4:Fin 18)).grade<cell4510.lowerGrade-cell4510.off:=by decide +kernel
def cell4511:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,40,some 40,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4511:(cell4511.cap (4:Fin 18)).grade<cell4511.lowerGrade-cell4511.off:=by decide +kernel
def cell4512:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,41,some 41,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4512:(cell4512.cap (4:Fin 18)).grade<cell4512.lowerGrade-cell4512.off:=by decide +kernel
def cell4513:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,42,some 42,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4513:(cell4513.cap (4:Fin 18)).grade<cell4513.lowerGrade-cell4513.off:=by decide +kernel
def cell4514:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,43,some 43,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4514:(cell4514.cap (4:Fin 18)).grade<cell4514.lowerGrade-cell4514.off:=by decide +kernel
def cell4515:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,44,some 44,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4515:(cell4515.cap (4:Fin 18)).grade<cell4515.lowerGrade-cell4515.off:=by decide +kernel
def cell4516:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,45,some 45,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4516:(cell4516.cap (4:Fin 18)).grade<cell4516.lowerGrade-cell4516.off:=by decide +kernel
def cell4517:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,46,some 46,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4517:(cell4517.cap (4:Fin 18)).grade<cell4517.lowerGrade-cell4517.off:=by decide +kernel
def cell4518:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,47,some 47,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4518:(cell4518.cap (4:Fin 18)).grade<cell4518.lowerGrade-cell4518.off:=by decide +kernel
def cell4519:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,48,some 48,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4519:(cell4519.cap (4:Fin 18)).grade<cell4519.lowerGrade-cell4519.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2979

-- Source: Research6969.EarlyJoinHardFit5At080
section Z6969Source2980
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4522 11)
private def terminalLeaf7010 := (EarlyJoinPairReceipts.route4522 12)
private def terminalLeaf7011 := (EarlyJoinPairReceipts.route4522 13)
private def terminalLeaf7012 := (EarlyJoinPairReceipts.route4522 14)
private def terminalLeaf7013 := (EarlyJoinPairReceipts.route4522 15)
private def leaf1 := EarlyJoinPairRoute.splitSeed 35 terminalLeaf7010 (EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axis 13 terminalLeaf7011 (EarlyJoinPairRoute.axis 19 terminalLeaf7012 terminalLeaf7013)))
private def weight2 := EarlyJoinPairRoute.weight 298829 leaf0 leaf1
theorem case80: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route4522 9)
private def leaf4 := (EarlyJoinPairReceipts.route4522 10)
private def weight5 := EarlyJoinPairRoute.weight 296579 leaf3 leaf4
theorem case81: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,37,some 40⟩:=EarlyJoinPairRoute.start _ weight5
private def leaf6 := (EarlyJoinPairReceipts.route4522 6)
private def terminalLeaf7030 := (EarlyJoinPairReceipts.route4522 7)
private def terminalLeaf7031 := (EarlyJoinPairReceipts.route4522 8)
private def leaf7 := EarlyJoinPairRoute.splitSeed 43 terminalLeaf7030 terminalLeaf7031
private def weight8 := EarlyJoinPairRoute.weight 294092 leaf6 leaf7
theorem case82: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,41,some 44⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route4522 5)
theorem case83: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,45,some 46⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route4522 4)
theorem case84: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,47,some 47⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route4522 2)
private def leaf12 := (EarlyJoinPairReceipts.route4522 3)
private def weight13 := EarlyJoinPairRoute.weight 303874 leaf11 leaf12
theorem case85: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,48,some 48⟩:=EarlyJoinPairRoute.start _ weight13
private def leaf14 := (EarlyJoinPairReceipts.route4522 0)
private def leaf15 := (EarlyJoinPairReceipts.route4522 1)
private def weight16 := EarlyJoinPairRoute.weight 290650 leaf14 leaf15
theorem case86: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,49,some 49⟩:=EarlyJoinPairRoute.start _ weight16
private theorem allAxes118:EarlyJoinPairRoute.Done (4:Fin 18) ⟨⟨64,654,12,2,50,some 50⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinPairReceipts.route4471 0),
    (EarlyJoinPairReceipts.route4471 1),
    (EarlyJoinPairReceipts.route4471 2),
    (EarlyJoinPairReceipts.route4471 3),
    (EarlyJoinPairReceipts.route4471 4),
    (EarlyJoinPairReceipts.route4471 5),
    (EarlyJoinPairReceipts.route4471 6),
    (EarlyJoinPairReceipts.route4471 7),
    (EarlyJoinPairReceipts.route4471 8),
    (EarlyJoinPairReceipts.route4480 0),
    (EarlyJoinPairReceipts.route4480 1),
    (EarlyJoinPairReceipts.route4480 2),
    (EarlyJoinPairReceipts.route4480 3),
    (EarlyJoinPairReceipts.route4480 4),
    (EarlyJoinPairReceipts.route4480 5),
    (EarlyJoinPairReceipts.route4480 6),
    (EarlyJoinPairReceipts.route4480 7),
    (EarlyJoinPairReceipts.route4480 8),
    (EarlyJoinPairReceipts.route4480 9),
    (EarlyJoinPairReceipts.route4480 10),
    (EarlyJoinPairReceipts.route4480 11),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4492 EarlyJoinPairReceipts.check4492 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4493 EarlyJoinPairReceipts.check4493 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4494 EarlyJoinPairReceipts.check4494 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4495 EarlyJoinPairReceipts.check4495 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4496 EarlyJoinPairReceipts.check4496 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4497 EarlyJoinPairReceipts.check4497 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4498 EarlyJoinPairReceipts.check4498 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4499 EarlyJoinPairReceipts.check4499 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4500 EarlyJoinPairReceipts.check4500 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4501 EarlyJoinPairReceipts.check4501 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4502 EarlyJoinPairReceipts.check4502 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4503 EarlyJoinPairReceipts.check4503 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4504 EarlyJoinPairReceipts.check4504 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4505 EarlyJoinPairReceipts.check4505 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4506 EarlyJoinPairReceipts.check4506 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4507 EarlyJoinPairReceipts.check4507 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4508 EarlyJoinPairReceipts.check4508 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4509 EarlyJoinPairReceipts.check4509 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4510 EarlyJoinPairReceipts.check4510 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4511 EarlyJoinPairReceipts.check4511 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4512 EarlyJoinPairReceipts.check4512 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4513 EarlyJoinPairReceipts.check4513 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4514 EarlyJoinPairReceipts.check4514 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4515 EarlyJoinPairReceipts.check4515 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4516 EarlyJoinPairReceipts.check4516 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4517 EarlyJoinPairReceipts.check4517 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4518 EarlyJoinPairReceipts.check4518 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4519 EarlyJoinPairReceipts.check4519 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4520 EarlyJoinPairReceipts.check4520 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4521 EarlyJoinPairReceipts.check4521 (none),
    trivial⟩)
theorem case87: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,50,some 50⟩:=EarlyJoinPairRoute.start _ allAxes118
private theorem allAxes222:EarlyJoinPairRoute.Done (4:Fin 18) ⟨⟨64,654,12,2,51,some 51⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinPairReceipts.route4400 18),
    (EarlyJoinPairReceipts.route4420 0),
    (EarlyJoinPairReceipts.route4420 1),
    (EarlyJoinPairReceipts.route4420 2),
    (EarlyJoinPairReceipts.route4420 3),
    (EarlyJoinPairReceipts.route4420 4),
    (EarlyJoinPairReceipts.route4420 5),
    (EarlyJoinPairReceipts.route4420 6),
    (EarlyJoinPairReceipts.route4420 7),
    (EarlyJoinPairReceipts.route4420 8),
    (EarlyJoinPairReceipts.route4420 9),
    (EarlyJoinPairReceipts.route4420 10),
    (EarlyJoinPairReceipts.route4420 11),
    (EarlyJoinPairReceipts.route4420 12),
    (EarlyJoinPairReceipts.route4420 13),
    (EarlyJoinPairReceipts.route4420 14),
    (EarlyJoinPairReceipts.route4420 15),
    (EarlyJoinPairReceipts.route4420 16),
    (EarlyJoinPairReceipts.route4420 17),
    (EarlyJoinPairReceipts.route4420 18),
    (EarlyJoinPairReceipts.route4420 19),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4440 EarlyJoinPairReceipts.check4440 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4441 EarlyJoinPairReceipts.check4441 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4442 EarlyJoinPairReceipts.check4442 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4443 EarlyJoinPairReceipts.check4443 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4444 EarlyJoinPairReceipts.check4444 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4445 EarlyJoinPairReceipts.check4445 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4446 EarlyJoinPairReceipts.check4446 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4447 EarlyJoinPairReceipts.check4447 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4448 EarlyJoinPairReceipts.check4448 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4449 EarlyJoinPairReceipts.check4449 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4450 EarlyJoinPairReceipts.check4450 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4451 EarlyJoinPairReceipts.check4451 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4452 EarlyJoinPairReceipts.check4452 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4453 EarlyJoinPairReceipts.check4453 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4454 EarlyJoinPairReceipts.check4454 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4455 EarlyJoinPairReceipts.check4455 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4456 EarlyJoinPairReceipts.check4456 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4457 EarlyJoinPairReceipts.check4457 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4458 EarlyJoinPairReceipts.check4458 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4459 EarlyJoinPairReceipts.check4459 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4460 EarlyJoinPairReceipts.check4460 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4461 EarlyJoinPairReceipts.check4461 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4462 EarlyJoinPairReceipts.check4462 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4463 EarlyJoinPairReceipts.check4463 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4464 EarlyJoinPairReceipts.check4464 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4465 EarlyJoinPairReceipts.check4465 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4466 EarlyJoinPairReceipts.check4466 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4467 EarlyJoinPairReceipts.check4467 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4468 EarlyJoinPairReceipts.check4468 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4469 EarlyJoinPairReceipts.check4469 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4470 EarlyJoinPairReceipts.check4470 (none),
    trivial⟩)
theorem case88: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,51,some 51⟩:=EarlyJoinPairRoute.start _ allAxes222
private def leaf223 := (EarlyJoinPairReceipts.route4400 17)
private theorem leaf224:EarlyJoinPairRoute.Done (4:Fin 18) ⟨⟨64,654,12,2,52,some 52⟩,0,none,288407,none⟩:=EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4418 EarlyJoinPairReceipts.check4418 (none)
private def weight225 := EarlyJoinPairRoute.weight 288407 leaf223 leaf224
theorem case89: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,52,some 52⟩:=EarlyJoinPairRoute.start _ weight225
end Research6969.EarlyJoinHardFit5At080
end Z6969Source2980

-- Source: Research6969.EarlyJoinHardComplete5
section Z6969Source2981
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete5
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_5 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<5):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At000.case0
  · exact EarlyJoinHardFit5At000.case1
  · exact EarlyJoinHardFit5At000.case2
  · exact EarlyJoinHardFit5At000.case3
  · exact EarlyJoinHardFit5At000.case4
private theorem covered5_11 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:5≤j.val) (h:j.val<11):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At000.case5
  · exact EarlyJoinHardFit5At000.case6
  · exact EarlyJoinHardFit5At000.case7
  · exact EarlyJoinHardFit5At000.case8
  · exact EarlyJoinHardFit5At000.case9
  · exact EarlyJoinHardFit5At010.case10
private theorem covered0_11 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<11):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<5
  · exact covered0_5 j l low
  · exact covered5_11 j (by omega) h
private theorem covered11_16 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:11≤j.val) (h:j.val<16):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At010.case11
  · exact EarlyJoinHardFit5At010.case12
  · exact EarlyJoinHardFit5At010.case13
  · exact EarlyJoinHardFit5At010.case14
  · exact EarlyJoinHardFit5At010.case15
private theorem covered16_22 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:16≤j.val) (h:j.val<22):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At010.case16
  · exact EarlyJoinHardFit5At010.case17
  · exact EarlyJoinHardFit5At010.case18
  · exact EarlyJoinHardFit5At010.case19
  · exact EarlyJoinHardFit5At020.case20
  · exact EarlyJoinHardFit5At020.case21
private theorem covered11_22 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:11≤j.val) (h:j.val<22):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<16
  · exact covered11_16 j l low
  · exact covered16_22 j (by omega) h
private theorem covered0_22 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<22):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<11
  · exact covered0_11 j l low
  · exact covered11_22 j (by omega) h
private theorem covered22_27 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:22≤j.val) (h:j.val<27):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At020.case22
  · exact EarlyJoinHardFit5At020.case23
  · exact EarlyJoinHardFit5At020.case24
  · exact EarlyJoinHardFit5At020.case25
  · exact EarlyJoinHardFit5At020.case26
private theorem covered27_33 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:27≤j.val) (h:j.val<33):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At020.case27
  · exact EarlyJoinHardFit5At020.case28
  · exact EarlyJoinHardFit5At020.case29
  · exact EarlyJoinHardFit5At030.case30
  · exact EarlyJoinHardFit5At030.case31
  · exact EarlyJoinHardFit5At030.case32
private theorem covered22_33 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:22≤j.val) (h:j.val<33):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<27
  · exact covered22_27 j l low
  · exact covered27_33 j (by omega) h
private theorem covered33_39 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:33≤j.val) (h:j.val<39):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At030.case33
  · exact EarlyJoinHardFit5At030.case34
  · exact EarlyJoinHardFit5At030.case35
  · exact EarlyJoinHardFit5At030.case36
  · exact EarlyJoinHardFit5At030.case37
  · exact EarlyJoinHardFit5At030.case38
private theorem covered39_45 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:39≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At030.case39
  · exact EarlyJoinHardFit5At040.case40
  · exact EarlyJoinHardFit5At040.case41
  · exact EarlyJoinHardFit5At040.case42
  · exact EarlyJoinHardFit5At040.case43
  · exact EarlyJoinHardFit5At040.case44
private theorem covered33_45 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:33≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<39
  · exact covered33_39 j l low
  · exact covered39_45 j (by omega) h
private theorem covered22_45 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:22≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<33
  · exact covered22_33 j l low
  · exact covered33_45 j (by omega) h
private theorem covered0_45 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<22
  · exact covered0_22 j l low
  · exact covered22_45 j (by omega) h
private theorem covered45_50 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<50):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At040.case45
  · exact EarlyJoinHardFit5At040.case46
  · exact EarlyJoinHardFit5At040.case47
  · exact EarlyJoinHardFit5At040.case48
  · exact EarlyJoinHardFit5At040.case49
private theorem covered50_56 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:50≤j.val) (h:j.val<56):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At050.case50
  · exact EarlyJoinHardFit5At050.case51
  · exact EarlyJoinHardFit5At050.case52
  · exact EarlyJoinHardFit5At050.case53
  · exact EarlyJoinHardFit5At050.case54
  · exact EarlyJoinHardFit5At050.case55
private theorem covered45_56 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<56):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<50
  · exact covered45_50 j l low
  · exact covered50_56 j (by omega) h
private theorem covered56_61 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:56≤j.val) (h:j.val<61):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At050.case56
  · exact EarlyJoinHardFit5At050.case57
  · exact EarlyJoinHardFit5At050.case58
  · exact EarlyJoinHardFit5At050.case59
  · exact EarlyJoinHardFit5At060.case60
private theorem covered61_67 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:61≤j.val) (h:j.val<67):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At060.case61
  · exact EarlyJoinHardFit5At060.case62
  · exact EarlyJoinHardFit5At060.case63
  · exact EarlyJoinHardFit5At060.case64
  · exact EarlyJoinHardFit5At060.case65
  · exact EarlyJoinHardFit5At060.case66
private theorem covered56_67 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:56≤j.val) (h:j.val<67):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<61
  · exact covered56_61 j l low
  · exact covered61_67 j (by omega) h
private theorem covered45_67 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<67):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<56
  · exact covered45_56 j l low
  · exact covered56_67 j (by omega) h
private theorem covered67_72 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:67≤j.val) (h:j.val<72):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At060.case67
  · exact EarlyJoinHardFit5At060.case68
  · exact EarlyJoinHardFit5At060.case69
  · exact EarlyJoinHardFit5At070.case70
  · exact EarlyJoinHardFit5At070.case71
private theorem covered72_78 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:72≤j.val) (h:j.val<78):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At070.case72
  · exact EarlyJoinHardFit5At070.case73
  · exact EarlyJoinHardFit5At070.case74
  · exact EarlyJoinHardFit5At070.case75
  · exact EarlyJoinHardFit5At070.case76
  · exact EarlyJoinHardFit5At070.case77
private theorem covered67_78 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:67≤j.val) (h:j.val<78):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<72
  · exact covered67_72 j l low
  · exact covered72_78 j (by omega) h
private theorem covered78_84 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:78≤j.val) (h:j.val<84):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At070.case78
  · exact EarlyJoinHardFit5At070.case79
  · exact EarlyJoinHardFit5At080.case80
  · exact EarlyJoinHardFit5At080.case81
  · exact EarlyJoinHardFit5At080.case82
  · exact EarlyJoinHardFit5At080.case83
private theorem covered84_90 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:84≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit5At080.case84
  · exact EarlyJoinHardFit5At080.case85
  · exact EarlyJoinHardFit5At080.case86
  · exact EarlyJoinHardFit5At080.case87
  · exact EarlyJoinHardFit5At080.case88
  · exact EarlyJoinHardFit5At080.case89
private theorem covered78_90 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:78≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<84
  · exact covered78_84 j l low
  · exact covered84_90 j (by omega) h
private theorem covered67_90 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:67≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<78
  · exact covered67_78 j l low
  · exact covered78_90 j (by omega) h
private theorem covered45_90 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<67
  · exact covered45_67 j l low
  · exact covered67_90 j (by omega) h
private theorem covered0_90 (j:Fin EarlyJoinHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<45
  · exact covered0_45 j l low
  · exact covered45_90 j (by omega) h
theorem required:EarlyJoinHighPendingSeed5.Required:=fun j=>covered0_90 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete5
end Z6969Source2981

-- Source: Research6969.EarlyJoinHardFit6At000
section Z6969Source2982
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4540 11)
theorem case0: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4540 10)
theorem case1: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4540 9)
theorem case2: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4540 8)
theorem case3: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4540 7)
theorem case4: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4540 14)
theorem case5: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4540 13)
theorem case6: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4540 12)
theorem case7: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨25,27,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4540 19)
theorem case8: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4540 18)
theorem case9: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit6At000
end Z6969Source2982

-- Source: Research6969.PairReceipts228
section Z6969Source2983
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4560 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,2,some 2,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,3,some 3,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,4,some 4,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,5,some 5,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,6,some 6,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,5,separateIntersection⟩]
private theorem paid4560 : EarlyJoinStockPairs.checked rows4560 = true := by decide +kernel
theorem route4560 (i : Fin 20) : (rows4560.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4560 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2983
