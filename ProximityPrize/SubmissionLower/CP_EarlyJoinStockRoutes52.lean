import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes51
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts245
section Z6969Source3008
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4900 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩]
private theorem paid4900 : EarlyJoinStockPairs.checked rows4900 = true := by decide +kernel
theorem route4900 (i : Fin 20) : (rows4900.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4900 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3008

-- Source: Research6969.EarlyJoinHardFit7At000
section Z6969Source3009
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4900 2)
theorem case0: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4900 1)
theorem case1: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4900 0)
theorem case2: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4880 19)
theorem case3: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4880 18)
theorem case4: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4900 4)
theorem case5: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4900 3)
theorem case6: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨25,27,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4900 9)
theorem case7: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4900 8)
theorem case8: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4900 7)
theorem case9: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit7At000
end Z6969Source3009

-- Source: Research6969.EarlyJoinHardFit7At010
section Z6969Source3010
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4900 6)
theorem case10: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4900 5)
theorem case11: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4900 13)
theorem case12: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4900 12)
theorem case13: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4900 11)
theorem case14: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4900 10)
theorem case15: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨28,32,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4900 18)
theorem case16: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4900 17)
theorem case17: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4900 16)
theorem case18: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4900 15)
theorem case19: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit7At010
end Z6969Source3010

-- Source: Research6969.PairReceipts246
section Z6969Source3011
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4920 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,6,⟨(.node 16086322478284363),.intersection,.impossible,293263⟩⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,293263,[EarlyJoinMeasuredChoices.test126],[]⟩,6,markedIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,41,some 48,0,none,385979,[EarlyJoinMeasuredChoices.test1133],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,57,some 60,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test63],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,53,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test69],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,6,surfaceIntersection⟩]
private theorem paid4920 : EarlyJoinStockPairs.checked rows4920 = true := by decide +kernel
theorem route4920 (i : Fin 21) : (rows4920.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4920 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3011

-- Source: Research6969.EarlyJoinHardFit7At020
section Z6969Source3012
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4900 14)
theorem case20: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4920 2)
theorem case21: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4920 1)
theorem case22: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4920 0)
theorem case23: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4900 19)
theorem case24: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨33,40,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4920 9)
theorem case25: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4920 8)
theorem case26: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4920 7)
theorem case27: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4920 6)
theorem case28: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4920 5)
theorem case29: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit7At020
end Z6969Source3012

-- Source: Research6969.PairReceipts247
section Z6969Source3013
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4940 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,52,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,6,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨64,706,12,2,51,some 51,0,some 0,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,1,some 1,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,2,some 2,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,3,some 3,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,4,some 4,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,5,some 5,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,6,some 6,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩]
private theorem paid4940 : EarlyJoinStockPairs.checked rows4940 = true := by decide +kernel
theorem route4940 (i : Fin 19) : (rows4940.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4940 i

def cell4952:EarlyJoinPairCell.Row:=⟨64,706,12,2,52,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test116,EarlyJoinMeasuredChoices.test117],[]⟩
theorem check4952:(cell4952.cap (6:Fin 18)).grade<cell4952.lowerGrade-cell4952.off:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source3013

-- Source: Research6969.EarlyJoinHardFit7At030
section Z6969Source3014
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4920 3)
private def leaf1 := (EarlyJoinPairReceipts.route4920 4)
private def weight2 := EarlyJoinPairRoute.weight 293263 leaf0 leaf1
theorem case30: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route4920 15)
theorem case31: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4920 14)
theorem case32: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4920 13)
theorem case33: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4920 12)
theorem case34: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4920 11)
theorem case35: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4920 10)
theorem case36: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨41,49,9,3,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4940 3)
theorem case37: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route4940 2)
theorem case38: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route4940 1)
theorem case39: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit7At030
end Z6969Source3014

-- Source: Research6969.EarlyJoinHardFit7At040
section Z6969Source3015
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4940 0)
theorem case40: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4920 20)
theorem case41: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4920 19)
theorem case42: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf2
private def terminalLeaf7070 := (EarlyJoinPairReceipts.route4920 17)
private def terminalLeaf7071 := (EarlyJoinPairReceipts.route4920 18)
private def leaf3 := EarlyJoinPairRoute.splitSeed 52 terminalLeaf7070 terminalLeaf7071
theorem case43: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4920 16)
theorem case44: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,2,57,some 60⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4940 10)
theorem case45: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4940 9)
theorem case46: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4940 8)
theorem case47: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4940 7)
theorem case48: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4940 6)
theorem case49: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit7At040
end Z6969Source3015

-- Source: Research6969.PairReceipts253
section Z6969Source3016
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5060 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,706,12,2,45,some 46,0,none,257319,[EarlyJoinMeasuredChoices.test55,EarlyJoinMeasuredChoices.test56],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,41,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,6,⟨(.node 8044526736652215),.intersection,.impossible,294092⟩⟩,
  ⟨⟨64,706,12,2,41,some 44,0,none,294092,[EarlyJoinMeasuredChoices.test124,EarlyJoinMeasuredChoices.test140],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,6,⟨(.node 8049453123893304),.intersection,.impossible,296579⟩⟩,
  ⟨⟨64,706,12,2,37,some 40,0,none,296579,[EarlyJoinMeasuredChoices.test158],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,6,⟨(.node 8056009602344155),.intersection,.impossible,298829⟩⟩,
  ⟨⟨64,706,12,2,33,some 36,0,none,298829,[EarlyJoinMeasuredChoices.test156,EarlyJoinMeasuredChoices.test161],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,6,⟨(.node 8065035025852054),.intersection,.impossible,300842⟩⟩,
  ⟨⟨64,706,12,2,29,some 32,0,none,300842,[EarlyJoinMeasuredChoices.test164,EarlyJoinMeasuredChoices.test165],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,27,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test37],[]⟩,6,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨64,706,12,2,27,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test168,EarlyJoinMeasuredChoices.test169],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,25,some 26,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,6,⟨(.node 8088170404923184),.intersection,.impossible,303418⟩⟩,
  ⟨⟨64,706,12,2,25,some 26,0,none,303418,[EarlyJoinMeasuredChoices.test167,EarlyJoinMeasuredChoices.test172],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,23,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test29,EarlyJoinMeasuredChoices.test32],[]⟩,6,⟨(.node 31087326890584276),.intersection,.impossible,307280⟩⟩,
  ⟨⟨64,706,12,2,23,some 24,0,none,307280,[EarlyJoinMeasuredChoices.test425],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,17,some 20,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,13,some 16,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,9,some 12,0,none,257319,[],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩]
private theorem paid5060 : EarlyJoinStockPairs.checked rows5060 = true := by decide +kernel
theorem route5060 (i : Fin 20) : (rows5060.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5060 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3016

-- Source: Research6969.EarlyJoinHardFit7At050
section Z6969Source3017
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4940 5)
theorem case50: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4940 4)
theorem case51: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5060 18)
theorem case52: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5060 17)
theorem case53: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5060 16)
theorem case54: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5060 15)
theorem case55: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5060 13)
private def leaf7 := (EarlyJoinPairReceipts.route5060 14)
private def weight8 := EarlyJoinPairRoute.weight 307280 leaf6 leaf7
theorem case56: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,23,some 24⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route5060 11)
private def leaf10 := (EarlyJoinPairReceipts.route5060 12)
private def weight11 := EarlyJoinPairRoute.weight 303418 leaf9 leaf10
theorem case57: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,25,some 26⟩:=EarlyJoinPairRoute.start _ weight11
private def leaf12 := (EarlyJoinPairReceipts.route5060 9)
private def leaf13 := (EarlyJoinPairReceipts.route5060 10)
private def weight14 := EarlyJoinPairRoute.weight 302619 leaf12 leaf13
theorem case58: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,27,some 28⟩:=EarlyJoinPairRoute.start _ weight14
private def leaf15 := (EarlyJoinPairReceipts.route5060 7)
private def leaf16 := (EarlyJoinPairReceipts.route5060 8)
private def weight17 := EarlyJoinPairRoute.weight 300842 leaf15 leaf16
theorem case59: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ weight17
end Research6969.EarlyJoinHardFit7At050
end Z6969Source3017

-- Source: Research6969.PairReceipts248
section Z6969Source3018
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4960 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,706,12,2,51,some 51,7,some 7,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,8,some 8,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,9,some 9,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,10,some 10,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,11,some 11,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1774]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,12,some 12,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1775]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,13,some 13,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1776]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,14,some 14,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1777]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,15,some 15,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1778]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,16,some 16,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1779]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,17,some 17,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1780]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,18,some 18,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1781]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,19,some 19,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1782]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,51,some 51,20,some 20,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1783]⟩,6,markedAxisIntersection⟩]
private theorem paid4960 : EarlyJoinStockPairs.checked rows4960 = true := by decide +kernel
theorem route4960 (i : Fin 14) : (rows4960.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4960 i

def cell4974:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,21,some 21,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784]⟩
theorem check4974:(cell4974.cap (6:Fin 18)).grade<cell4974.lowerGrade-cell4974.off:=by decide +kernel
def cell4975:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,22,some 22,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4975:(cell4975.cap (6:Fin 18)).grade<cell4975.lowerGrade-cell4975.off:=by decide +kernel
def cell4976:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,23,some 23,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4976:(cell4976.cap (6:Fin 18)).grade<cell4976.lowerGrade-cell4976.off:=by decide +kernel
def cell4977:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,24,some 24,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1787]⟩
theorem check4977:(cell4977.cap (6:Fin 18)).grade<cell4977.lowerGrade-cell4977.off:=by decide +kernel
def cell4978:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,25,some 25,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788]⟩
theorem check4978:(cell4978.cap (6:Fin 18)).grade<cell4978.lowerGrade-cell4978.off:=by decide +kernel
def cell4979:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,26,some 26,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4979:(cell4979.cap (6:Fin 18)).grade<cell4979.lowerGrade-cell4979.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3018

-- Source: Research6969.PairReceipts249
section Z6969Source3019
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4980:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,27,some 27,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4980:(cell4980.cap (6:Fin 18)).grade<cell4980.lowerGrade-cell4980.off:=by decide +kernel
def cell4981:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,28,some 28,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791]⟩
theorem check4981:(cell4981.cap (6:Fin 18)).grade<cell4981.lowerGrade-cell4981.off:=by decide +kernel
def cell4982:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,29,some 29,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4982:(cell4982.cap (6:Fin 18)).grade<cell4982.lowerGrade-cell4982.off:=by decide +kernel
def cell4983:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,30,some 30,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4983:(cell4983.cap (6:Fin 18)).grade<cell4983.lowerGrade-cell4983.off:=by decide +kernel
def cell4984:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,31,some 31,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4984:(cell4984.cap (6:Fin 18)).grade<cell4984.lowerGrade-cell4984.off:=by decide +kernel
def cell4985:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,32,some 32,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795]⟩
theorem check4985:(cell4985.cap (6:Fin 18)).grade<cell4985.lowerGrade-cell4985.off:=by decide +kernel
def cell4986:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,33,some 33,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4986:(cell4986.cap (6:Fin 18)).grade<cell4986.lowerGrade-cell4986.off:=by decide +kernel
def cell4987:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,34,some 34,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4987:(cell4987.cap (6:Fin 18)).grade<cell4987.lowerGrade-cell4987.off:=by decide +kernel
def cell4988:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,35,some 35,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798]⟩
theorem check4988:(cell4988.cap (6:Fin 18)).grade<cell4988.lowerGrade-cell4988.off:=by decide +kernel
def cell4989:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,36,some 36,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4989:(cell4989.cap (6:Fin 18)).grade<cell4989.lowerGrade-cell4989.off:=by decide +kernel
def cell4990:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,37,some 37,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4990:(cell4990.cap (6:Fin 18)).grade<cell4990.lowerGrade-cell4990.off:=by decide +kernel
def cell4991:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,38,some 38,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4991:(cell4991.cap (6:Fin 18)).grade<cell4991.lowerGrade-cell4991.off:=by decide +kernel
def cell4992:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,39,some 39,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802]⟩
theorem check4992:(cell4992.cap (6:Fin 18)).grade<cell4992.lowerGrade-cell4992.off:=by decide +kernel
def cell4993:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,40,some 40,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4993:(cell4993.cap (6:Fin 18)).grade<cell4993.lowerGrade-cell4993.off:=by decide +kernel
def cell4994:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,41,some 41,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4994:(cell4994.cap (6:Fin 18)).grade<cell4994.lowerGrade-cell4994.off:=by decide +kernel
def cell4995:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,42,some 42,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4995:(cell4995.cap (6:Fin 18)).grade<cell4995.lowerGrade-cell4995.off:=by decide +kernel
def cell4996:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,43,some 43,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4996:(cell4996.cap (6:Fin 18)).grade<cell4996.lowerGrade-cell4996.off:=by decide +kernel
def cell4997:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,44,some 44,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4997:(cell4997.cap (6:Fin 18)).grade<cell4997.lowerGrade-cell4997.off:=by decide +kernel
def cell4998:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,45,some 45,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4998:(cell4998.cap (6:Fin 18)).grade<cell4998.lowerGrade-cell4998.off:=by decide +kernel
def cell4999:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,46,some 46,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4999:(cell4999.cap (6:Fin 18)).grade<cell4999.lowerGrade-cell4999.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3019
