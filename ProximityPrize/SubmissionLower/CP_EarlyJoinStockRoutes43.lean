import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes42
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts173
section Z6969Source2900
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3460 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,13,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1830]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1831]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1832]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1833]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1834]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test770],[EarlyJoinAxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,3,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,4,some 8,0,none,257319,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨25,27,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,3,markedIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test831],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,3,surfaceIntersection⟩]
private theorem paid3460 : EarlyJoinStockPairs.checked rows3460 = true := by decide +kernel
theorem route3460 (i : Fin 20) : (rows3460.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3460 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2900

-- Source: Research6969.EarlyJoinHardFit4At000
section Z6969Source2901
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3420 9)
theorem case0: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3420 8)
theorem case1: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route3420 7)
theorem case2: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route3420 6)
theorem case3: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route3420 5)
theorem case4: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route3420 3)
private def leaf6 := (EarlyJoinPairReceipts.route3420 4)
private def weight7 := EarlyJoinPairRoute.weight 302619 leaf5 leaf6
theorem case5: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight7
private def leaf8 := (EarlyJoinPairReceipts.route3460 8)
theorem case6: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf8
private theorem allAxes42:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨23,24,9,3,13,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route3440 11),
    (EarlyJoinPairReceipts.route3440 12),
    (EarlyJoinPairReceipts.route3440 13),
    (EarlyJoinPairReceipts.route3440 14),
    (EarlyJoinPairReceipts.route3440 15),
    (EarlyJoinPairReceipts.route3440 16),
    (EarlyJoinPairReceipts.route3440 17),
    (EarlyJoinPairReceipts.route3440 18),
    (EarlyJoinPairReceipts.route3440 19),
    (EarlyJoinPairReceipts.route3460 0),
    (EarlyJoinPairReceipts.route3460 1),
    (EarlyJoinPairReceipts.route3460 2),
    (EarlyJoinPairReceipts.route3460 3),
    (EarlyJoinPairReceipts.route3460 4),
    (EarlyJoinPairReceipts.route3460 5),
    (EarlyJoinPairReceipts.route3460 6),
    (EarlyJoinPairReceipts.route3460 7),
    trivial⟩)
theorem case7: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ allAxes42
private theorem allAxes84:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨23,24,9,3,17,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route3420 10),
    (EarlyJoinPairReceipts.route3420 11),
    (EarlyJoinPairReceipts.route3420 12),
    (EarlyJoinPairReceipts.route3420 13),
    (EarlyJoinPairReceipts.route3420 14),
    (EarlyJoinPairReceipts.route3420 15),
    (EarlyJoinPairReceipts.route3420 16),
    (EarlyJoinPairReceipts.route3420 17),
    (EarlyJoinPairReceipts.route3420 18),
    (EarlyJoinPairReceipts.route3420 19),
    (EarlyJoinPairReceipts.route3440 0),
    (EarlyJoinPairReceipts.route3440 1),
    (EarlyJoinPairReceipts.route3440 2),
    (EarlyJoinPairReceipts.route3440 3),
    (EarlyJoinPairReceipts.route3440 4),
    (EarlyJoinPairReceipts.route3440 5),
    (EarlyJoinPairReceipts.route3440 6),
    (EarlyJoinPairReceipts.route3440 7),
    (EarlyJoinPairReceipts.route3440 8),
    (EarlyJoinPairReceipts.route3440 9),
    (EarlyJoinPairReceipts.route3440 10),
    trivial⟩)
theorem case8: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨23,24,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ allAxes84
private def leaf85 := (EarlyJoinPairReceipts.route3460 15)
theorem case9: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf85
end Research6969.EarlyJoinHardFit4At000
end Z6969Source2901

-- Source: Research6969.PairReceipts174
section Z6969Source2902
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,15,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,3,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257319,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,15,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,markedIntersection⟩]
private theorem paid3480 : EarlyJoinStockPairs.checked rows3480 = true := by decide +kernel
theorem route3480 (i : Fin 20) : (rows3480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3480 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2902

-- Source: Research6969.EarlyJoinHardFit4At010
section Z6969Source2903
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3460 14)
theorem case10: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3460 13)
theorem case11: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route3460 12)
theorem case12: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route3460 11)
theorem case13: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route3460 9)
private def leaf5 := (EarlyJoinPairReceipts.route3460 10)
private def weight6 := EarlyJoinPairRoute.weight 302619 leaf4 leaf5
theorem case14: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight6
private def leaf7 := (EarlyJoinPairReceipts.route3480 2)
theorem case15: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route3480 1)
theorem case16: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route3480 0)
theorem case17: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,15,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route3460 19)
theorem case18: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route3460 18)
theorem case19: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit4At010
end Z6969Source2903

-- Source: Research6969.EarlyJoinHardFit4At020
section Z6969Source2904
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3460 17)
theorem case20: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3460 16)
theorem case21: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route3480 10)
theorem case22: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route3480 9)
theorem case23: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route3480 8)
theorem case24: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route3480 7)
theorem case25: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route3480 6)
theorem case26: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route3480 4)
private def leaf8 := (EarlyJoinPairReceipts.route3480 5)
private def weight9 := EarlyJoinPairRoute.weight 302619 leaf7 leaf8
theorem case27: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight9
private def leaf10 := (EarlyJoinPairReceipts.route3480 3)
theorem case28: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route3480 18)
theorem case29: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit4At020
end Z6969Source2904

-- Source: Research6969.PairReceipts175
section Z6969Source2905
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3500 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,3,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257319,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,3,33,some 39,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,40,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1120],[]⟩,3,markedIntersection⟩,
  ⟨⟨33,40,9,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,15,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩]
private theorem paid3500 : EarlyJoinStockPairs.checked rows3500 = true := by decide +kernel
theorem route3500 (i : Fin 21) : (rows3500.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3500 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2905

-- Source: Research6969.EarlyJoinHardFit4At030
section Z6969Source2906
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3480 17)
theorem case30: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3480 16)
theorem case31: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,15,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route3480 15)
theorem case32: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route3480 14)
theorem case33: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route3480 13)
theorem case34: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route3480 12)
theorem case35: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route3480 11)
theorem case36: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨28,32,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route3500 7)
theorem case37: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route3500 6)
theorem case38: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route3500 5)
theorem case39: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit4At030
end Z6969Source2906

-- Source: Research6969.EarlyJoinHardFit4At040
section Z6969Source2907
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3500 4)
theorem case40: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3500 3)
theorem case41: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route3500 1)
private def leaf3 := (EarlyJoinPairReceipts.route3500 2)
private def weight4 := EarlyJoinPairRoute.weight 302619 leaf2 leaf3
theorem case42: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight4
private def leaf5 := (EarlyJoinPairReceipts.route3500 0)
theorem case43: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route3480 19)
theorem case44: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route3500 18)
theorem case45: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route3500 17)
theorem case46: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route3500 16)
theorem case47: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,15,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route3500 15)
theorem case48: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route3500 14)
theorem case49: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit4At040
end Z6969Source2907

-- Source: Research6969.PairReceipts179
section Z6969Source2908
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3580:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,62,some 62,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check3580:(cell3580.cap (3:Fin 18)).grade<cell3580.lowerGrade-cell3580.off:=by decide +kernel
def cell3581:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,63,some 63,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check3581:(cell3581.cap (3:Fin 18)).grade<cell3581.lowerGrade-cell3581.off:=by decide +kernel
def cell3582:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,64,some 64,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check3582:(cell3582.cap (3:Fin 18)).grade<cell3582.lowerGrade-cell3582.off:=by decide +kernel
private def rows3583 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,3,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,4,some 8,0,none,257319,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,3,65,some 96,0,none,385979,[EarlyJoinMeasuredChoices.test1146,EarlyJoinMeasuredChoices.test1147],[]⟩,3,markedIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,0,none,385979,[EarlyJoinMeasuredChoices.test1139],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,0,none,385979,[EarlyJoinMeasuredChoices.test1133],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,37,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1079],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩]
private theorem paid3583 : EarlyJoinStockPairs.checked rows3583 = true := by decide +kernel
theorem route3583 (i : Fin 17) : (rows3583.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3583 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2908

-- Source: Research6969.EarlyJoinHardFit4At050
section Z6969Source2909
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3500 13)
theorem case50: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3500 12)
theorem case51: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route3500 11)
theorem case52: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route3500 10)
theorem case53: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf3
private def terminalLeaf7000 := (EarlyJoinPairReceipts.route3500 8)
private def terminalLeaf7001 := (EarlyJoinPairReceipts.route3500 9)
private def leaf4 := EarlyJoinPairRoute.splitSeed 39 terminalLeaf7000 terminalLeaf7001
theorem case54: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨33,40,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route3583 9)
theorem case55: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨41,49,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route3583 8)
theorem case56: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route3583 7)
theorem case57: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route3583 6)
theorem case58: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route3583 5)
theorem case59: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit4At050
end Z6969Source2909

-- Source: Research6969.PairReceipts176
section Z6969Source2910
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3520 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,2,some 2,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,3,some 3,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,4,some 4,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,5,some 5,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,6,some 6,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,7,some 7,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,8,some 8,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,9,some 9,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,10,some 10,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,11,some 11,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1774]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,12,some 12,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1775]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,13,some 13,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1776]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,14,some 14,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1777]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,15,some 15,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1778]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,16,some 16,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1779]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784]⟩,3,markedAxisIntersection⟩]
private theorem paid3520 : EarlyJoinStockPairs.checked rows3520 = true := by decide +kernel
theorem route3520 (i : Fin 20) : (rows3520.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3520 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2910

-- Source: Research6969.PairReceipts177
section Z6969Source2911
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3540 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1785]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1787]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩,3,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩,3,markedAxisIntersection⟩]
private theorem paid3540 : EarlyJoinStockPairs.checked rows3540 = true := by decide +kernel
theorem route3540 (i : Fin 10) : (rows3540.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3540 i

def cell3550:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795]⟩
theorem check3550:(cell3550.cap (3:Fin 18)).grade<cell3550.lowerGrade-cell3550.off:=by decide +kernel
def cell3551:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3551:(cell3551.cap (3:Fin 18)).grade<cell3551.lowerGrade-cell3551.off:=by decide +kernel
def cell3552:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3552:(cell3552.cap (3:Fin 18)).grade<cell3552.lowerGrade-cell3552.off:=by decide +kernel
def cell3553:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798]⟩
theorem check3553:(cell3553.cap (3:Fin 18)).grade<cell3553.lowerGrade-cell3553.off:=by decide +kernel
def cell3554:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3554:(cell3554.cap (3:Fin 18)).grade<cell3554.lowerGrade-cell3554.off:=by decide +kernel
def cell3555:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3555:(cell3555.cap (3:Fin 18)).grade<cell3555.lowerGrade-cell3555.off:=by decide +kernel
def cell3556:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3556:(cell3556.cap (3:Fin 18)).grade<cell3556.lowerGrade-cell3556.off:=by decide +kernel
def cell3557:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802]⟩
theorem check3557:(cell3557.cap (3:Fin 18)).grade<cell3557.lowerGrade-cell3557.off:=by decide +kernel
def cell3558:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3558:(cell3558.cap (3:Fin 18)).grade<cell3558.lowerGrade-cell3558.off:=by decide +kernel
def cell3559:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3559:(cell3559.cap (3:Fin 18)).grade<cell3559.lowerGrade-cell3559.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2911
