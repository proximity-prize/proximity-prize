import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes15
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit3At040
section Z6969Source2768
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2600 17)
theorem case40: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2600 16)
theorem case41: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2600 15)
theorem case42: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private theorem allAxes36:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨28,32,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route2580 18),
    (EarlyJoinBridgePairReceipts.route2580 19),
    (EarlyJoinBridgePairReceipts.route2600 0),
    (EarlyJoinBridgePairReceipts.route2600 1),
    (EarlyJoinBridgePairReceipts.route2600 2),
    (EarlyJoinBridgePairReceipts.route2600 3),
    (EarlyJoinBridgePairReceipts.route2600 4),
    (EarlyJoinBridgePairReceipts.route2600 5),
    (EarlyJoinBridgePairReceipts.route2600 6),
    (EarlyJoinBridgePairReceipts.route2600 7),
    (EarlyJoinBridgePairReceipts.route2600 8),
    (EarlyJoinBridgePairReceipts.route2600 9),
    (EarlyJoinBridgePairReceipts.route2600 10),
    (EarlyJoinBridgePairReceipts.route2600 11),
    (EarlyJoinBridgePairReceipts.route2600 12),
    (EarlyJoinBridgePairReceipts.route2600 13),
    (EarlyJoinBridgePairReceipts.route2600 14),
    trivial⟩)
theorem case43: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes36
private theorem allAxes72:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨28,32,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route2580 0),
    (EarlyJoinBridgePairReceipts.route2580 1),
    (EarlyJoinBridgePairReceipts.route2580 2),
    (EarlyJoinBridgePairReceipts.route2580 3),
    (EarlyJoinBridgePairReceipts.route2580 4),
    (EarlyJoinBridgePairReceipts.route2580 5),
    (EarlyJoinBridgePairReceipts.route2580 6),
    (EarlyJoinBridgePairReceipts.route2580 7),
    (EarlyJoinBridgePairReceipts.route2580 8),
    (EarlyJoinBridgePairReceipts.route2580 9),
    (EarlyJoinBridgePairReceipts.route2580 10),
    (EarlyJoinBridgePairReceipts.route2580 11),
    (EarlyJoinBridgePairReceipts.route2580 12),
    (EarlyJoinBridgePairReceipts.route2580 13),
    (EarlyJoinBridgePairReceipts.route2580 14),
    (EarlyJoinBridgePairReceipts.route2580 15),
    (EarlyJoinBridgePairReceipts.route2580 16),
    (EarlyJoinBridgePairReceipts.route2580 17),
    trivial⟩)
theorem case44: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes72
private def leaf73 := (EarlyJoinBridgePairReceipts.route2560 19)
theorem case45: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf73
private theorem allAxes113:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨28,32,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route2540 19),
    (EarlyJoinBridgePairReceipts.route2560 0),
    (EarlyJoinBridgePairReceipts.route2560 1),
    (EarlyJoinBridgePairReceipts.route2560 2),
    (EarlyJoinBridgePairReceipts.route2560 3),
    (EarlyJoinBridgePairReceipts.route2560 4),
    (EarlyJoinBridgePairReceipts.route2560 5),
    (EarlyJoinBridgePairReceipts.route2560 6),
    (EarlyJoinBridgePairReceipts.route2560 7),
    (EarlyJoinBridgePairReceipts.route2560 8),
    (EarlyJoinBridgePairReceipts.route2560 9),
    (EarlyJoinBridgePairReceipts.route2560 10),
    (EarlyJoinBridgePairReceipts.route2560 11),
    (EarlyJoinBridgePairReceipts.route2560 12),
    (EarlyJoinBridgePairReceipts.route2560 13),
    (EarlyJoinBridgePairReceipts.route2560 14),
    (EarlyJoinBridgePairReceipts.route2560 15),
    (EarlyJoinBridgePairReceipts.route2560 16),
    (EarlyJoinBridgePairReceipts.route2560 17),
    (EarlyJoinBridgePairReceipts.route2560 18),
    trivial⟩)
theorem case46: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes113
private theorem allAxes155:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨28,32,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route2520 18),
    (EarlyJoinBridgePairReceipts.route2520 19),
    (EarlyJoinBridgePairReceipts.route2540 0),
    (EarlyJoinBridgePairReceipts.route2540 1),
    (EarlyJoinBridgePairReceipts.route2540 2),
    (EarlyJoinBridgePairReceipts.route2540 3),
    (EarlyJoinBridgePairReceipts.route2540 4),
    (EarlyJoinBridgePairReceipts.route2540 5),
    (EarlyJoinBridgePairReceipts.route2540 6),
    (EarlyJoinBridgePairReceipts.route2540 7),
    (EarlyJoinBridgePairReceipts.route2540 8),
    (EarlyJoinBridgePairReceipts.route2540 9),
    (EarlyJoinBridgePairReceipts.route2540 10),
    (EarlyJoinBridgePairReceipts.route2540 11),
    (EarlyJoinBridgePairReceipts.route2540 12),
    (EarlyJoinBridgePairReceipts.route2540 13),
    (EarlyJoinBridgePairReceipts.route2540 14),
    (EarlyJoinBridgePairReceipts.route2540 15),
    (EarlyJoinBridgePairReceipts.route2540 16),
    (EarlyJoinBridgePairReceipts.route2540 17),
    (EarlyJoinBridgePairReceipts.route2540 18),
    trivial⟩)
theorem case47: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes155
private def leaf156 := (EarlyJoinBridgePairReceipts.route2520 17)
theorem case48: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ leaf156
private def leaf157 := (EarlyJoinBridgePairReceipts.route2520 16)
theorem case49: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf157
end Research6969.EarlyJoinBridgeHardFit3At040
end Z6969Source2768

-- Source: Research6969.PairReceipts131
section Z6969Source2769
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2620 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,⟨(.node 8036199416471540),.intersection,.impossible,278061⟩⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,278061,[EarlyJoinBridgeMeasuredChoices.test104],[]⟩,2,markedIntersection⟩,
  ⟨⟨33,40,9,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨33,40,9,2,25,some 26,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,27,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test169],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29],[]⟩,2,⟨(.node 12156969814651320),.intersection,.impossible,305537⟩⟩,
  ⟨⟨33,40,9,2,23,some 24,0,none,305537,[EarlyJoinBridgeMeasuredChoices.test299],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,25,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,22,some 22,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test882],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 21,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,2,surfaceIntersection⟩]
private theorem paid2620 : EarlyJoinBridgeStockPairs.checked rows2620 = true := by decide +kernel
theorem route2620 (i : Fin 21) : (rows2620.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2620 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2769

-- Source: Research6969.PairReceipts270
section Z6969Source2770
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5400:EarlyJoinBridgePairCell.Row:=⟨28,32,9,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩
theorem check5400:EarlyJoinBridgeThreeRule.check cell5400 (2:Fin 18)=true:=by decide +kernel
def cell5401:EarlyJoinBridgePairCell.Row:=⟨33,40,9,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩
theorem check5401:EarlyJoinBridgeThreeRule.check cell5401 (2:Fin 18)=true:=by decide +kernel
def cell5402:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,65,some 96,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1146,EarlyJoinBridgeMeasuredChoices.test1147],[]⟩
theorem check5402:EarlyJoinBridgeThreeRule.check cell5402 (2:Fin 18)=true:=by decide +kernel
def cell5403:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,49,some 64,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1143],[]⟩
theorem check5403:EarlyJoinBridgeThreeRule.check cell5403 (2:Fin 18)=true:=by decide +kernel
private def rows5404 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,50,10,3,37,some 37,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,37,some 37,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,surfaceIntersection⟩]
private theorem paid5404 : EarlyJoinBridgeStockPairs.checked rows5404 = true := by decide +kernel
theorem route5404 (i : Fin 10) : (rows5404.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5404 i

def cell5414:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1831]⟩
theorem check5414:EarlyJoinBridgeThreeRule.check cell5414 (2:Fin 18)=true:=by decide +kernel
def cell5415:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5415:EarlyJoinBridgeThreeRule.check cell5415 (2:Fin 18)=true:=by decide +kernel
def cell5416:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5416:EarlyJoinBridgeThreeRule.check cell5416 (2:Fin 18)=true:=by decide +kernel
def cell5417:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5417:EarlyJoinBridgeThreeRule.check cell5417 (2:Fin 18)=true:=by decide +kernel
def cell5418:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5418:EarlyJoinBridgeThreeRule.check cell5418 (2:Fin 18)=true:=by decide +kernel
def cell5419:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,37,some 37,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5419:EarlyJoinBridgeThreeRule.check cell5419 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2770

-- Source: Research6969.EarlyJoinBridgeHardFit3At050
section Z6969Source2771
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2520 15)
theorem case50: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private theorem leaf1:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨28,32,9,3,25,some 28⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5400 EarlyJoinBridgePairReceipts.check5400 (by decide) (none)
theorem case51: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2620 14)
theorem case52: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2620 13)
theorem case53: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2620 12)
theorem case54: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2620 11)
theorem case55: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2620 10)
theorem case56: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route2620 8)
private def leaf8 := (EarlyJoinBridgePairReceipts.route2620 9)
private def weight9 := EarlyJoinBridgePairRoute.weight 305537 leaf7 leaf8
theorem case57: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight9
private def leaf10 := (EarlyJoinBridgePairReceipts.route2620 5)
private def terminalLeaf7060 := (EarlyJoinBridgePairReceipts.route2620 6)
private def terminalLeaf7061 := (EarlyJoinBridgePairReceipts.route2620 7)
private def leaf11 := EarlyJoinBridgePairRoute.splitSeed 26 terminalLeaf7060 terminalLeaf7061
private def weight12 := EarlyJoinBridgePairRoute.weight 302577 leaf10 leaf11
theorem case58: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight12
private def leaf13 := (EarlyJoinBridgePairReceipts.route2620 4)
theorem case59: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf13
end Research6969.EarlyJoinBridgeHardFit3At050
end Z6969Source2771

-- Source: Research6969.PairReceipts133
section Z6969Source2772
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2660 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,18,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test831],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩]
private theorem paid2660 : EarlyJoinBridgeStockPairs.checked rows2660 = true := by decide +kernel
theorem route2660 (i : Fin 20) : (rows2660.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2660 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2772

-- Source: Research6969.PairReceipts134
section Z6969Source2773
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2680 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,15,some 15,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test797],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩]
private theorem paid2680 : EarlyJoinBridgeStockPairs.checked rows2680 = true := by decide +kernel
theorem route2680 (i : Fin 20) : (rows2680.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2680 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2773

-- Source: Research6969.PairReceipts135
section Z6969Source2774
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2700 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,4,25,some 28,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1272],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,65,some 96,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test86,EarlyJoinBridgeMeasuredChoices.test87],[]⟩,2,markedIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1774]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1775]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1776]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1777]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1778]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1779]⟩,2,markedAxisIntersection⟩]
private theorem paid2700 : EarlyJoinBridgeStockPairs.checked rows2700 = true := by decide +kernel
theorem route2700 (i : Fin 20) : (rows2700.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2700 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2774

-- Source: Research6969.EarlyJoinBridgeHardFit3At060
section Z6969Source2775
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2620 3)
theorem case60: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2620 2)
theorem case61: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2620 0)
private def leaf3 := (EarlyJoinBridgePairReceipts.route2620 1)
private def weight4 := EarlyJoinBridgePairRoute.weight 278061 leaf2 leaf3
theorem case62: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ weight4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2600 19)
theorem case63: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,2,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2700 0)
theorem case64: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route2680 19)
theorem case65: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2680 18)
theorem case66: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2680 17)
theorem case67: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private theorem allAxes43:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨33,40,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route2680 0),
    (EarlyJoinBridgePairReceipts.route2680 1),
    (EarlyJoinBridgePairReceipts.route2680 2),
    (EarlyJoinBridgePairReceipts.route2680 3),
    (EarlyJoinBridgePairReceipts.route2680 4),
    (EarlyJoinBridgePairReceipts.route2680 5),
    (EarlyJoinBridgePairReceipts.route2680 6),
    (EarlyJoinBridgePairReceipts.route2680 7),
    (EarlyJoinBridgePairReceipts.route2680 8),
    (EarlyJoinBridgePairReceipts.route2680 9),
    (EarlyJoinBridgePairReceipts.route2680 10),
    (EarlyJoinBridgePairReceipts.route2680 11),
    (EarlyJoinBridgePairReceipts.route2680 12),
    (EarlyJoinBridgePairReceipts.route2680 13),
    (EarlyJoinBridgePairReceipts.route2680 14),
    (EarlyJoinBridgePairReceipts.route2680 15),
    (EarlyJoinBridgePairReceipts.route2680 16),
    trivial⟩)
theorem case68: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes43
private theorem allAxes79:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨33,40,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route2660 2),
    (EarlyJoinBridgePairReceipts.route2660 3),
    (EarlyJoinBridgePairReceipts.route2660 4),
    (EarlyJoinBridgePairReceipts.route2660 5),
    (EarlyJoinBridgePairReceipts.route2660 6),
    (EarlyJoinBridgePairReceipts.route2660 7),
    (EarlyJoinBridgePairReceipts.route2660 8),
    (EarlyJoinBridgePairReceipts.route2660 9),
    (EarlyJoinBridgePairReceipts.route2660 10),
    (EarlyJoinBridgePairReceipts.route2660 11),
    (EarlyJoinBridgePairReceipts.route2660 12),
    (EarlyJoinBridgePairReceipts.route2660 13),
    (EarlyJoinBridgePairReceipts.route2660 14),
    (EarlyJoinBridgePairReceipts.route2660 15),
    (EarlyJoinBridgePairReceipts.route2660 16),
    (EarlyJoinBridgePairReceipts.route2660 17),
    (EarlyJoinBridgePairReceipts.route2660 18),
    (EarlyJoinBridgePairReceipts.route2660 19),
    trivial⟩)
theorem case69: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes79
end Research6969.EarlyJoinBridgeHardFit3At060
end Z6969Source2775

-- Source: Research6969.PairReceipts132
section Z6969Source2776
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2640 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,20,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test856],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨33,40,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid2640 : EarlyJoinBridgeStockPairs.checked rows2640 = true := by decide +kernel
theorem route2640 (i : Fin 20) : (rows2640.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2640 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2776

-- Source: Research6969.EarlyJoinBridgeHardFit3At070
section Z6969Source2777
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2660 1)
theorem case70: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private theorem allAxes40:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨33,40,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route2640 1),
    (EarlyJoinBridgePairReceipts.route2640 2),
    (EarlyJoinBridgePairReceipts.route2640 3),
    (EarlyJoinBridgePairReceipts.route2640 4),
    (EarlyJoinBridgePairReceipts.route2640 5),
    (EarlyJoinBridgePairReceipts.route2640 6),
    (EarlyJoinBridgePairReceipts.route2640 7),
    (EarlyJoinBridgePairReceipts.route2640 8),
    (EarlyJoinBridgePairReceipts.route2640 9),
    (EarlyJoinBridgePairReceipts.route2640 10),
    (EarlyJoinBridgePairReceipts.route2640 11),
    (EarlyJoinBridgePairReceipts.route2640 12),
    (EarlyJoinBridgePairReceipts.route2640 13),
    (EarlyJoinBridgePairReceipts.route2640 14),
    (EarlyJoinBridgePairReceipts.route2640 15),
    (EarlyJoinBridgePairReceipts.route2640 16),
    (EarlyJoinBridgePairReceipts.route2640 17),
    (EarlyJoinBridgePairReceipts.route2640 18),
    (EarlyJoinBridgePairReceipts.route2640 19),
    (EarlyJoinBridgePairReceipts.route2660 0),
    trivial⟩)
theorem case71: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes40
private def leaf41 := (EarlyJoinBridgePairReceipts.route2640 0)
theorem case72: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf41
private def leaf42 := (EarlyJoinBridgePairReceipts.route2620 20)
theorem case73: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ leaf42
private def leaf43 := (EarlyJoinBridgePairReceipts.route2620 19)
theorem case74: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf43
private def leaf44 := (EarlyJoinBridgePairReceipts.route2620 18)
theorem case75: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf44
private def leaf45 := (EarlyJoinBridgePairReceipts.route2620 17)
theorem case76: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf45
private def leaf46 := (EarlyJoinBridgePairReceipts.route2620 16)
theorem case77: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf46
private def leaf47 := (EarlyJoinBridgePairReceipts.route2620 15)
theorem case78: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf47
private theorem leaf48:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨33,40,9,3,33,some 40⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5401 EarlyJoinBridgePairReceipts.check5401 (by decide) (none)
theorem case79: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf48
end Research6969.EarlyJoinBridgeHardFit3At070
end Z6969Source2777

-- Source: Research6969.PairReceipts138
section Z6969Source2778
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2760:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,57,some 57,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2760:(cell2760.cap (2:Fin 18)).grade<cell2760.lowerGrade-cell2760.off:=by decide +kernel
def cell2761:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,58,some 58,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2761:(cell2761.cap (2:Fin 18)).grade<cell2761.lowerGrade-cell2761.off:=by decide +kernel
def cell2762:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,59,some 59,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2762:(cell2762.cap (2:Fin 18)).grade<cell2762.lowerGrade-cell2762.off:=by decide +kernel
def cell2763:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,60,some 60,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2763:(cell2763.cap (2:Fin 18)).grade<cell2763.lowerGrade-cell2763.off:=by decide +kernel
def cell2764:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,61,some 61,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2764:(cell2764.cap (2:Fin 18)).grade<cell2764.lowerGrade-cell2764.off:=by decide +kernel
def cell2765:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,62,some 62,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2765:(cell2765.cap (2:Fin 18)).grade<cell2765.lowerGrade-cell2765.off:=by decide +kernel
def cell2766:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,63,some 63,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2766:(cell2766.cap (2:Fin 18)).grade<cell2766.lowerGrade-cell2766.off:=by decide +kernel
def cell2767:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,64,some 64,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check2767:(cell2767.cap (2:Fin 18)).grade<cell2767.lowerGrade-cell2767.off:=by decide +kernel
private def rows2768 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29],[]⟩,2,⟨(.node 12156969814651320),.intersection,.impossible,305537⟩⟩,
  ⟨⟨41,49,9,2,23,some 24,0,none,305537,[EarlyJoinBridgeMeasuredChoices.test299],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,4,some 8,0,none,257277,[],[]⟩,2,surfaceIntersection⟩]
private theorem paid2768 : EarlyJoinBridgeStockPairs.checked rows2768 = true := by decide +kernel
theorem route2768 (i : Fin 12) : (rows2768.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2768 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2778

-- Source: Research6969.EarlyJoinBridgeHardFit3At080
section Z6969Source2779
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2700 1)
theorem case80: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨33,40,9,4,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2768 11)
theorem case81: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2768 10)
theorem case82: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2768 9)
theorem case83: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2768 8)
theorem case84: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2768 7)
theorem case85: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2768 5)
private def leaf7 := (EarlyJoinBridgePairReceipts.route2768 6)
private def weight8 := EarlyJoinBridgePairRoute.weight 305537 leaf6 leaf7
theorem case86: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2768 3)
private def leaf10 := (EarlyJoinBridgePairReceipts.route2768 4)
private def weight11 := EarlyJoinBridgePairRoute.weight 302577 leaf9 leaf10
theorem case87: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight11
private def leaf12 := (EarlyJoinBridgePairReceipts.route2768 2)
theorem case88: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf12
private def leaf13 := (EarlyJoinBridgePairReceipts.route2768 1)
theorem case89: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf13
end Research6969.EarlyJoinBridgeHardFit3At080
end Z6969Source2779

-- Source: Research6969.PairReceipts136
section Z6969Source2780
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2720 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1780]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1781]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1782]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1783]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1785]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1786]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1787]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩,2,markedAxisIntersection⟩]
private theorem paid2720 : EarlyJoinBridgeStockPairs.checked rows2720 = true := by decide +kernel
theorem route2720 (i : Fin 15) : (rows2720.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2720 i

def cell2735:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check2735:(cell2735.cap (2:Fin 18)).grade<cell2735.lowerGrade-cell2735.off:=by decide +kernel
def cell2736:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check2736:(cell2736.cap (2:Fin 18)).grade<cell2736.lowerGrade-cell2736.off:=by decide +kernel
def cell2737:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check2737:(cell2737.cap (2:Fin 18)).grade<cell2737.lowerGrade-cell2737.off:=by decide +kernel
def cell2738:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check2738:(cell2738.cap (2:Fin 18)).grade<cell2738.lowerGrade-cell2738.off:=by decide +kernel
def cell2739:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check2739:(cell2739.cap (2:Fin 18)).grade<cell2739.lowerGrade-cell2739.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2780

-- Source: Research6969.PairReceipts137
section Z6969Source2781
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2740:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check2740:(cell2740.cap (2:Fin 18)).grade<cell2740.lowerGrade-cell2740.off:=by decide +kernel
def cell2741:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check2741:(cell2741.cap (2:Fin 18)).grade<cell2741.lowerGrade-cell2741.off:=by decide +kernel
def cell2742:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check2742:(cell2742.cap (2:Fin 18)).grade<cell2742.lowerGrade-cell2742.off:=by decide +kernel
def cell2743:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check2743:(cell2743.cap (2:Fin 18)).grade<cell2743.lowerGrade-cell2743.off:=by decide +kernel
def cell2744:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check2744:(cell2744.cap (2:Fin 18)).grade<cell2744.lowerGrade-cell2744.off:=by decide +kernel
def cell2745:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check2745:(cell2745.cap (2:Fin 18)).grade<cell2745.lowerGrade-cell2745.off:=by decide +kernel
def cell2746:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check2746:(cell2746.cap (2:Fin 18)).grade<cell2746.lowerGrade-cell2746.off:=by decide +kernel
def cell2747:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check2747:(cell2747.cap (2:Fin 18)).grade<cell2747.lowerGrade-cell2747.off:=by decide +kernel
def cell2748:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check2748:(cell2748.cap (2:Fin 18)).grade<cell2748.lowerGrade-cell2748.off:=by decide +kernel
def cell2749:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check2749:(cell2749.cap (2:Fin 18)).grade<cell2749.lowerGrade-cell2749.off:=by decide +kernel
def cell2750:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check2750:(cell2750.cap (2:Fin 18)).grade<cell2750.lowerGrade-cell2750.off:=by decide +kernel
def cell2751:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check2751:(cell2751.cap (2:Fin 18)).grade<cell2751.lowerGrade-cell2751.off:=by decide +kernel
def cell2752:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check2752:(cell2752.cap (2:Fin 18)).grade<cell2752.lowerGrade-cell2752.off:=by decide +kernel
def cell2753:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check2753:(cell2753.cap (2:Fin 18)).grade<cell2753.lowerGrade-cell2753.off:=by decide +kernel
def cell2754:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check2754:(cell2754.cap (2:Fin 18)).grade<cell2754.lowerGrade-cell2754.off:=by decide +kernel
def cell2755:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check2755:(cell2755.cap (2:Fin 18)).grade<cell2755.lowerGrade-cell2755.off:=by decide +kernel
def cell2756:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check2756:(cell2756.cap (2:Fin 18)).grade<cell2756.lowerGrade-cell2756.off:=by decide +kernel
def cell2757:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check2757:(cell2757.cap (2:Fin 18)).grade<cell2757.lowerGrade-cell2757.off:=by decide +kernel
def cell2758:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check2758:(cell2758.cap (2:Fin 18)).grade<cell2758.lowerGrade-cell2758.off:=by decide +kernel
def cell2759:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check2759:(cell2759.cap (2:Fin 18)).grade<cell2759.lowerGrade-cell2759.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2781

-- Source: Research6969.PairReceipts144
section Z6969Source2782
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2880 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,22,some 22,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test882],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 21,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,20,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test856],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,19,some 19,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test843],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,18,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test831],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 17,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,16,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test807],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,15,some 15,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test797],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,61,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test82,EarlyJoinBridgeMeasuredChoices.test85],[]⟩,2,markedWhole⟩,
  ⟨⟨50,63,10,2,59,some 60,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test82],[]⟩,2,markedWhole⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test81],[]⟩,2,⟨(.node 8037587468881257),.intersection,.impossible,283480⟩⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,283480,[EarlyJoinBridgeMeasuredChoices.test106,EarlyJoinBridgeMeasuredChoices.test107],[]⟩,2,markedWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,2,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,2,separateWhole⟩]
private theorem paid2880 : EarlyJoinBridgeStockPairs.checked rows2880 = true := by decide +kernel
theorem route2880 (i : Fin 20) : (rows2880.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2880 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2782

-- Source: Research6969.EarlyJoinBridgeHardFit3At090
section Z6969Source2783
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2768 0)
theorem case90: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private theorem allAxes130:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨41,49,9,2,49,some 64⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinBridgePairReceipts.route2700 3),
    (EarlyJoinBridgePairReceipts.route2700 4),
    (EarlyJoinBridgePairReceipts.route2700 5),
    (EarlyJoinBridgePairReceipts.route2700 6),
    (EarlyJoinBridgePairReceipts.route2700 7),
    (EarlyJoinBridgePairReceipts.route2700 8),
    (EarlyJoinBridgePairReceipts.route2700 9),
    (EarlyJoinBridgePairReceipts.route2700 10),
    (EarlyJoinBridgePairReceipts.route2700 11),
    (EarlyJoinBridgePairReceipts.route2700 12),
    (EarlyJoinBridgePairReceipts.route2700 13),
    (EarlyJoinBridgePairReceipts.route2700 14),
    (EarlyJoinBridgePairReceipts.route2700 15),
    (EarlyJoinBridgePairReceipts.route2700 16),
    (EarlyJoinBridgePairReceipts.route2700 17),
    (EarlyJoinBridgePairReceipts.route2700 18),
    (EarlyJoinBridgePairReceipts.route2700 19),
    (EarlyJoinBridgePairReceipts.route2720 0),
    (EarlyJoinBridgePairReceipts.route2720 1),
    (EarlyJoinBridgePairReceipts.route2720 2),
    (EarlyJoinBridgePairReceipts.route2720 3),
    (EarlyJoinBridgePairReceipts.route2720 4),
    (EarlyJoinBridgePairReceipts.route2720 5),
    (EarlyJoinBridgePairReceipts.route2720 6),
    (EarlyJoinBridgePairReceipts.route2720 7),
    (EarlyJoinBridgePairReceipts.route2720 8),
    (EarlyJoinBridgePairReceipts.route2720 9),
    (EarlyJoinBridgePairReceipts.route2720 10),
    (EarlyJoinBridgePairReceipts.route2720 11),
    (EarlyJoinBridgePairReceipts.route2720 12),
    (EarlyJoinBridgePairReceipts.route2720 13),
    (EarlyJoinBridgePairReceipts.route2720 14),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2735 EarlyJoinBridgePairReceipts.check2735 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2736 EarlyJoinBridgePairReceipts.check2736 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2737 EarlyJoinBridgePairReceipts.check2737 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2738 EarlyJoinBridgePairReceipts.check2738 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2739 EarlyJoinBridgePairReceipts.check2739 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2740 EarlyJoinBridgePairReceipts.check2740 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2741 EarlyJoinBridgePairReceipts.check2741 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2742 EarlyJoinBridgePairReceipts.check2742 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2743 EarlyJoinBridgePairReceipts.check2743 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2744 EarlyJoinBridgePairReceipts.check2744 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2745 EarlyJoinBridgePairReceipts.check2745 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2746 EarlyJoinBridgePairReceipts.check2746 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2747 EarlyJoinBridgePairReceipts.check2747 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2748 EarlyJoinBridgePairReceipts.check2748 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2749 EarlyJoinBridgePairReceipts.check2749 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2750 EarlyJoinBridgePairReceipts.check2750 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2751 EarlyJoinBridgePairReceipts.check2751 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2752 EarlyJoinBridgePairReceipts.check2752 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2753 EarlyJoinBridgePairReceipts.check2753 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2754 EarlyJoinBridgePairReceipts.check2754 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2755 EarlyJoinBridgePairReceipts.check2755 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2756 EarlyJoinBridgePairReceipts.check2756 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2757 EarlyJoinBridgePairReceipts.check2757 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2758 EarlyJoinBridgePairReceipts.check2758 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2759 EarlyJoinBridgePairReceipts.check2759 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2760 EarlyJoinBridgePairReceipts.check2760 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2761 EarlyJoinBridgePairReceipts.check2761 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2762 EarlyJoinBridgePairReceipts.check2762 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2763 EarlyJoinBridgePairReceipts.check2763 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2764 EarlyJoinBridgePairReceipts.check2764 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2765 EarlyJoinBridgePairReceipts.check2765 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2766 EarlyJoinBridgePairReceipts.check2766 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2767 EarlyJoinBridgePairReceipts.check2767 (none),
    trivial⟩)
theorem case91: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ allAxes130
private def leaf131 := (EarlyJoinBridgePairReceipts.route2700 2)
theorem case92: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,2,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf131
private def leaf132 := (EarlyJoinBridgePairReceipts.route2880 10)
theorem case93: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf132
private def leaf133 := (EarlyJoinBridgePairReceipts.route2880 9)
theorem case94: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf133
private def leaf134 := (EarlyJoinBridgePairReceipts.route2880 8)
theorem case95: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf134
private def leaf135 := (EarlyJoinBridgePairReceipts.route2880 7)
theorem case96: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ leaf135
private def leaf136 := (EarlyJoinBridgePairReceipts.route2880 6)
theorem case97: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf136
private def leaf137 := (EarlyJoinBridgePairReceipts.route2880 5)
theorem case98: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ leaf137
private def leaf138 := (EarlyJoinBridgePairReceipts.route2880 4)
theorem case99: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf138
end Research6969.EarlyJoinBridgeHardFit3At090
end Z6969Source2783

-- Source: Research6969.PairReceipts143
section Z6969Source2784
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2860 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,41,some 44,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1852]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1853]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1854]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,37,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 36,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,25,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,2,surfaceIntersection⟩]
private theorem paid2860 : EarlyJoinBridgeStockPairs.checked rows2860 = true := by decide +kernel
theorem route2860 (i : Fin 13) : (rows2860.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2860 i

def cell2867:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,38,some 38,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859]⟩
theorem check2867:(cell2867.cap (2:Fin 18)).grade<cell2867.lowerGrade-cell2867.off:=by decide +kernel
def cell2868:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,39,some 39,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2868:(cell2868.cap (2:Fin 18)).grade<cell2868.lowerGrade-cell2868.off:=by decide +kernel
def cell2869:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,40,some 40,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2869:(cell2869.cap (2:Fin 18)).grade<cell2869.lowerGrade-cell2869.off:=by decide +kernel
def cell2870:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,41,some 41,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2870:(cell2870.cap (2:Fin 18)).grade<cell2870.lowerGrade-cell2870.off:=by decide +kernel
def cell2871:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,42,some 42,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2871:(cell2871.cap (2:Fin 18)).grade<cell2871.lowerGrade-cell2871.off:=by decide +kernel
def cell2872:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,43,some 43,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2872:(cell2872.cap (2:Fin 18)).grade<cell2872.lowerGrade-cell2872.off:=by decide +kernel
def cell2873:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,41,some 44,44,some 44,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2873:(cell2873.cap (2:Fin 18)).grade<cell2873.lowerGrade-cell2873.off:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2784

-- Source: Research6969.EarlyJoinBridgeHardFit3At100
section Z6969Source2785
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2880 3)
theorem case100: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2880 2)
theorem case101: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2880 1)
theorem case102: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2880 0)
theorem case103: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2860 12)
theorem case104: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2860 11)
theorem case105: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2860 10)
theorem case106: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route2860 9)
theorem case107: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2860 8)
theorem case108: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2860 7)
theorem case109: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨41,49,9,3,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit3At100
end Z6969Source2785

-- Source: Research6969.PairReceipts139
section Z6969Source2786
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2780 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 48,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩]
private theorem paid2780 : EarlyJoinBridgeStockPairs.checked rows2780 = true := by decide +kernel
theorem route2780 (i : Fin 20) : (rows2780.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2780 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2786

-- Source: Research6969.PairReceipts140
section Z6969Source2787
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2800 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 48,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1852]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1853]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1854]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,45,some 48,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩,2,markedAxisIntersection⟩]
private theorem paid2800 : EarlyJoinBridgeStockPairs.checked rows2800 = true := by decide +kernel
theorem route2800 (i : Fin 18) : (rows2800.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2800 i

def cell2818:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,38,some 38,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859]⟩
theorem check2818:(cell2818.cap (2:Fin 18)).grade<cell2818.lowerGrade-cell2818.off:=by decide +kernel
def cell2819:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,39,some 39,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2819:(cell2819.cap (2:Fin 18)).grade<cell2819.lowerGrade-cell2819.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2787

-- Source: Research6969.PairReceipts141
section Z6969Source2788
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2820:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,40,some 40,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2820:(cell2820.cap (2:Fin 18)).grade<cell2820.lowerGrade-cell2820.off:=by decide +kernel
def cell2821:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,41,some 41,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2821:(cell2821.cap (2:Fin 18)).grade<cell2821.lowerGrade-cell2821.off:=by decide +kernel
def cell2822:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,42,some 42,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2822:(cell2822.cap (2:Fin 18)).grade<cell2822.lowerGrade-cell2822.off:=by decide +kernel
def cell2823:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,43,some 43,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2823:(cell2823.cap (2:Fin 18)).grade<cell2823.lowerGrade-cell2823.off:=by decide +kernel
def cell2824:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,44,some 44,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2824:(cell2824.cap (2:Fin 18)).grade<cell2824.lowerGrade-cell2824.off:=by decide +kernel
def cell2825:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,45,some 45,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2825:(cell2825.cap (2:Fin 18)).grade<cell2825.lowerGrade-cell2825.off:=by decide +kernel
def cell2826:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,46,some 46,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2826:(cell2826.cap (2:Fin 18)).grade<cell2826.lowerGrade-cell2826.off:=by decide +kernel
def cell2827:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,47,some 47,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2827:(cell2827.cap (2:Fin 18)).grade<cell2827.lowerGrade-cell2827.off:=by decide +kernel
def cell2828:EarlyJoinBridgePairCell.Row:=⟨41,49,9,3,45,some 48,48,some 48,385916,[EarlyJoinBridgeMeasuredChoices.test1139],[EarlyJoinBridgeAxisChoices.test1859,EarlyJoinBridgeAxisChoices.test1860]⟩
theorem check2828:(cell2828.cap (2:Fin 18)).grade<cell2828.lowerGrade-cell2828.off:=by decide +kernel
private def rows2829 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,41,some 44,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid2829 : EarlyJoinBridgeStockPairs.checked rows2829 = true := by decide +kernel
theorem route2829 (i : Fin 11) : (rows2829.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2829 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2788

-- Source: Research6969.PairReceipts142
section Z6969Source2789
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2840 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,41,some 44,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1847]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1848]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩,2,markedAxisIntersection⟩,
  ⟨⟨41,49,9,3,41,some 44,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩,2,markedAxisIntersection⟩]
private theorem paid2840 : EarlyJoinBridgeStockPairs.checked rows2840 = true := by decide +kernel
theorem route2840 (i : Fin 20) : (rows2840.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2840 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2789

-- Source: Research6969.PairReceipts156
section Z6969Source2790
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3120:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,54,some 54,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test73],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check3120:(cell3120.cap (2:Fin 18)).grade<cell3120.lowerGrade-cell3120.off:=by decide +kernel
private def rows3121 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 53,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test71],[]⟩,2,⟨(.node 8038874555011484),.intersection,.impossible,287588⟩⟩,
  ⟨⟨50,63,10,2,53,some 53,0,none,287588,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test113],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,52,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test69],[]⟩,2,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨50,63,10,2,52,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test116,EarlyJoinBridgeMeasuredChoices.test117],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,51,some 51,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,49,some 50,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,2,⟨(.node 8039775671593069),.intersection,.impossible,289875⟩⟩,
  ⟨⟨50,63,10,2,49,some 50,0,none,289875,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test118],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,45,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test56],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 12122407664504094),.intersection,.impossible,304511⟩⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,304511,[EarlyJoinBridgeMeasuredChoices.test230],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29],[]⟩,2,⟨(.node 12156969814651320),.intersection,.impossible,305537⟩⟩,
  ⟨⟨50,63,10,2,23,some 24,0,none,305537,[EarlyJoinBridgeMeasuredChoices.test299],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,2,surfaceWhole⟩]
private theorem paid3121 : EarlyJoinBridgeStockPairs.checked rows3121 = true := by decide +kernel
theorem route3121 (i : Fin 19) : (rows3121.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3121 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2790

-- Source: Research6969.PairReceipts157
section Z6969Source2791
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3140 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,4,some 8,0,none,257277,[],[]⟩,2,surfaceWhole⟩,
  ⟨⟨50,63,10,3,39,some 39,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,39,some 39,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid3140 : EarlyJoinBridgeStockPairs.checked rows3140 = true := by decide +kernel
theorem route3140 (i : Fin 20) : (rows3140.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3140 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2791
