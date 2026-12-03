import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes14
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit2At160
section Z6969Source2744
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At160
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes39:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route2220 18),
    (EarlyJoinBridgePairReceipts.route2220 19),
    (EarlyJoinBridgePairReceipts.route2240 0),
    (EarlyJoinBridgePairReceipts.route2240 1),
    (EarlyJoinBridgePairReceipts.route2240 2),
    (EarlyJoinBridgePairReceipts.route2240 3),
    (EarlyJoinBridgePairReceipts.route2240 4),
    (EarlyJoinBridgePairReceipts.route2240 5),
    (EarlyJoinBridgePairReceipts.route2240 6),
    (EarlyJoinBridgePairReceipts.route2240 7),
    (EarlyJoinBridgePairReceipts.route2240 8),
    (EarlyJoinBridgePairReceipts.route2240 9),
    (EarlyJoinBridgePairReceipts.route2240 10),
    (EarlyJoinBridgePairReceipts.route2240 11),
    (EarlyJoinBridgePairReceipts.route2240 12),
    (EarlyJoinBridgePairReceipts.route2240 13),
    (EarlyJoinBridgePairReceipts.route2240 14),
    (EarlyJoinBridgePairReceipts.route2240 15),
    (EarlyJoinBridgePairReceipts.route2240 16),
    (EarlyJoinBridgePairReceipts.route2240 17),
    trivial⟩)
theorem case160: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes39
private theorem allAxes81:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route2200 17),
    (EarlyJoinBridgePairReceipts.route2200 18),
    (EarlyJoinBridgePairReceipts.route2200 19),
    (EarlyJoinBridgePairReceipts.route2220 0),
    (EarlyJoinBridgePairReceipts.route2220 1),
    (EarlyJoinBridgePairReceipts.route2220 2),
    (EarlyJoinBridgePairReceipts.route2220 3),
    (EarlyJoinBridgePairReceipts.route2220 4),
    (EarlyJoinBridgePairReceipts.route2220 5),
    (EarlyJoinBridgePairReceipts.route2220 6),
    (EarlyJoinBridgePairReceipts.route2220 7),
    (EarlyJoinBridgePairReceipts.route2220 8),
    (EarlyJoinBridgePairReceipts.route2220 9),
    (EarlyJoinBridgePairReceipts.route2220 10),
    (EarlyJoinBridgePairReceipts.route2220 11),
    (EarlyJoinBridgePairReceipts.route2220 12),
    (EarlyJoinBridgePairReceipts.route2220 13),
    (EarlyJoinBridgePairReceipts.route2220 14),
    (EarlyJoinBridgePairReceipts.route2220 15),
    (EarlyJoinBridgePairReceipts.route2220 16),
    (EarlyJoinBridgePairReceipts.route2220 17),
    trivial⟩)
theorem case161: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes81
private theorem allAxes125:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,21,some 21⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinBridgePairReceipts.route2180 15),
    (EarlyJoinBridgePairReceipts.route2180 16),
    (EarlyJoinBridgePairReceipts.route2180 17),
    (EarlyJoinBridgePairReceipts.route2180 18),
    (EarlyJoinBridgePairReceipts.route2180 19),
    (EarlyJoinBridgePairReceipts.route2200 0),
    (EarlyJoinBridgePairReceipts.route2200 1),
    (EarlyJoinBridgePairReceipts.route2200 2),
    (EarlyJoinBridgePairReceipts.route2200 3),
    (EarlyJoinBridgePairReceipts.route2200 4),
    (EarlyJoinBridgePairReceipts.route2200 5),
    (EarlyJoinBridgePairReceipts.route2200 6),
    (EarlyJoinBridgePairReceipts.route2200 7),
    (EarlyJoinBridgePairReceipts.route2200 8),
    (EarlyJoinBridgePairReceipts.route2200 9),
    (EarlyJoinBridgePairReceipts.route2200 10),
    (EarlyJoinBridgePairReceipts.route2200 11),
    (EarlyJoinBridgePairReceipts.route2200 12),
    (EarlyJoinBridgePairReceipts.route2200 13),
    (EarlyJoinBridgePairReceipts.route2200 14),
    (EarlyJoinBridgePairReceipts.route2200 15),
    (EarlyJoinBridgePairReceipts.route2200 16),
    trivial⟩)
theorem case162: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ allAxes125
private theorem allAxes171:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨50,63,10,3,22,some 22⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinBridgePairReceipts.route2160 13),
    (EarlyJoinBridgePairReceipts.route2160 14),
    (EarlyJoinBridgePairReceipts.route2160 15),
    (EarlyJoinBridgePairReceipts.route2160 16),
    (EarlyJoinBridgePairReceipts.route2160 17),
    (EarlyJoinBridgePairReceipts.route2160 18),
    (EarlyJoinBridgePairReceipts.route2160 19),
    (EarlyJoinBridgePairReceipts.route2160 20),
    (EarlyJoinBridgePairReceipts.route2180 0),
    (EarlyJoinBridgePairReceipts.route2180 1),
    (EarlyJoinBridgePairReceipts.route2180 2),
    (EarlyJoinBridgePairReceipts.route2180 3),
    (EarlyJoinBridgePairReceipts.route2180 4),
    (EarlyJoinBridgePairReceipts.route2180 5),
    (EarlyJoinBridgePairReceipts.route2180 6),
    (EarlyJoinBridgePairReceipts.route2180 7),
    (EarlyJoinBridgePairReceipts.route2180 8),
    (EarlyJoinBridgePairReceipts.route2180 9),
    (EarlyJoinBridgePairReceipts.route2180 10),
    (EarlyJoinBridgePairReceipts.route2180 11),
    (EarlyJoinBridgePairReceipts.route2180 12),
    (EarlyJoinBridgePairReceipts.route2180 13),
    (EarlyJoinBridgePairReceipts.route2180 14),
    trivial⟩)
theorem case163: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ allAxes171
private def leaf172 := (EarlyJoinBridgePairReceipts.route2160 12)
theorem case164: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,23,some 23⟩:=EarlyJoinBridgePairRoute.start _ leaf172
private def leaf173 := (EarlyJoinBridgePairReceipts.route2160 11)
theorem case165: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,24,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf173
private def leaf174 := (EarlyJoinBridgePairReceipts.route2160 10)
theorem case166: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,25,some 25⟩:=EarlyJoinBridgePairRoute.start _ leaf174
private def leaf175 := (EarlyJoinBridgePairReceipts.route2160 9)
theorem case167: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,26,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf175
private def leaf176 := (EarlyJoinBridgePairReceipts.route2160 8)
theorem case168: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf176
private def leaf177 := (EarlyJoinBridgePairReceipts.route2160 7)
theorem case169: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,29,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf177
end Research6969.EarlyJoinBridgeHardFit2At160
end Z6969Source2744

-- Source: Research6969.PairReceipts116
section Z6969Source2745
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2320 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,722,12,1,25,some 28,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,21,some 24,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,17,some 20,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,13,some 16,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,9,some 12,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,4,some 8,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,2,some 3,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,1,some 1,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,1,0,some 0,0,none,128638,[],[]⟩,1,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,722,12,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,722,12,2,49,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test114],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,45,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,⟨(.node 8052473072710244),.intersection,.impossible,300800⟩⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,300800,[EarlyJoinBridgeMeasuredChoices.test164,EarlyJoinBridgeMeasuredChoices.test165],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166,EarlyJoinBridgeMeasuredChoices.test167],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25,EarlyJoinBridgeMeasuredChoices.test26],[]⟩,1,surfaceWhole⟩]
private theorem paid2320 : EarlyJoinBridgeStockPairs.checked rows2320 = true := by decide +kernel
theorem route2320 (i : Fin 20) : (rows2320.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2320 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2745

-- Source: Research6969.EarlyJoinBridgeHardFit2At170
section Z6969Source2746
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At170
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2160 6)
theorem case170: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2160 5)
theorem case171: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,33,some 34⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2160 4)
theorem case172: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,35,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def terminalLeaf7040 := (EarlyJoinBridgePairReceipts.route2160 2)
private def terminalLeaf7041 := (EarlyJoinBridgePairReceipts.route2160 3)
private def leaf3 := EarlyJoinBridgePairRoute.splitSeed 37 terminalLeaf7040 terminalLeaf7041
theorem case173: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,37,some 38⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2160 1)
theorem case174: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,3,39,some 39⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2320 8)
theorem case175: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,0,some 0⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2320 7)
theorem case176: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,1,some 1⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route2320 6)
theorem case177: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,2,some 3⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2320 5)
theorem case178: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2320 4)
theorem case179: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit2At170
end Z6969Source2746

-- Source: Research6969.PairReceipts117
section Z6969Source2747
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2340 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,722,12,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨64,722,12,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 10087576824704342),.intersection,.impossible,303737⟩⟩,
  ⟨⟨23,24,9,2,25,some 28,0,none,303737,[EarlyJoinBridgeMeasuredChoices.test172],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29],[]⟩,2,⟨(.node 16272920511362425),.intersection,.impossible,306248⟩⟩,
  ⟨⟨23,24,9,2,23,some 24,0,none,306248,[EarlyJoinBridgeMeasuredChoices.test347],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,13,some 16,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,9,some 12,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,2,4,some 8,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩]
private theorem paid2340 : EarlyJoinBridgeStockPairs.checked rows2340 = true := by decide +kernel
theorem route2340 (i : Fin 20) : (rows2340.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2340 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2747

-- Source: Research6969.EarlyJoinBridgeHardFit2At180
section Z6969Source2748
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At180
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2320 3)
theorem case180: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2320 2)
theorem case181: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2320 1)
theorem case182: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2320 0)
theorem case183: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2300 19)
theorem case184: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2300 18)
theorem case185: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2300 17)
theorem case186: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route2300 16)
theorem case187: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,1,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2340 3)
theorem case188: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2340 2)
theorem case189: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit2At180
end Z6969Source2748

-- Source: Research6969.EarlyJoinBridgeHardFit2At190
section Z6969Source2749
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At190
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2340 1)
theorem case190: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2340 0)
theorem case191: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2320 19)
theorem case192: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2320 17)
private def leaf4 := (EarlyJoinBridgePairReceipts.route2320 18)
private def weight5 := EarlyJoinBridgePairRoute.weight 302577 leaf3 leaf4
theorem case193: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2320 15)
private def leaf7 := (EarlyJoinBridgePairReceipts.route2320 16)
private def weight8 := EarlyJoinBridgePairRoute.weight 300800 leaf6 leaf7
theorem case194: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2320 14)
theorem case195: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route2320 13)
theorem case196: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route2320 12)
theorem case197: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ leaf11
private def leaf12 := (EarlyJoinBridgePairReceipts.route2320 11)
theorem case198: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,45,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf12
private def leaf13 := (EarlyJoinBridgePairReceipts.route2320 9)
private def leaf14 := (EarlyJoinBridgePairReceipts.route2320 10)
private def weight15 := EarlyJoinBridgePairRoute.weight 288365 leaf13 leaf14
theorem case199: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨64,722,12,2,49,some 52⟩:=EarlyJoinBridgePairRoute.start _ weight15
end Research6969.EarlyJoinBridgeHardFit2At190
end Z6969Source2749

-- Source: Research6969.EarlyJoinBridgeHardComplete2
section Z6969Source2750
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete2
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:0≤j.val) (h:j.val<6):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At000.case0
  · exact EarlyJoinBridgeHardFit2At000.case1
  · exact EarlyJoinBridgeHardFit2At000.case2
  · exact EarlyJoinBridgeHardFit2At000.case3
  · exact EarlyJoinBridgeHardFit2At000.case4
  · exact EarlyJoinBridgeHardFit2At000.case5
private theorem covered6_12 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:6≤j.val) (h:j.val<12):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At000.case6
  · exact EarlyJoinBridgeHardFit2At000.case7
  · exact EarlyJoinBridgeHardFit2At000.case8
  · exact EarlyJoinBridgeHardFit2At000.case9
  · exact EarlyJoinBridgeHardFit2At010.case10
  · exact EarlyJoinBridgeHardFit2At010.case11
private theorem covered0_12 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:0≤j.val) (h:j.val<12):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_12 j (by omega) h
private theorem covered12_18 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:12≤j.val) (h:j.val<18):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At010.case12
  · exact EarlyJoinBridgeHardFit2At010.case13
  · exact EarlyJoinBridgeHardFit2At010.case14
  · exact EarlyJoinBridgeHardFit2At010.case15
  · exact EarlyJoinBridgeHardFit2At010.case16
  · exact EarlyJoinBridgeHardFit2At010.case17
private theorem covered18_25 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:18≤j.val) (h:j.val<25):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At010.case18
  · exact EarlyJoinBridgeHardFit2At010.case19
  · exact EarlyJoinBridgeHardFit2At020.case20
  · exact EarlyJoinBridgeHardFit2At020.case21
  · exact EarlyJoinBridgeHardFit2At020.case22
  · exact EarlyJoinBridgeHardFit2At020.case23
  · exact EarlyJoinBridgeHardFit2At020.case24
private theorem covered12_25 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:12≤j.val) (h:j.val<25):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<18
  · exact covered12_18 j l low
  · exact covered18_25 j (by omega) h
private theorem covered0_25 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:0≤j.val) (h:j.val<25):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<12
  · exact covered0_12 j l low
  · exact covered12_25 j (by omega) h
private theorem covered25_31 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:25≤j.val) (h:j.val<31):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At020.case25
  · exact EarlyJoinBridgeHardFit2At020.case26
  · exact EarlyJoinBridgeHardFit2At020.case27
  · exact EarlyJoinBridgeHardFit2At020.case28
  · exact EarlyJoinBridgeHardFit2At020.case29
  · exact EarlyJoinBridgeHardFit2At030.case30
private theorem covered31_37 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:31≤j.val) (h:j.val<37):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At030.case31
  · exact EarlyJoinBridgeHardFit2At030.case32
  · exact EarlyJoinBridgeHardFit2At030.case33
  · exact EarlyJoinBridgeHardFit2At030.case34
  · exact EarlyJoinBridgeHardFit2At030.case35
  · exact EarlyJoinBridgeHardFit2At030.case36
private theorem covered25_37 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:25≤j.val) (h:j.val<37):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<31
  · exact covered25_31 j l low
  · exact covered31_37 j (by omega) h
private theorem covered37_43 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:37≤j.val) (h:j.val<43):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At030.case37
  · exact EarlyJoinBridgeHardFit2At030.case38
  · exact EarlyJoinBridgeHardFit2At030.case39
  · exact EarlyJoinBridgeHardFit2At040.case40
  · exact EarlyJoinBridgeHardFit2At040.case41
  · exact EarlyJoinBridgeHardFit2At040.case42
private theorem covered43_50 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:43≤j.val) (h:j.val<50):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At040.case43
  · exact EarlyJoinBridgeHardFit2At040.case44
  · exact EarlyJoinBridgeHardFit2At040.case45
  · exact EarlyJoinBridgeHardFit2At040.case46
  · exact EarlyJoinBridgeHardFit2At040.case47
  · exact EarlyJoinBridgeHardFit2At040.case48
  · exact EarlyJoinBridgeHardFit2At040.case49
private theorem covered37_50 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:37≤j.val) (h:j.val<50):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<43
  · exact covered37_43 j l low
  · exact covered43_50 j (by omega) h
private theorem covered25_50 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:25≤j.val) (h:j.val<50):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<37
  · exact covered25_37 j l low
  · exact covered37_50 j (by omega) h
private theorem covered0_50 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:0≤j.val) (h:j.val<50):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<25
  · exact covered0_25 j l low
  · exact covered25_50 j (by omega) h
private theorem covered50_56 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:50≤j.val) (h:j.val<56):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At050.case50
  · exact EarlyJoinBridgeHardFit2At050.case51
  · exact EarlyJoinBridgeHardFit2At050.case52
  · exact EarlyJoinBridgeHardFit2At050.case53
  · exact EarlyJoinBridgeHardFit2At050.case54
  · exact EarlyJoinBridgeHardFit2At050.case55
private theorem covered56_62 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:56≤j.val) (h:j.val<62):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At050.case56
  · exact EarlyJoinBridgeHardFit2At050.case57
  · exact EarlyJoinBridgeHardFit2At050.case58
  · exact EarlyJoinBridgeHardFit2At050.case59
  · exact EarlyJoinBridgeHardFit2At060.case60
  · exact EarlyJoinBridgeHardFit2At060.case61
private theorem covered50_62 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:50≤j.val) (h:j.val<62):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<56
  · exact covered50_56 j l low
  · exact covered56_62 j (by omega) h
private theorem covered62_68 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:62≤j.val) (h:j.val<68):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At060.case62
  · exact EarlyJoinBridgeHardFit2At060.case63
  · exact EarlyJoinBridgeHardFit2At060.case64
  · exact EarlyJoinBridgeHardFit2At060.case65
  · exact EarlyJoinBridgeHardFit2At060.case66
  · exact EarlyJoinBridgeHardFit2At060.case67
private theorem covered68_75 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:68≤j.val) (h:j.val<75):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At060.case68
  · exact EarlyJoinBridgeHardFit2At060.case69
  · exact EarlyJoinBridgeHardFit2At070.case70
  · exact EarlyJoinBridgeHardFit2At070.case71
  · exact EarlyJoinBridgeHardFit2At070.case72
  · exact EarlyJoinBridgeHardFit2At070.case73
  · exact EarlyJoinBridgeHardFit2At070.case74
private theorem covered62_75 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:62≤j.val) (h:j.val<75):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<68
  · exact covered62_68 j l low
  · exact covered68_75 j (by omega) h
private theorem covered50_75 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:50≤j.val) (h:j.val<75):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<62
  · exact covered50_62 j l low
  · exact covered62_75 j (by omega) h
private theorem covered75_81 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:75≤j.val) (h:j.val<81):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At070.case75
  · exact EarlyJoinBridgeHardFit2At070.case76
  · exact EarlyJoinBridgeHardFit2At070.case77
  · exact EarlyJoinBridgeHardFit2At070.case78
  · exact EarlyJoinBridgeHardFit2At070.case79
  · exact EarlyJoinBridgeHardFit2At080.case80
private theorem covered81_87 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:81≤j.val) (h:j.val<87):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At080.case81
  · exact EarlyJoinBridgeHardFit2At080.case82
  · exact EarlyJoinBridgeHardFit2At080.case83
  · exact EarlyJoinBridgeHardFit2At080.case84
  · exact EarlyJoinBridgeHardFit2At080.case85
  · exact EarlyJoinBridgeHardFit2At080.case86
private theorem covered75_87 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:75≤j.val) (h:j.val<87):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<81
  · exact covered75_81 j l low
  · exact covered81_87 j (by omega) h
private theorem covered87_93 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:87≤j.val) (h:j.val<93):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At080.case87
  · exact EarlyJoinBridgeHardFit2At080.case88
  · exact EarlyJoinBridgeHardFit2At080.case89
  · exact EarlyJoinBridgeHardFit2At090.case90
  · exact EarlyJoinBridgeHardFit2At090.case91
  · exact EarlyJoinBridgeHardFit2At090.case92
private theorem covered93_100 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:93≤j.val) (h:j.val<100):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At090.case93
  · exact EarlyJoinBridgeHardFit2At090.case94
  · exact EarlyJoinBridgeHardFit2At090.case95
  · exact EarlyJoinBridgeHardFit2At090.case96
  · exact EarlyJoinBridgeHardFit2At090.case97
  · exact EarlyJoinBridgeHardFit2At090.case98
  · exact EarlyJoinBridgeHardFit2At090.case99
private theorem covered87_100 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:87≤j.val) (h:j.val<100):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<93
  · exact covered87_93 j l low
  · exact covered93_100 j (by omega) h
private theorem covered75_100 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:75≤j.val) (h:j.val<100):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<87
  · exact covered75_87 j l low
  · exact covered87_100 j (by omega) h
private theorem covered50_100 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:50≤j.val) (h:j.val<100):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<75
  · exact covered50_75 j l low
  · exact covered75_100 j (by omega) h
private theorem covered0_100 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:0≤j.val) (h:j.val<100):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<50
  · exact covered0_50 j l low
  · exact covered50_100 j (by omega) h
private theorem covered100_106 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:100≤j.val) (h:j.val<106):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At100.case100
  · exact EarlyJoinBridgeHardFit2At100.case101
  · exact EarlyJoinBridgeHardFit2At100.case102
  · exact EarlyJoinBridgeHardFit2At100.case103
  · exact EarlyJoinBridgeHardFit2At100.case104
  · exact EarlyJoinBridgeHardFit2At100.case105
private theorem covered106_112 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:106≤j.val) (h:j.val<112):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At100.case106
  · exact EarlyJoinBridgeHardFit2At100.case107
  · exact EarlyJoinBridgeHardFit2At100.case108
  · exact EarlyJoinBridgeHardFit2At100.case109
  · exact EarlyJoinBridgeHardFit2At110.case110
  · exact EarlyJoinBridgeHardFit2At110.case111
private theorem covered100_112 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:100≤j.val) (h:j.val<112):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<106
  · exact covered100_106 j l low
  · exact covered106_112 j (by omega) h
private theorem covered112_118 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:112≤j.val) (h:j.val<118):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At110.case112
  · exact EarlyJoinBridgeHardFit2At110.case113
  · exact EarlyJoinBridgeHardFit2At110.case114
  · exact EarlyJoinBridgeHardFit2At110.case115
  · exact EarlyJoinBridgeHardFit2At110.case116
  · exact EarlyJoinBridgeHardFit2At110.case117
private theorem covered118_125 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:118≤j.val) (h:j.val<125):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At110.case118
  · exact EarlyJoinBridgeHardFit2At110.case119
  · exact EarlyJoinBridgeHardFit2At120.case120
  · exact EarlyJoinBridgeHardFit2At120.case121
  · exact EarlyJoinBridgeHardFit2At120.case122
  · exact EarlyJoinBridgeHardFit2At120.case123
  · exact EarlyJoinBridgeHardFit2At120.case124
private theorem covered112_125 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:112≤j.val) (h:j.val<125):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<118
  · exact covered112_118 j l low
  · exact covered118_125 j (by omega) h
private theorem covered100_125 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:100≤j.val) (h:j.val<125):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<112
  · exact covered100_112 j l low
  · exact covered112_125 j (by omega) h
private theorem covered125_131 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:125≤j.val) (h:j.val<131):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At120.case125
  · exact EarlyJoinBridgeHardFit2At120.case126
  · exact EarlyJoinBridgeHardFit2At120.case127
  · exact EarlyJoinBridgeHardFit2At120.case128
  · exact EarlyJoinBridgeHardFit2At120.case129
  · exact EarlyJoinBridgeHardFit2At130.case130
private theorem covered131_137 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:131≤j.val) (h:j.val<137):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At130.case131
  · exact EarlyJoinBridgeHardFit2At130.case132
  · exact EarlyJoinBridgeHardFit2At130.case133
  · exact EarlyJoinBridgeHardFit2At130.case134
  · exact EarlyJoinBridgeHardFit2At130.case135
  · exact EarlyJoinBridgeHardFit2At130.case136
private theorem covered125_137 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:125≤j.val) (h:j.val<137):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<131
  · exact covered125_131 j l low
  · exact covered131_137 j (by omega) h
private theorem covered137_143 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:137≤j.val) (h:j.val<143):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At130.case137
  · exact EarlyJoinBridgeHardFit2At130.case138
  · exact EarlyJoinBridgeHardFit2At130.case139
  · exact EarlyJoinBridgeHardFit2At140.case140
  · exact EarlyJoinBridgeHardFit2At140.case141
  · exact EarlyJoinBridgeHardFit2At140.case142
private theorem covered143_150 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:143≤j.val) (h:j.val<150):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At140.case143
  · exact EarlyJoinBridgeHardFit2At140.case144
  · exact EarlyJoinBridgeHardFit2At140.case145
  · exact EarlyJoinBridgeHardFit2At140.case146
  · exact EarlyJoinBridgeHardFit2At140.case147
  · exact EarlyJoinBridgeHardFit2At140.case148
  · exact EarlyJoinBridgeHardFit2At140.case149
private theorem covered137_150 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:137≤j.val) (h:j.val<150):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<143
  · exact covered137_143 j l low
  · exact covered143_150 j (by omega) h
private theorem covered125_150 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:125≤j.val) (h:j.val<150):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<137
  · exact covered125_137 j l low
  · exact covered137_150 j (by omega) h
private theorem covered100_150 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:100≤j.val) (h:j.val<150):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<125
  · exact covered100_125 j l low
  · exact covered125_150 j (by omega) h
private theorem covered150_156 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:150≤j.val) (h:j.val<156):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At150.case150
  · exact EarlyJoinBridgeHardFit2At150.case151
  · exact EarlyJoinBridgeHardFit2At150.case152
  · exact EarlyJoinBridgeHardFit2At150.case153
  · exact EarlyJoinBridgeHardFit2At150.case154
  · exact EarlyJoinBridgeHardFit2At150.case155
private theorem covered156_162 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:156≤j.val) (h:j.val<162):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At150.case156
  · exact EarlyJoinBridgeHardFit2At150.case157
  · exact EarlyJoinBridgeHardFit2At150.case158
  · exact EarlyJoinBridgeHardFit2At150.case159
  · exact EarlyJoinBridgeHardFit2At160.case160
  · exact EarlyJoinBridgeHardFit2At160.case161
private theorem covered150_162 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:150≤j.val) (h:j.val<162):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<156
  · exact covered150_156 j l low
  · exact covered156_162 j (by omega) h
private theorem covered162_168 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:162≤j.val) (h:j.val<168):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At160.case162
  · exact EarlyJoinBridgeHardFit2At160.case163
  · exact EarlyJoinBridgeHardFit2At160.case164
  · exact EarlyJoinBridgeHardFit2At160.case165
  · exact EarlyJoinBridgeHardFit2At160.case166
  · exact EarlyJoinBridgeHardFit2At160.case167
private theorem covered168_175 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:168≤j.val) (h:j.val<175):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At160.case168
  · exact EarlyJoinBridgeHardFit2At160.case169
  · exact EarlyJoinBridgeHardFit2At170.case170
  · exact EarlyJoinBridgeHardFit2At170.case171
  · exact EarlyJoinBridgeHardFit2At170.case172
  · exact EarlyJoinBridgeHardFit2At170.case173
  · exact EarlyJoinBridgeHardFit2At170.case174
private theorem covered162_175 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:162≤j.val) (h:j.val<175):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<168
  · exact covered162_168 j l low
  · exact covered168_175 j (by omega) h
private theorem covered150_175 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:150≤j.val) (h:j.val<175):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<162
  · exact covered150_162 j l low
  · exact covered162_175 j (by omega) h
private theorem covered175_181 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:175≤j.val) (h:j.val<181):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At170.case175
  · exact EarlyJoinBridgeHardFit2At170.case176
  · exact EarlyJoinBridgeHardFit2At170.case177
  · exact EarlyJoinBridgeHardFit2At170.case178
  · exact EarlyJoinBridgeHardFit2At170.case179
  · exact EarlyJoinBridgeHardFit2At180.case180
private theorem covered181_187 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:181≤j.val) (h:j.val<187):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At180.case181
  · exact EarlyJoinBridgeHardFit2At180.case182
  · exact EarlyJoinBridgeHardFit2At180.case183
  · exact EarlyJoinBridgeHardFit2At180.case184
  · exact EarlyJoinBridgeHardFit2At180.case185
  · exact EarlyJoinBridgeHardFit2At180.case186
private theorem covered175_187 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:175≤j.val) (h:j.val<187):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<181
  · exact covered175_181 j l low
  · exact covered181_187 j (by omega) h
private theorem covered187_193 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:187≤j.val) (h:j.val<193):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At180.case187
  · exact EarlyJoinBridgeHardFit2At180.case188
  · exact EarlyJoinBridgeHardFit2At180.case189
  · exact EarlyJoinBridgeHardFit2At190.case190
  · exact EarlyJoinBridgeHardFit2At190.case191
  · exact EarlyJoinBridgeHardFit2At190.case192
private theorem covered193_200 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:193≤j.val) (h:j.val<200):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit2At190.case193
  · exact EarlyJoinBridgeHardFit2At190.case194
  · exact EarlyJoinBridgeHardFit2At190.case195
  · exact EarlyJoinBridgeHardFit2At190.case196
  · exact EarlyJoinBridgeHardFit2At190.case197
  · exact EarlyJoinBridgeHardFit2At190.case198
  · exact EarlyJoinBridgeHardFit2At190.case199
private theorem covered187_200 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:187≤j.val) (h:j.val<200):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<193
  · exact covered187_193 j l low
  · exact covered193_200 j (by omega) h
private theorem covered175_200 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:175≤j.val) (h:j.val<200):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<187
  · exact covered175_187 j l low
  · exact covered187_200 j (by omega) h
private theorem covered150_200 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:150≤j.val) (h:j.val<200):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<175
  · exact covered150_175 j l low
  · exact covered175_200 j (by omega) h
private theorem covered100_200 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:100≤j.val) (h:j.val<200):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<150
  · exact covered100_150 j l low
  · exact covered150_200 j (by omega) h
private theorem covered0_200 (j:Fin EarlyJoinBridgeHighPendingSeed2.regions.size) (l:0≤j.val) (h:j.val<200):Done (1:Fin 18) (EarlyJoinBridgeHighPendingSeed2.atIndex j):=by
  by_cases low:j.val<100
  · exact covered0_100 j l low
  · exact covered100_200 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed2.Required:=fun j=>covered0_200 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete2
end Z6969Source2750

-- Source: Research6969.PairReceipts119
section Z6969Source2751
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2380 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨23,24,9,3,15,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨23,24,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 10087576824704342),.intersection,.impossible,303737⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,303737,[EarlyJoinBridgeMeasuredChoices.test172],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29],[]⟩,2,⟨(.node 16272920511362425),.intersection,.impossible,306248⟩⟩,
  ⟨⟨25,27,9,2,23,some 24,0,none,306248,[EarlyJoinBridgeMeasuredChoices.test347],[]⟩,2,surfaceIntersection⟩]
private theorem paid2380 : EarlyJoinBridgeStockPairs.checked rows2380 = true := by decide +kernel
theorem route2380 (i : Fin 20) : (rows2380.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2380 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2751

-- Source: Research6969.EarlyJoinBridgeHardFit3At000
section Z6969Source2752
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2340 13)
theorem case0: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2340 12)
theorem case1: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2340 11)
theorem case2: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2340 10)
theorem case3: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2340 9)
theorem case4: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2340 7)
private def leaf6 := (EarlyJoinBridgePairReceipts.route2340 8)
private def weight7 := EarlyJoinBridgePairRoute.weight 306248 leaf5 leaf6
theorem case5: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2340 5)
private def leaf9 := (EarlyJoinBridgePairReceipts.route2340 6)
private def weight10 := EarlyJoinBridgePairRoute.weight 303737 leaf8 leaf9
theorem case6: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight10
private def leaf11 := (EarlyJoinBridgePairReceipts.route2340 4)
theorem case7: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf11
private def leaf12 := (EarlyJoinBridgePairReceipts.route2380 14)
theorem case8: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf12
private def leaf13 := (EarlyJoinBridgePairReceipts.route2380 13)
theorem case9: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf13
end Research6969.EarlyJoinBridgeHardFit3At000
end Z6969Source2752

-- Source: Research6969.PairReceipts118
section Z6969Source2753
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2360 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨23,24,9,3,17,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,15,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,markedAxisIntersection⟩]
private theorem paid2360 : EarlyJoinBridgeStockPairs.checked rows2360 = true := by decide +kernel
theorem route2360 (i : Fin 20) : (rows2360.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2360 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2753

-- Source: Research6969.PairReceipts120
section Z6969Source2754
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2400 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,4,some 8,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩]
private theorem paid2400 : EarlyJoinBridgeStockPairs.checked rows2400 = true := by decide +kernel
theorem route2400 (i : Fin 20) : (rows2400.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2400 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2754

-- Source: Research6969.EarlyJoinBridgeHardFit3At010
section Z6969Source2755
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2380 12)
theorem case10: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private theorem allAxes34:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨23,24,9,3,15,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route2360 15),
    (EarlyJoinBridgePairReceipts.route2360 16),
    (EarlyJoinBridgePairReceipts.route2360 17),
    (EarlyJoinBridgePairReceipts.route2360 18),
    (EarlyJoinBridgePairReceipts.route2360 19),
    (EarlyJoinBridgePairReceipts.route2380 0),
    (EarlyJoinBridgePairReceipts.route2380 1),
    (EarlyJoinBridgePairReceipts.route2380 2),
    (EarlyJoinBridgePairReceipts.route2380 3),
    (EarlyJoinBridgePairReceipts.route2380 4),
    (EarlyJoinBridgePairReceipts.route2380 5),
    (EarlyJoinBridgePairReceipts.route2380 6),
    (EarlyJoinBridgePairReceipts.route2380 7),
    (EarlyJoinBridgePairReceipts.route2380 8),
    (EarlyJoinBridgePairReceipts.route2380 9),
    (EarlyJoinBridgePairReceipts.route2380 10),
    (EarlyJoinBridgePairReceipts.route2380 11),
    trivial⟩)
theorem case11: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,3,15,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes34
private theorem allAxes76:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨23,24,9,3,17,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route2340 14),
    (EarlyJoinBridgePairReceipts.route2340 15),
    (EarlyJoinBridgePairReceipts.route2340 16),
    (EarlyJoinBridgePairReceipts.route2340 17),
    (EarlyJoinBridgePairReceipts.route2340 18),
    (EarlyJoinBridgePairReceipts.route2340 19),
    (EarlyJoinBridgePairReceipts.route2360 0),
    (EarlyJoinBridgePairReceipts.route2360 1),
    (EarlyJoinBridgePairReceipts.route2360 2),
    (EarlyJoinBridgePairReceipts.route2360 3),
    (EarlyJoinBridgePairReceipts.route2360 4),
    (EarlyJoinBridgePairReceipts.route2360 5),
    (EarlyJoinBridgePairReceipts.route2360 6),
    (EarlyJoinBridgePairReceipts.route2360 7),
    (EarlyJoinBridgePairReceipts.route2360 8),
    (EarlyJoinBridgePairReceipts.route2360 9),
    (EarlyJoinBridgePairReceipts.route2360 10),
    (EarlyJoinBridgePairReceipts.route2360 11),
    (EarlyJoinBridgePairReceipts.route2360 12),
    (EarlyJoinBridgePairReceipts.route2360 13),
    (EarlyJoinBridgePairReceipts.route2360 14),
    trivial⟩)
theorem case12: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨23,24,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes76
private def leaf77 := (EarlyJoinBridgePairReceipts.route2400 4)
theorem case13: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf77
private def leaf78 := (EarlyJoinBridgePairReceipts.route2400 3)
theorem case14: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf78
private def leaf79 := (EarlyJoinBridgePairReceipts.route2400 2)
theorem case15: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf79
private def leaf80 := (EarlyJoinBridgePairReceipts.route2400 1)
theorem case16: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf80
private def leaf81 := (EarlyJoinBridgePairReceipts.route2400 0)
theorem case17: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf81
private def leaf82 := (EarlyJoinBridgePairReceipts.route2380 18)
private def leaf83 := (EarlyJoinBridgePairReceipts.route2380 19)
private def weight84 := EarlyJoinBridgePairRoute.weight 306248 leaf82 leaf83
theorem case18: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight84
private def leaf85 := (EarlyJoinBridgePairReceipts.route2380 16)
private def leaf86 := (EarlyJoinBridgePairReceipts.route2380 17)
private def weight87 := EarlyJoinBridgePairRoute.weight 303737 leaf85 leaf86
theorem case19: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight87
end Research6969.EarlyJoinBridgeHardFit3At010
end Z6969Source2755

-- Source: Research6969.PairReceipts121
section Z6969Source2756
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2420 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,21,some 24,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩]
private theorem paid2420 : EarlyJoinBridgeStockPairs.checked rows2420 = true := by decide +kernel
theorem route2420 (i : Fin 20) : (rows2420.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2420 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2756

-- Source: Research6969.PairReceipts122
section Z6969Source2757
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2440 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,19,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩]
private theorem paid2440 : EarlyJoinBridgeStockPairs.checked rows2440 = true := by decide +kernel
theorem route2440 (i : Fin 20) : (rows2440.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2440 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2757

-- Source: Research6969.PairReceipts123
section Z6969Source2758
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2460 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩]
private theorem paid2460 : EarlyJoinBridgeStockPairs.checked rows2460 = true := by decide +kernel
theorem route2460 (i : Fin 20) : (rows2460.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2460 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2758

-- Source: Research6969.PairReceipts124
section Z6969Source2759
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2480 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩]
private theorem paid2480 : EarlyJoinBridgeStockPairs.checked rows2480 = true := by decide +kernel
theorem route2480 (i : Fin 20) : (rows2480.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2480 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2759

-- Source: Research6969.PairReceipts125
section Z6969Source2760
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2500 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩]
private theorem paid2500 : EarlyJoinBridgeStockPairs.checked rows2500 = true := by decide +kernel
theorem route2500 (i : Fin 20) : (rows2500.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2500 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2760

-- Source: Research6969.PairReceipts126
section Z6969Source2761
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2520 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,2,⟨(.node 10087576824704342),.intersection,.impossible,303737⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,303737,[EarlyJoinBridgeMeasuredChoices.test172],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29],[]⟩,2,⟨(.node 12156969814651320),.intersection,.impossible,305537⟩⟩,
  ⟨⟨28,32,9,2,23,some 24,0,none,305537,[EarlyJoinBridgeMeasuredChoices.test900299],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257277,[],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,22,some 22,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test882],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 21,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid2520 : EarlyJoinBridgeStockPairs.checked rows2520 = true := by decide +kernel
theorem route2520 (i : Fin 20) : (rows2520.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2520 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2761

-- Source: Research6969.EarlyJoinBridgeHardFit3At020
section Z6969Source2762
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2380 15)
theorem case20: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2520 3)
theorem case21: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2520 2)
theorem case22: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2520 1)
theorem case23: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private theorem allAxes35:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route2500 5),
    (EarlyJoinBridgePairReceipts.route2500 6),
    (EarlyJoinBridgePairReceipts.route2500 7),
    (EarlyJoinBridgePairReceipts.route2500 8),
    (EarlyJoinBridgePairReceipts.route2500 9),
    (EarlyJoinBridgePairReceipts.route2500 10),
    (EarlyJoinBridgePairReceipts.route2500 11),
    (EarlyJoinBridgePairReceipts.route2500 12),
    (EarlyJoinBridgePairReceipts.route2500 13),
    (EarlyJoinBridgePairReceipts.route2500 14),
    (EarlyJoinBridgePairReceipts.route2500 15),
    (EarlyJoinBridgePairReceipts.route2500 16),
    (EarlyJoinBridgePairReceipts.route2500 17),
    (EarlyJoinBridgePairReceipts.route2500 18),
    (EarlyJoinBridgePairReceipts.route2500 19),
    (EarlyJoinBridgePairReceipts.route2520 0),
    trivial⟩)
theorem case24: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes35
private theorem allAxes69:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route2480 8),
    (EarlyJoinBridgePairReceipts.route2480 9),
    (EarlyJoinBridgePairReceipts.route2480 10),
    (EarlyJoinBridgePairReceipts.route2480 11),
    (EarlyJoinBridgePairReceipts.route2480 12),
    (EarlyJoinBridgePairReceipts.route2480 13),
    (EarlyJoinBridgePairReceipts.route2480 14),
    (EarlyJoinBridgePairReceipts.route2480 15),
    (EarlyJoinBridgePairReceipts.route2480 16),
    (EarlyJoinBridgePairReceipts.route2480 17),
    (EarlyJoinBridgePairReceipts.route2480 18),
    (EarlyJoinBridgePairReceipts.route2480 19),
    (EarlyJoinBridgePairReceipts.route2500 0),
    (EarlyJoinBridgePairReceipts.route2500 1),
    (EarlyJoinBridgePairReceipts.route2500 2),
    (EarlyJoinBridgePairReceipts.route2500 3),
    (EarlyJoinBridgePairReceipts.route2500 4),
    trivial⟩)
theorem case25: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes69
private theorem allAxes105:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route2460 10),
    (EarlyJoinBridgePairReceipts.route2460 11),
    (EarlyJoinBridgePairReceipts.route2460 12),
    (EarlyJoinBridgePairReceipts.route2460 13),
    (EarlyJoinBridgePairReceipts.route2460 14),
    (EarlyJoinBridgePairReceipts.route2460 15),
    (EarlyJoinBridgePairReceipts.route2460 16),
    (EarlyJoinBridgePairReceipts.route2460 17),
    (EarlyJoinBridgePairReceipts.route2460 18),
    (EarlyJoinBridgePairReceipts.route2460 19),
    (EarlyJoinBridgePairReceipts.route2480 0),
    (EarlyJoinBridgePairReceipts.route2480 1),
    (EarlyJoinBridgePairReceipts.route2480 2),
    (EarlyJoinBridgePairReceipts.route2480 3),
    (EarlyJoinBridgePairReceipts.route2480 4),
    (EarlyJoinBridgePairReceipts.route2480 5),
    (EarlyJoinBridgePairReceipts.route2480 6),
    (EarlyJoinBridgePairReceipts.route2480 7),
    trivial⟩)
theorem case26: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes105
private theorem allAxes143:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route2440 11),
    (EarlyJoinBridgePairReceipts.route2440 12),
    (EarlyJoinBridgePairReceipts.route2440 13),
    (EarlyJoinBridgePairReceipts.route2440 14),
    (EarlyJoinBridgePairReceipts.route2440 15),
    (EarlyJoinBridgePairReceipts.route2440 16),
    (EarlyJoinBridgePairReceipts.route2440 17),
    (EarlyJoinBridgePairReceipts.route2440 18),
    (EarlyJoinBridgePairReceipts.route2440 19),
    (EarlyJoinBridgePairReceipts.route2460 0),
    (EarlyJoinBridgePairReceipts.route2460 1),
    (EarlyJoinBridgePairReceipts.route2460 2),
    (EarlyJoinBridgePairReceipts.route2460 3),
    (EarlyJoinBridgePairReceipts.route2460 4),
    (EarlyJoinBridgePairReceipts.route2460 5),
    (EarlyJoinBridgePairReceipts.route2460 6),
    (EarlyJoinBridgePairReceipts.route2460 7),
    (EarlyJoinBridgePairReceipts.route2460 8),
    (EarlyJoinBridgePairReceipts.route2460 9),
    trivial⟩)
theorem case27: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes143
private theorem allAxes185:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,19,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route2420 10),
    (EarlyJoinBridgePairReceipts.route2420 11),
    (EarlyJoinBridgePairReceipts.route2420 12),
    (EarlyJoinBridgePairReceipts.route2420 13),
    (EarlyJoinBridgePairReceipts.route2420 14),
    (EarlyJoinBridgePairReceipts.route2420 15),
    (EarlyJoinBridgePairReceipts.route2420 16),
    (EarlyJoinBridgePairReceipts.route2420 17),
    (EarlyJoinBridgePairReceipts.route2420 18),
    (EarlyJoinBridgePairReceipts.route2420 19),
    (EarlyJoinBridgePairReceipts.route2440 0),
    (EarlyJoinBridgePairReceipts.route2440 1),
    (EarlyJoinBridgePairReceipts.route2440 2),
    (EarlyJoinBridgePairReceipts.route2440 3),
    (EarlyJoinBridgePairReceipts.route2440 4),
    (EarlyJoinBridgePairReceipts.route2440 5),
    (EarlyJoinBridgePairReceipts.route2440 6),
    (EarlyJoinBridgePairReceipts.route2440 7),
    (EarlyJoinBridgePairReceipts.route2440 8),
    (EarlyJoinBridgePairReceipts.route2440 9),
    (EarlyJoinBridgePairReceipts.route2440 10),
    trivial⟩)
theorem case28: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,19,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes185
private theorem allAxes235:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨25,27,9,3,21,some 24⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 24 ⟨
    (EarlyJoinBridgePairReceipts.route2400 5),
    (EarlyJoinBridgePairReceipts.route2400 6),
    (EarlyJoinBridgePairReceipts.route2400 7),
    (EarlyJoinBridgePairReceipts.route2400 8),
    (EarlyJoinBridgePairReceipts.route2400 9),
    (EarlyJoinBridgePairReceipts.route2400 10),
    (EarlyJoinBridgePairReceipts.route2400 11),
    (EarlyJoinBridgePairReceipts.route2400 12),
    (EarlyJoinBridgePairReceipts.route2400 13),
    (EarlyJoinBridgePairReceipts.route2400 14),
    (EarlyJoinBridgePairReceipts.route2400 15),
    (EarlyJoinBridgePairReceipts.route2400 16),
    (EarlyJoinBridgePairReceipts.route2400 17),
    (EarlyJoinBridgePairReceipts.route2400 18),
    (EarlyJoinBridgePairReceipts.route2400 19),
    (EarlyJoinBridgePairReceipts.route2420 0),
    (EarlyJoinBridgePairReceipts.route2420 1),
    (EarlyJoinBridgePairReceipts.route2420 2),
    (EarlyJoinBridgePairReceipts.route2420 3),
    (EarlyJoinBridgePairReceipts.route2420 4),
    (EarlyJoinBridgePairReceipts.route2420 5),
    (EarlyJoinBridgePairReceipts.route2420 6),
    (EarlyJoinBridgePairReceipts.route2420 7),
    (EarlyJoinBridgePairReceipts.route2420 8),
    (EarlyJoinBridgePairReceipts.route2420 9),
    trivial⟩)
theorem case29: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ allAxes235
end Research6969.EarlyJoinBridgeHardFit3At020
end Z6969Source2762

-- Source: Research6969.PairReceipts130
section Z6969Source2763
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2600 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,15,some 15,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test797],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,65,some 96,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test87],[]⟩,2,markedIntersection⟩]
private theorem paid2600 : EarlyJoinBridgeStockPairs.checked rows2600 = true := by decide +kernel
theorem route2600 (i : Fin 20) : (rows2600.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2600 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2763

-- Source: Research6969.EarlyJoinBridgeHardFit3At030
section Z6969Source2764
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2520 14)
theorem case30: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2520 13)
theorem case31: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route2520 12)
theorem case32: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route2520 11)
theorem case33: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route2520 10)
theorem case34: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2520 8)
private def leaf6 := (EarlyJoinBridgePairReceipts.route2520 9)
private def weight7 := EarlyJoinBridgePairRoute.weight 305537 leaf5 leaf6
theorem case35: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2520 6)
private def leaf9 := (EarlyJoinBridgePairReceipts.route2520 7)
private def weight10 := EarlyJoinBridgePairRoute.weight 303737 leaf8 leaf9
theorem case36: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight10
private def leaf11 := (EarlyJoinBridgePairReceipts.route2520 5)
theorem case37: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf11
private def leaf12 := (EarlyJoinBridgePairReceipts.route2520 4)
theorem case38: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf12
private def leaf13 := (EarlyJoinBridgePairReceipts.route2600 18)
theorem case39: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨28,32,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf13
end Research6969.EarlyJoinBridgeHardFit3At030
end Z6969Source2764

-- Source: Research6969.PairReceipts127
section Z6969Source2765
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2540 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩]
private theorem paid2540 : EarlyJoinBridgeStockPairs.checked rows2540 = true := by decide +kernel
theorem route2540 (i : Fin 20) : (rows2540.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2540 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2765

-- Source: Research6969.PairReceipts128
section Z6969Source2766
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2560 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,18,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test831],[]⟩,2,surfaceIntersection⟩]
private theorem paid2560 : EarlyJoinBridgeStockPairs.checked rows2560 = true := by decide +kernel
theorem route2560 (i : Fin 20) : (rows2560.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2560 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2766

-- Source: Research6969.PairReceipts129
section Z6969Source2767
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2580 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨28,32,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid2580 : EarlyJoinBridgeStockPairs.checked rows2580 = true := by decide +kernel
theorem route2580 (i : Fin 20) : (rows2580.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2580 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2767
