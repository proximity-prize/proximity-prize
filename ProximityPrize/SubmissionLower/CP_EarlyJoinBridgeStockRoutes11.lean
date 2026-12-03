import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes10
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit1At190
section Z6969Source2648
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At190
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route920 18)
theorem case190: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route920 17)
theorem case191: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route920 16)
theorem case192: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route920 15)
theorem case193: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route920 14)
theorem case194: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route920 13)
theorem case195: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route920 12)
theorem case196: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route920 11)
theorem case197: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route920 10)
theorem case198: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route920 9)
theorem case199: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit1At190
end Z6969Source2648

-- Source: Research6969.PairReceipts047
section Z6969Source2649
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows940 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,721,12,1,49,some 64,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test5,EarlyJoinBridgeMeasuredChoices.test6],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,41,some 48,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test3,EarlyJoinBridgeMeasuredChoices.test4],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,33,some 40,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test1,EarlyJoinBridgeMeasuredChoices.test2],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,29,some 32,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test0],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,25,some 28,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,21,some 24,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,17,some 20,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,13,some 16,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,9,some 12,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,4,some 8,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,2,some 3,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,1,some 1,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,0,some 0,0,none,128638,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,0,⟨(.node 8040638179238854),.whole,.impossible,291326⟩⟩,
  ⟨⟨64,721,12,2,41,some 48,0,none,291326,[EarlyJoinBridgeMeasuredChoices.test124,EarlyJoinBridgeMeasuredChoices.test125],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,0,⟨(.node 8059959167344767),.whole,.impossible,302577⟩⟩]
private theorem paid940 : EarlyJoinBridgeStockPairs.checked rows940 = true := by decide +kernel
theorem route940 (i : Fin 20) : (rows940.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid940 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2649

-- Source: Research6969.EarlyJoinBridgeHardFit1At200
section Z6969Source2650
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At200
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route920 8)
theorem case200: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route920 7)
theorem case201: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route920 6)
theorem case202: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route920 5)
theorem case203: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,29,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route920 4)
theorem case204: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route920 3)
theorem case205: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route920 2)
theorem case206: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,37,some 38⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route920 1)
theorem case207: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,39,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route940 12)
theorem case208: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,0,some 0⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route940 11)
theorem case209: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,1,some 1⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit1At200
end Z6969Source2650

-- Source: Research6969.EarlyJoinBridgeHardFit1At210
section Z6969Source2651
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At210
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route940 10)
theorem case210: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,2,some 3⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route940 9)
theorem case211: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route940 8)
theorem case212: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route940 7)
theorem case213: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route940 6)
theorem case214: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route940 5)
theorem case215: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route940 4)
theorem case216: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route940 3)
theorem case217: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route940 2)
theorem case218: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route940 1)
theorem case219: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit1At210
end Z6969Source2651

-- Source: Research6969.PairReceipts048
section Z6969Source2652
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows960 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,721,12,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166,EarlyJoinBridgeMeasuredChoices.test167],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25,EarlyJoinBridgeMeasuredChoices.test26],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,17,some 20,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,13,some 16,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,9,some 12,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,4,some 8,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,2,some 3,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,1,some 1,0,none,257277,[],[]⟩,0,⟨.surface,.whole,.surface,0⟩⟩,
  ⟨⟨64,721,12,2,0,some 0,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩]
private theorem paid960 : EarlyJoinBridgeStockPairs.checked rows960 = true := by decide +kernel
theorem route960 (i : Fin 20) : (rows960.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid960 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2652

-- Source: Research6969.EarlyJoinBridgeHardFit1At220
section Z6969Source2653
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At220
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route940 0)
theorem case220: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route960 8)
theorem case221: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,0,some 0⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route960 7)
theorem case222: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,1,some 1⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route960 6)
theorem case223: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,2,some 3⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route960 5)
theorem case224: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route960 4)
theorem case225: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route960 3)
theorem case226: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route960 2)
theorem case227: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route960 1)
theorem case228: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route940 19)
private def leaf10 := (EarlyJoinBridgePairReceipts.route960 0)
private def weight11 := EarlyJoinBridgePairRoute.weight 302577 leaf9 leaf10
theorem case229: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight11
end Research6969.EarlyJoinBridgeHardFit1At220
end Z6969Source2653

-- Source: Research6969.EarlyJoinBridgeHardFit1At230
section Z6969Source2654
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At230
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route940 18)
theorem case230: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route940 17)
theorem case231: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route940 16)
theorem case232: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route940 14)
private def leaf4 := (EarlyJoinBridgePairReceipts.route940 15)
private def weight5 := EarlyJoinBridgePairRoute.weight 291326 leaf3 leaf4
theorem case233: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route940 13)
theorem case234: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,49,some 52⟩:=EarlyJoinBridgePairRoute.start _ leaf6
end Research6969.EarlyJoinBridgeHardFit1At230
end Z6969Source2654

-- Source: Research6969.EarlyJoinBridgeHardComplete1
section Z6969Source2655
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete1
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<7):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At000.case0
  · exact EarlyJoinBridgeHardFit1At000.case1
  · exact EarlyJoinBridgeHardFit1At000.case2
  · exact EarlyJoinBridgeHardFit1At000.case3
  · exact EarlyJoinBridgeHardFit1At000.case4
  · exact EarlyJoinBridgeHardFit1At000.case5
  · exact EarlyJoinBridgeHardFit1At000.case6
private theorem covered7_14 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:7≤j.val) (h:j.val<14):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At000.case7
  · exact EarlyJoinBridgeHardFit1At000.case8
  · exact EarlyJoinBridgeHardFit1At000.case9
  · exact EarlyJoinBridgeHardFit1At010.case10
  · exact EarlyJoinBridgeHardFit1At010.case11
  · exact EarlyJoinBridgeHardFit1At010.case12
  · exact EarlyJoinBridgeHardFit1At010.case13
private theorem covered0_14 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<14):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<7
  · exact covered0_7 j l low
  · exact covered7_14 j (by omega) h
private theorem covered14_21 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:14≤j.val) (h:j.val<21):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At010.case14
  · exact EarlyJoinBridgeHardFit1At010.case15
  · exact EarlyJoinBridgeHardFit1At010.case16
  · exact EarlyJoinBridgeHardFit1At010.case17
  · exact EarlyJoinBridgeHardFit1At010.case18
  · exact EarlyJoinBridgeHardFit1At010.case19
  · exact EarlyJoinBridgeHardFit1At020.case20
private theorem covered21_29 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:21≤j.val) (h:j.val<29):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At020.case21
  · exact EarlyJoinBridgeHardFit1At020.case22
  · exact EarlyJoinBridgeHardFit1At020.case23
  · exact EarlyJoinBridgeHardFit1At020.case24
  · exact EarlyJoinBridgeHardFit1At020.case25
  · exact EarlyJoinBridgeHardFit1At020.case26
  · exact EarlyJoinBridgeHardFit1At020.case27
  · exact EarlyJoinBridgeHardFit1At020.case28
private theorem covered14_29 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:14≤j.val) (h:j.val<29):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<21
  · exact covered14_21 j l low
  · exact covered21_29 j (by omega) h
private theorem covered0_29 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<29):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<14
  · exact covered0_14 j l low
  · exact covered14_29 j (by omega) h
private theorem covered29_36 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:29≤j.val) (h:j.val<36):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At020.case29
  · exact EarlyJoinBridgeHardFit1At030.case30
  · exact EarlyJoinBridgeHardFit1At030.case31
  · exact EarlyJoinBridgeHardFit1At030.case32
  · exact EarlyJoinBridgeHardFit1At030.case33
  · exact EarlyJoinBridgeHardFit1At030.case34
  · exact EarlyJoinBridgeHardFit1At030.case35
private theorem covered36_43 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:36≤j.val) (h:j.val<43):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At030.case36
  · exact EarlyJoinBridgeHardFit1At030.case37
  · exact EarlyJoinBridgeHardFit1At030.case38
  · exact EarlyJoinBridgeHardFit1At030.case39
  · exact EarlyJoinBridgeHardFit1At040.case40
  · exact EarlyJoinBridgeHardFit1At040.case41
  · exact EarlyJoinBridgeHardFit1At040.case42
private theorem covered29_43 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:29≤j.val) (h:j.val<43):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<36
  · exact covered29_36 j l low
  · exact covered36_43 j (by omega) h
private theorem covered43_50 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:43≤j.val) (h:j.val<50):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At040.case43
  · exact EarlyJoinBridgeHardFit1At040.case44
  · exact EarlyJoinBridgeHardFit1At040.case45
  · exact EarlyJoinBridgeHardFit1At040.case46
  · exact EarlyJoinBridgeHardFit1At040.case47
  · exact EarlyJoinBridgeHardFit1At040.case48
  · exact EarlyJoinBridgeHardFit1At040.case49
private theorem covered50_58 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:50≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At050.case50
  · exact EarlyJoinBridgeHardFit1At050.case51
  · exact EarlyJoinBridgeHardFit1At050.case52
  · exact EarlyJoinBridgeHardFit1At050.case53
  · exact EarlyJoinBridgeHardFit1At050.case54
  · exact EarlyJoinBridgeHardFit1At050.case55
  · exact EarlyJoinBridgeHardFit1At050.case56
  · exact EarlyJoinBridgeHardFit1At050.case57
private theorem covered43_58 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:43≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<50
  · exact covered43_50 j l low
  · exact covered50_58 j (by omega) h
private theorem covered29_58 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:29≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<43
  · exact covered29_43 j l low
  · exact covered43_58 j (by omega) h
private theorem covered0_58 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<29
  · exact covered0_29 j l low
  · exact covered29_58 j (by omega) h
private theorem covered58_65 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<65):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At050.case58
  · exact EarlyJoinBridgeHardFit1At050.case59
  · exact EarlyJoinBridgeHardFit1At060.case60
  · exact EarlyJoinBridgeHardFit1At060.case61
  · exact EarlyJoinBridgeHardFit1At060.case62
  · exact EarlyJoinBridgeHardFit1At060.case63
  · exact EarlyJoinBridgeHardFit1At060.case64
private theorem covered65_72 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:65≤j.val) (h:j.val<72):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At060.case65
  · exact EarlyJoinBridgeHardFit1At060.case66
  · exact EarlyJoinBridgeHardFit1At060.case67
  · exact EarlyJoinBridgeHardFit1At060.case68
  · exact EarlyJoinBridgeHardFit1At060.case69
  · exact EarlyJoinBridgeHardFit1At070.case70
  · exact EarlyJoinBridgeHardFit1At070.case71
private theorem covered58_72 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<72):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<65
  · exact covered58_65 j l low
  · exact covered65_72 j (by omega) h
private theorem covered72_79 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:72≤j.val) (h:j.val<79):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At070.case72
  · exact EarlyJoinBridgeHardFit1At070.case73
  · exact EarlyJoinBridgeHardFit1At070.case74
  · exact EarlyJoinBridgeHardFit1At070.case75
  · exact EarlyJoinBridgeHardFit1At070.case76
  · exact EarlyJoinBridgeHardFit1At070.case77
  · exact EarlyJoinBridgeHardFit1At070.case78
private theorem covered79_87 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:79≤j.val) (h:j.val<87):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At070.case79
  · exact EarlyJoinBridgeHardFit1At080.case80
  · exact EarlyJoinBridgeHardFit1At080.case81
  · exact EarlyJoinBridgeHardFit1At080.case82
  · exact EarlyJoinBridgeHardFit1At080.case83
  · exact EarlyJoinBridgeHardFit1At080.case84
  · exact EarlyJoinBridgeHardFit1At080.case85
  · exact EarlyJoinBridgeHardFit1At080.case86
private theorem covered72_87 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:72≤j.val) (h:j.val<87):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<79
  · exact covered72_79 j l low
  · exact covered79_87 j (by omega) h
private theorem covered58_87 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<87):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<72
  · exact covered58_72 j l low
  · exact covered72_87 j (by omega) h
private theorem covered87_94 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:87≤j.val) (h:j.val<94):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At080.case87
  · exact EarlyJoinBridgeHardFit1At080.case88
  · exact EarlyJoinBridgeHardFit1At080.case89
  · exact EarlyJoinBridgeHardFit1At090.case90
  · exact EarlyJoinBridgeHardFit1At090.case91
  · exact EarlyJoinBridgeHardFit1At090.case92
  · exact EarlyJoinBridgeHardFit1At090.case93
private theorem covered94_102 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:94≤j.val) (h:j.val<102):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At090.case94
  · exact EarlyJoinBridgeHardFit1At090.case95
  · exact EarlyJoinBridgeHardFit1At090.case96
  · exact EarlyJoinBridgeHardFit1At090.case97
  · exact EarlyJoinBridgeHardFit1At090.case98
  · exact EarlyJoinBridgeHardFit1At090.case99
  · exact EarlyJoinBridgeHardFit1At100.case100
  · exact EarlyJoinBridgeHardFit1At100.case101
private theorem covered87_102 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:87≤j.val) (h:j.val<102):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<94
  · exact covered87_94 j l low
  · exact covered94_102 j (by omega) h
private theorem covered102_109 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:102≤j.val) (h:j.val<109):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At100.case102
  · exact EarlyJoinBridgeHardFit1At100.case103
  · exact EarlyJoinBridgeHardFit1At100.case104
  · exact EarlyJoinBridgeHardFit1At100.case105
  · exact EarlyJoinBridgeHardFit1At100.case106
  · exact EarlyJoinBridgeHardFit1At100.case107
  · exact EarlyJoinBridgeHardFit1At100.case108
private theorem covered109_117 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:109≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At100.case109
  · exact EarlyJoinBridgeHardFit1At110.case110
  · exact EarlyJoinBridgeHardFit1At110.case111
  · exact EarlyJoinBridgeHardFit1At110.case112
  · exact EarlyJoinBridgeHardFit1At110.case113
  · exact EarlyJoinBridgeHardFit1At110.case114
  · exact EarlyJoinBridgeHardFit1At110.case115
  · exact EarlyJoinBridgeHardFit1At110.case116
private theorem covered102_117 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:102≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<109
  · exact covered102_109 j l low
  · exact covered109_117 j (by omega) h
private theorem covered87_117 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:87≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<102
  · exact covered87_102 j l low
  · exact covered102_117 j (by omega) h
private theorem covered58_117 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<87
  · exact covered58_87 j l low
  · exact covered87_117 j (by omega) h
private theorem covered0_117 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<58
  · exact covered0_58 j l low
  · exact covered58_117 j (by omega) h
private theorem covered117_124 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<124):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At110.case117
  · exact EarlyJoinBridgeHardFit1At110.case118
  · exact EarlyJoinBridgeHardFit1At110.case119
  · exact EarlyJoinBridgeHardFit1At120.case120
  · exact EarlyJoinBridgeHardFit1At120.case121
  · exact EarlyJoinBridgeHardFit1At120.case122
  · exact EarlyJoinBridgeHardFit1At120.case123
private theorem covered124_131 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:124≤j.val) (h:j.val<131):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At120.case124
  · exact EarlyJoinBridgeHardFit1At120.case125
  · exact EarlyJoinBridgeHardFit1At120.case126
  · exact EarlyJoinBridgeHardFit1At120.case127
  · exact EarlyJoinBridgeHardFit1At120.case128
  · exact EarlyJoinBridgeHardFit1At120.case129
  · exact EarlyJoinBridgeHardFit1At130.case130
private theorem covered117_131 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<131):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<124
  · exact covered117_124 j l low
  · exact covered124_131 j (by omega) h
private theorem covered131_138 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:131≤j.val) (h:j.val<138):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At130.case131
  · exact EarlyJoinBridgeHardFit1At130.case132
  · exact EarlyJoinBridgeHardFit1At130.case133
  · exact EarlyJoinBridgeHardFit1At130.case134
  · exact EarlyJoinBridgeHardFit1At130.case135
  · exact EarlyJoinBridgeHardFit1At130.case136
  · exact EarlyJoinBridgeHardFit1At130.case137
private theorem covered138_146 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:138≤j.val) (h:j.val<146):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At130.case138
  · exact EarlyJoinBridgeHardFit1At130.case139
  · exact EarlyJoinBridgeHardFit1At140.case140
  · exact EarlyJoinBridgeHardFit1At140.case141
  · exact EarlyJoinBridgeHardFit1At140.case142
  · exact EarlyJoinBridgeHardFit1At140.case143
  · exact EarlyJoinBridgeHardFit1At140.case144
  · exact EarlyJoinBridgeHardFit1At140.case145
private theorem covered131_146 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:131≤j.val) (h:j.val<146):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<138
  · exact covered131_138 j l low
  · exact covered138_146 j (by omega) h
private theorem covered117_146 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<146):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<131
  · exact covered117_131 j l low
  · exact covered131_146 j (by omega) h
private theorem covered146_153 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:146≤j.val) (h:j.val<153):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At140.case146
  · exact EarlyJoinBridgeHardFit1At140.case147
  · exact EarlyJoinBridgeHardFit1At140.case148
  · exact EarlyJoinBridgeHardFit1At140.case149
  · exact EarlyJoinBridgeHardFit1At150.case150
  · exact EarlyJoinBridgeHardFit1At150.case151
  · exact EarlyJoinBridgeHardFit1At150.case152
private theorem covered153_161 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:153≤j.val) (h:j.val<161):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At150.case153
  · exact EarlyJoinBridgeHardFit1At150.case154
  · exact EarlyJoinBridgeHardFit1At150.case155
  · exact EarlyJoinBridgeHardFit1At150.case156
  · exact EarlyJoinBridgeHardFit1At150.case157
  · exact EarlyJoinBridgeHardFit1At150.case158
  · exact EarlyJoinBridgeHardFit1At150.case159
  · exact EarlyJoinBridgeHardFit1At160.case160
private theorem covered146_161 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:146≤j.val) (h:j.val<161):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<153
  · exact covered146_153 j l low
  · exact covered153_161 j (by omega) h
private theorem covered161_168 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:161≤j.val) (h:j.val<168):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At160.case161
  · exact EarlyJoinBridgeHardFit1At160.case162
  · exact EarlyJoinBridgeHardFit1At160.case163
  · exact EarlyJoinBridgeHardFit1At160.case164
  · exact EarlyJoinBridgeHardFit1At160.case165
  · exact EarlyJoinBridgeHardFit1At160.case166
  · exact EarlyJoinBridgeHardFit1At160.case167
private theorem covered168_176 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:168≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At160.case168
  · exact EarlyJoinBridgeHardFit1At160.case169
  · exact EarlyJoinBridgeHardFit1At170.case170
  · exact EarlyJoinBridgeHardFit1At170.case171
  · exact EarlyJoinBridgeHardFit1At170.case172
  · exact EarlyJoinBridgeHardFit1At170.case173
  · exact EarlyJoinBridgeHardFit1At170.case174
  · exact EarlyJoinBridgeHardFit1At170.case175
private theorem covered161_176 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:161≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<168
  · exact covered161_168 j l low
  · exact covered168_176 j (by omega) h
private theorem covered146_176 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:146≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<161
  · exact covered146_161 j l low
  · exact covered161_176 j (by omega) h
private theorem covered117_176 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<146
  · exact covered117_146 j l low
  · exact covered146_176 j (by omega) h
private theorem covered176_183 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<183):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At170.case176
  · exact EarlyJoinBridgeHardFit1At170.case177
  · exact EarlyJoinBridgeHardFit1At170.case178
  · exact EarlyJoinBridgeHardFit1At170.case179
  · exact EarlyJoinBridgeHardFit1At180.case180
  · exact EarlyJoinBridgeHardFit1At180.case181
  · exact EarlyJoinBridgeHardFit1At180.case182
private theorem covered183_190 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:183≤j.val) (h:j.val<190):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At180.case183
  · exact EarlyJoinBridgeHardFit1At180.case184
  · exact EarlyJoinBridgeHardFit1At180.case185
  · exact EarlyJoinBridgeHardFit1At180.case186
  · exact EarlyJoinBridgeHardFit1At180.case187
  · exact EarlyJoinBridgeHardFit1At180.case188
  · exact EarlyJoinBridgeHardFit1At180.case189
private theorem covered176_190 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<190):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<183
  · exact covered176_183 j l low
  · exact covered183_190 j (by omega) h
private theorem covered190_197 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:190≤j.val) (h:j.val<197):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At190.case190
  · exact EarlyJoinBridgeHardFit1At190.case191
  · exact EarlyJoinBridgeHardFit1At190.case192
  · exact EarlyJoinBridgeHardFit1At190.case193
  · exact EarlyJoinBridgeHardFit1At190.case194
  · exact EarlyJoinBridgeHardFit1At190.case195
  · exact EarlyJoinBridgeHardFit1At190.case196
private theorem covered197_205 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:197≤j.val) (h:j.val<205):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At190.case197
  · exact EarlyJoinBridgeHardFit1At190.case198
  · exact EarlyJoinBridgeHardFit1At190.case199
  · exact EarlyJoinBridgeHardFit1At200.case200
  · exact EarlyJoinBridgeHardFit1At200.case201
  · exact EarlyJoinBridgeHardFit1At200.case202
  · exact EarlyJoinBridgeHardFit1At200.case203
  · exact EarlyJoinBridgeHardFit1At200.case204
private theorem covered190_205 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:190≤j.val) (h:j.val<205):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<197
  · exact covered190_197 j l low
  · exact covered197_205 j (by omega) h
private theorem covered176_205 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<205):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<190
  · exact covered176_190 j l low
  · exact covered190_205 j (by omega) h
private theorem covered205_212 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:205≤j.val) (h:j.val<212):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At200.case205
  · exact EarlyJoinBridgeHardFit1At200.case206
  · exact EarlyJoinBridgeHardFit1At200.case207
  · exact EarlyJoinBridgeHardFit1At200.case208
  · exact EarlyJoinBridgeHardFit1At200.case209
  · exact EarlyJoinBridgeHardFit1At210.case210
  · exact EarlyJoinBridgeHardFit1At210.case211
private theorem covered212_220 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:212≤j.val) (h:j.val<220):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At210.case212
  · exact EarlyJoinBridgeHardFit1At210.case213
  · exact EarlyJoinBridgeHardFit1At210.case214
  · exact EarlyJoinBridgeHardFit1At210.case215
  · exact EarlyJoinBridgeHardFit1At210.case216
  · exact EarlyJoinBridgeHardFit1At210.case217
  · exact EarlyJoinBridgeHardFit1At210.case218
  · exact EarlyJoinBridgeHardFit1At210.case219
private theorem covered205_220 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:205≤j.val) (h:j.val<220):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<212
  · exact covered205_212 j l low
  · exact covered212_220 j (by omega) h
private theorem covered220_227 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:220≤j.val) (h:j.val<227):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At220.case220
  · exact EarlyJoinBridgeHardFit1At220.case221
  · exact EarlyJoinBridgeHardFit1At220.case222
  · exact EarlyJoinBridgeHardFit1At220.case223
  · exact EarlyJoinBridgeHardFit1At220.case224
  · exact EarlyJoinBridgeHardFit1At220.case225
  · exact EarlyJoinBridgeHardFit1At220.case226
private theorem covered227_235 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:227≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit1At220.case227
  · exact EarlyJoinBridgeHardFit1At220.case228
  · exact EarlyJoinBridgeHardFit1At220.case229
  · exact EarlyJoinBridgeHardFit1At230.case230
  · exact EarlyJoinBridgeHardFit1At230.case231
  · exact EarlyJoinBridgeHardFit1At230.case232
  · exact EarlyJoinBridgeHardFit1At230.case233
  · exact EarlyJoinBridgeHardFit1At230.case234
private theorem covered220_235 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:220≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<227
  · exact covered220_227 j l low
  · exact covered227_235 j (by omega) h
private theorem covered205_235 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:205≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<220
  · exact covered205_220 j l low
  · exact covered220_235 j (by omega) h
private theorem covered176_235 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<205
  · exact covered176_205 j l low
  · exact covered205_235 j (by omega) h
private theorem covered117_235 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<176
  · exact covered117_176 j l low
  · exact covered176_235 j (by omega) h
private theorem covered0_235 (j:Fin EarlyJoinBridgeHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinBridgeHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<117
  · exact covered0_117 j l low
  · exact covered117_235 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed1.Required:=fun j=>covered0_235 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete1
end Z6969Source2655

-- Source: Research6969.PairReceipts055
section Z6969Source2656
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1100 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,13,some 16,0,none,257277,[],[]⟩,15,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257277,[],[]⟩,16,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨64,581,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨64,581,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨64,581,12,2,17,some 20,0,none,257277,[],[]⟩,17,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨23,24,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩]
private theorem paid1100 : EarlyJoinBridgeStockPairs.checked rows1100 = true := by decide +kernel
theorem route1100 (i : Fin 20) : (rows1100.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1100 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2656

-- Source: Research6969.PairReceipts056
section Z6969Source2657
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1120 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨23,24,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,1,markedWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid1120 : EarlyJoinBridgeStockPairs.checked rows1120 = true := by decide +kernel
theorem route1120 (i : Fin 20) : (rows1120.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1120 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2657

-- Source: Research6969.PairReceipts059
section Z6969Source2658
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1180 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨23,24,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,13,some 13,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,1,markedWhole⟩]
private theorem paid1180 : EarlyJoinBridgeStockPairs.checked rows1180 = true := by decide +kernel
theorem route1180 (i : Fin 20) : (rows1180.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1180 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2658

-- Source: Research6969.EarlyJoinBridgeHardFit2At000
section Z6969Source2659
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1120 5)
theorem case0: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1120 4)
theorem case1: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1120 3)
theorem case2: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1120 2)
theorem case3: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1120 1)
theorem case4: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1100 19)
private def leaf6 := (EarlyJoinBridgePairReceipts.route1120 0)
private def weight7 := EarlyJoinBridgePairRoute.weight 302577 leaf5 leaf6
theorem case5: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1100 18)
theorem case6: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1180 18)
theorem case7: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route1180 17)
theorem case8: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route1180 16)
theorem case9: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf11
end Research6969.EarlyJoinBridgeHardFit2At000
end Z6969Source2659

-- Source: Research6969.PairReceipts057
section Z6969Source2660
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1140 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨23,24,9,3,17,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩]
private theorem paid1140 : EarlyJoinBridgeStockPairs.checked rows1140 = true := by decide +kernel
theorem route1140 (i : Fin 20) : (rows1140.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1140 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2660

-- Source: Research6969.PairReceipts058
section Z6969Source2661
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1160 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨23,24,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩]
private theorem paid1160 : EarlyJoinBridgeStockPairs.checked rows1160 = true := by decide +kernel
theorem route1160 (i : Fin 20) : (rows1160.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1160 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2661

-- Source: Research6969.PairReceipts060
section Z6969Source2662
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1200 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,1,markedWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩]
private theorem paid1200 : EarlyJoinBridgeStockPairs.checked rows1200 = true := by decide +kernel
theorem route1200 (i : Fin 20) : (rows1200.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1200 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2662

-- Source: Research6969.EarlyJoinBridgeHardFit2At010
section Z6969Source2663
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes29:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route1180 1),
    (EarlyJoinBridgePairReceipts.route1180 2),
    (EarlyJoinBridgePairReceipts.route1180 3),
    (EarlyJoinBridgePairReceipts.route1180 4),
    (EarlyJoinBridgePairReceipts.route1180 5),
    (EarlyJoinBridgePairReceipts.route1180 6),
    (EarlyJoinBridgePairReceipts.route1180 7),
    (EarlyJoinBridgePairReceipts.route1180 8),
    (EarlyJoinBridgePairReceipts.route1180 9),
    (EarlyJoinBridgePairReceipts.route1180 10),
    (EarlyJoinBridgePairReceipts.route1180 11),
    (EarlyJoinBridgePairReceipts.route1180 12),
    (EarlyJoinBridgePairReceipts.route1180 13),
    (EarlyJoinBridgePairReceipts.route1180 14),
    (EarlyJoinBridgePairReceipts.route1180 15),
    trivial⟩)
theorem case10: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ allAxes29
private theorem allAxes61:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route1160 5),
    (EarlyJoinBridgePairReceipts.route1160 6),
    (EarlyJoinBridgePairReceipts.route1160 7),
    (EarlyJoinBridgePairReceipts.route1160 8),
    (EarlyJoinBridgePairReceipts.route1160 9),
    (EarlyJoinBridgePairReceipts.route1160 10),
    (EarlyJoinBridgePairReceipts.route1160 11),
    (EarlyJoinBridgePairReceipts.route1160 12),
    (EarlyJoinBridgePairReceipts.route1160 13),
    (EarlyJoinBridgePairReceipts.route1160 14),
    (EarlyJoinBridgePairReceipts.route1160 15),
    (EarlyJoinBridgePairReceipts.route1160 16),
    (EarlyJoinBridgePairReceipts.route1160 17),
    (EarlyJoinBridgePairReceipts.route1160 18),
    (EarlyJoinBridgePairReceipts.route1160 19),
    (EarlyJoinBridgePairReceipts.route1180 0),
    trivial⟩)
theorem case11: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes61
private theorem allAxes95:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route1140 8),
    (EarlyJoinBridgePairReceipts.route1140 9),
    (EarlyJoinBridgePairReceipts.route1140 10),
    (EarlyJoinBridgePairReceipts.route1140 11),
    (EarlyJoinBridgePairReceipts.route1140 12),
    (EarlyJoinBridgePairReceipts.route1140 13),
    (EarlyJoinBridgePairReceipts.route1140 14),
    (EarlyJoinBridgePairReceipts.route1140 15),
    (EarlyJoinBridgePairReceipts.route1140 16),
    (EarlyJoinBridgePairReceipts.route1140 17),
    (EarlyJoinBridgePairReceipts.route1140 18),
    (EarlyJoinBridgePairReceipts.route1140 19),
    (EarlyJoinBridgePairReceipts.route1160 0),
    (EarlyJoinBridgePairReceipts.route1160 1),
    (EarlyJoinBridgePairReceipts.route1160 2),
    (EarlyJoinBridgePairReceipts.route1160 3),
    (EarlyJoinBridgePairReceipts.route1160 4),
    trivial⟩)
theorem case12: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes95
private theorem allAxes137:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,17,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route1120 7),
    (EarlyJoinBridgePairReceipts.route1120 8),
    (EarlyJoinBridgePairReceipts.route1120 9),
    (EarlyJoinBridgePairReceipts.route1120 10),
    (EarlyJoinBridgePairReceipts.route1120 11),
    (EarlyJoinBridgePairReceipts.route1120 12),
    (EarlyJoinBridgePairReceipts.route1120 13),
    (EarlyJoinBridgePairReceipts.route1120 14),
    (EarlyJoinBridgePairReceipts.route1120 15),
    (EarlyJoinBridgePairReceipts.route1120 16),
    (EarlyJoinBridgePairReceipts.route1120 17),
    (EarlyJoinBridgePairReceipts.route1120 18),
    (EarlyJoinBridgePairReceipts.route1120 19),
    (EarlyJoinBridgePairReceipts.route1140 0),
    (EarlyJoinBridgePairReceipts.route1140 1),
    (EarlyJoinBridgePairReceipts.route1140 2),
    (EarlyJoinBridgePairReceipts.route1140 3),
    (EarlyJoinBridgePairReceipts.route1140 4),
    (EarlyJoinBridgePairReceipts.route1140 5),
    (EarlyJoinBridgePairReceipts.route1140 6),
    (EarlyJoinBridgePairReceipts.route1140 7),
    trivial⟩)
theorem case13: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes137
private def leaf138 := (EarlyJoinBridgePairReceipts.route1120 6)
theorem case14: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf138
private def leaf139 := (EarlyJoinBridgePairReceipts.route1200 7)
theorem case15: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf139
private def leaf140 := (EarlyJoinBridgePairReceipts.route1200 6)
theorem case16: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf140
private def leaf141 := (EarlyJoinBridgePairReceipts.route1200 5)
theorem case17: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf141
private def leaf142 := (EarlyJoinBridgePairReceipts.route1200 4)
theorem case18: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf142
private def leaf143 := (EarlyJoinBridgePairReceipts.route1200 3)
theorem case19: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf143
end Research6969.EarlyJoinBridgeHardFit2At010
end Z6969Source2663

-- Source: Research6969.PairReceipts063
section Z6969Source2664
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1260 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩]
private theorem paid1260 : EarlyJoinBridgeStockPairs.checked rows1260 = true := by decide +kernel
theorem route1260 (i : Fin 20) : (rows1260.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1260 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2664

-- Source: Research6969.PairReceipts064
section Z6969Source2665
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1280 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid1280 : EarlyJoinBridgeStockPairs.checked rows1280 = true := by decide +kernel
theorem route1280 (i : Fin 20) : (rows1280.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1280 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2665

-- Source: Research6969.PairReceipts065
section Z6969Source2666
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1300 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩]
private theorem paid1300 : EarlyJoinBridgeStockPairs.checked rows1300 = true := by decide +kernel
theorem route1300 (i : Fin 20) : (rows1300.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1300 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2666

-- Source: Research6969.PairReceipts066
section Z6969Source2667
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1320 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,14,some 14,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,13,some 13,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩]
private theorem paid1320 : EarlyJoinBridgeStockPairs.checked rows1320 = true := by decide +kernel
theorem route1320 (i : Fin 20) : (rows1320.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1320 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2667

-- Source: Research6969.EarlyJoinBridgeHardFit2At020
section Z6969Source2668
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1200 1)
private def leaf1 := (EarlyJoinBridgePairReceipts.route1200 2)
private def weight2 := EarlyJoinBridgePairRoute.weight 302577 leaf0 leaf1
theorem case20: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1200 0)
theorem case21: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1180 19)
theorem case22: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1320 17)
theorem case23: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1320 16)
theorem case24: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1320 15)
theorem case25: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private theorem allAxes37:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route1320 0),
    (EarlyJoinBridgePairReceipts.route1320 1),
    (EarlyJoinBridgePairReceipts.route1320 2),
    (EarlyJoinBridgePairReceipts.route1320 3),
    (EarlyJoinBridgePairReceipts.route1320 4),
    (EarlyJoinBridgePairReceipts.route1320 5),
    (EarlyJoinBridgePairReceipts.route1320 6),
    (EarlyJoinBridgePairReceipts.route1320 7),
    (EarlyJoinBridgePairReceipts.route1320 8),
    (EarlyJoinBridgePairReceipts.route1320 9),
    (EarlyJoinBridgePairReceipts.route1320 10),
    (EarlyJoinBridgePairReceipts.route1320 11),
    (EarlyJoinBridgePairReceipts.route1320 12),
    (EarlyJoinBridgePairReceipts.route1320 13),
    (EarlyJoinBridgePairReceipts.route1320 14),
    trivial⟩)
theorem case26: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ allAxes37
private theorem allAxes69:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route1300 4),
    (EarlyJoinBridgePairReceipts.route1300 5),
    (EarlyJoinBridgePairReceipts.route1300 6),
    (EarlyJoinBridgePairReceipts.route1300 7),
    (EarlyJoinBridgePairReceipts.route1300 8),
    (EarlyJoinBridgePairReceipts.route1300 9),
    (EarlyJoinBridgePairReceipts.route1300 10),
    (EarlyJoinBridgePairReceipts.route1300 11),
    (EarlyJoinBridgePairReceipts.route1300 12),
    (EarlyJoinBridgePairReceipts.route1300 13),
    (EarlyJoinBridgePairReceipts.route1300 14),
    (EarlyJoinBridgePairReceipts.route1300 15),
    (EarlyJoinBridgePairReceipts.route1300 16),
    (EarlyJoinBridgePairReceipts.route1300 17),
    (EarlyJoinBridgePairReceipts.route1300 18),
    (EarlyJoinBridgePairReceipts.route1300 19),
    trivial⟩)
theorem case27: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes69
private theorem allAxes103:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route1280 7),
    (EarlyJoinBridgePairReceipts.route1280 8),
    (EarlyJoinBridgePairReceipts.route1280 9),
    (EarlyJoinBridgePairReceipts.route1280 10),
    (EarlyJoinBridgePairReceipts.route1280 11),
    (EarlyJoinBridgePairReceipts.route1280 12),
    (EarlyJoinBridgePairReceipts.route1280 13),
    (EarlyJoinBridgePairReceipts.route1280 14),
    (EarlyJoinBridgePairReceipts.route1280 15),
    (EarlyJoinBridgePairReceipts.route1280 16),
    (EarlyJoinBridgePairReceipts.route1280 17),
    (EarlyJoinBridgePairReceipts.route1280 18),
    (EarlyJoinBridgePairReceipts.route1280 19),
    (EarlyJoinBridgePairReceipts.route1300 0),
    (EarlyJoinBridgePairReceipts.route1300 1),
    (EarlyJoinBridgePairReceipts.route1300 2),
    (EarlyJoinBridgePairReceipts.route1300 3),
    trivial⟩)
theorem case28: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes103
private theorem allAxes139:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route1260 9),
    (EarlyJoinBridgePairReceipts.route1260 10),
    (EarlyJoinBridgePairReceipts.route1260 11),
    (EarlyJoinBridgePairReceipts.route1260 12),
    (EarlyJoinBridgePairReceipts.route1260 13),
    (EarlyJoinBridgePairReceipts.route1260 14),
    (EarlyJoinBridgePairReceipts.route1260 15),
    (EarlyJoinBridgePairReceipts.route1260 16),
    (EarlyJoinBridgePairReceipts.route1260 17),
    (EarlyJoinBridgePairReceipts.route1260 18),
    (EarlyJoinBridgePairReceipts.route1260 19),
    (EarlyJoinBridgePairReceipts.route1280 0),
    (EarlyJoinBridgePairReceipts.route1280 1),
    (EarlyJoinBridgePairReceipts.route1280 2),
    (EarlyJoinBridgePairReceipts.route1280 3),
    (EarlyJoinBridgePairReceipts.route1280 4),
    (EarlyJoinBridgePairReceipts.route1280 5),
    (EarlyJoinBridgePairReceipts.route1280 6),
    trivial⟩)
theorem case29: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes139
end Research6969.EarlyJoinBridgeHardFit2At020
end Z6969Source2668

-- Source: Research6969.PairReceipts061
section Z6969Source2669
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1220 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1220 : EarlyJoinBridgeStockPairs.checked rows1220 = true := by decide +kernel
theorem route1220 (i : Fin 20) : (rows1220.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1220 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2669

-- Source: Research6969.PairReceipts062
section Z6969Source2670
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1240 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1240 : EarlyJoinBridgeStockPairs.checked rows1240 = true := by decide +kernel
theorem route1240 (i : Fin 20) : (rows1240.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1240 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2670

-- Source: Research6969.PairReceipts067
section Z6969Source2671
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1340 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,1,markedWhole⟩,
  ⟨⟨28,32,9,3,24,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,23,some 23,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1340 : EarlyJoinBridgeStockPairs.checked rows1340 = true := by decide +kernel
theorem route1340 (i : Fin 20) : (rows1340.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1340 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2671
