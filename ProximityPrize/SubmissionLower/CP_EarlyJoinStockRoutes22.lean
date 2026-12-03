import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes21
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit1At190
section Z6969Source2648
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At190
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route920 18)
theorem case190: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route920 17)
theorem case191: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route920 16)
theorem case192: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,15,some 15⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route920 15)
theorem case193: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,16,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route920 14)
theorem case194: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,17,some 17⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route920 13)
theorem case195: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,18,some 18⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route920 12)
theorem case196: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,19,some 19⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route920 11)
theorem case197: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,20,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route920 10)
theorem case198: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,21,some 21⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route920 9)
theorem case199: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,22,some 22⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit1At190
end Z6969Source2648

-- Source: Research6969.PairReceipts047
section Z6969Source2649
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows940 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,721,12,1,49,some 64,0,none,128659,[EarlyJoinMeasuredChoices.test5,EarlyJoinMeasuredChoices.test6],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,41,some 48,0,none,128659,[EarlyJoinMeasuredChoices.test3,EarlyJoinMeasuredChoices.test4],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,33,some 40,0,none,128659,[EarlyJoinMeasuredChoices.test1,EarlyJoinMeasuredChoices.test2],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,29,some 32,0,none,128659,[EarlyJoinMeasuredChoices.test0],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,25,some 28,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,21,some 24,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,17,some 20,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,13,some 16,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,9,some 12,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,4,some 8,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,2,some 3,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,1,some 1,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,1,0,some 0,0,none,128659,[],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,721,12,2,49,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,0,⟨(.node 8040722489174878),.whole,.impossible,291368⟩⟩,
  ⟨⟨64,721,12,2,41,some 48,0,none,291368,[EarlyJoinMeasuredChoices.test124,EarlyJoinMeasuredChoices.test125],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,0,⟨(.node 8079402342570558),.whole,.impossible,302619⟩⟩]
private theorem paid940 : EarlyJoinStockPairs.checked rows940 = true := by decide +kernel
theorem route940 (i : Fin 20) : (rows940.get i).Done :=
  EarlyJoinStockPairs.doneAt paid940 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2649

-- Source: Research6969.EarlyJoinHardFit1At200
section Z6969Source2650
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At200
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route920 8)
theorem case200: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route920 7)
theorem case201: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,25,some 26⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route920 6)
theorem case202: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route920 5)
theorem case203: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,29,some 30⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route920 4)
theorem case204: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route920 3)
theorem case205: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route920 2)
theorem case206: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,37,some 38⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route920 1)
theorem case207: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,39,some 40⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route940 12)
theorem case208: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,0,some 0⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route940 11)
theorem case209: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,1,some 1⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit1At200
end Z6969Source2650

-- Source: Research6969.EarlyJoinHardFit1At210
section Z6969Source2651
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At210
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route940 10)
theorem case210: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,2,some 3⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route940 9)
theorem case211: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route940 8)
theorem case212: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route940 7)
theorem case213: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route940 6)
theorem case214: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route940 5)
theorem case215: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route940 4)
theorem case216: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route940 3)
theorem case217: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route940 2)
theorem case218: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route940 1)
theorem case219: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit1At210
end Z6969Source2651

-- Source: Research6969.PairReceipts048
section Z6969Source2652
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows960 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,721,12,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166,EarlyJoinMeasuredChoices.test167],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25,EarlyJoinMeasuredChoices.test26],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,17,some 20,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,13,some 16,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,9,some 12,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,4,some 8,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,2,some 3,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨64,721,12,2,1,some 1,0,none,257319,[],[]⟩,0,⟨.surface,.whole,.surface,0⟩⟩,
  ⟨⟨64,721,12,2,0,some 0,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩]
private theorem paid960 : EarlyJoinStockPairs.checked rows960 = true := by decide +kernel
theorem route960 (i : Fin 20) : (rows960.get i).Done :=
  EarlyJoinStockPairs.doneAt paid960 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2652

-- Source: Research6969.EarlyJoinHardFit1At220
section Z6969Source2653
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At220
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route940 0)
theorem case220: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,1,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route960 8)
theorem case221: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,0,some 0⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route960 7)
theorem case222: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,1,some 1⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route960 6)
theorem case223: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,2,some 3⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route960 5)
theorem case224: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route960 4)
theorem case225: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route960 3)
theorem case226: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route960 2)
theorem case227: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route960 1)
theorem case228: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route940 19)
private def leaf10 := (EarlyJoinPairReceipts.route960 0)
private def weight11 := EarlyJoinPairRoute.weight 302619 leaf9 leaf10
theorem case229: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight11
end Research6969.EarlyJoinHardFit1At220
end Z6969Source2653

-- Source: Research6969.EarlyJoinHardFit1At230
section Z6969Source2654
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At230
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route940 18)
theorem case230: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route940 17)
theorem case231: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route940 16)
theorem case232: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,37,some 40⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route940 14)
private def leaf4 := (EarlyJoinPairReceipts.route940 15)
private def weight5 := EarlyJoinPairRoute.weight 291368 leaf3 leaf4
theorem case233: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,41,some 48⟩:=EarlyJoinPairRoute.start _ weight5
private def leaf6 := (EarlyJoinPairReceipts.route940 13)
theorem case234: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨64,721,12,2,49,some 52⟩:=EarlyJoinPairRoute.start _ leaf6
end Research6969.EarlyJoinHardFit1At230
end Z6969Source2654

-- Source: Research6969.EarlyJoinHardComplete1
section Z6969Source2655
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete1
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<7):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At000.case0
  · exact EarlyJoinHardFit1At000.case1
  · exact EarlyJoinHardFit1At000.case2
  · exact EarlyJoinHardFit1At000.case3
  · exact EarlyJoinHardFit1At000.case4
  · exact EarlyJoinHardFit1At000.case5
  · exact EarlyJoinHardFit1At000.case6
private theorem covered7_14 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:7≤j.val) (h:j.val<14):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At000.case7
  · exact EarlyJoinHardFit1At000.case8
  · exact EarlyJoinHardFit1At000.case9
  · exact EarlyJoinHardFit1At010.case10
  · exact EarlyJoinHardFit1At010.case11
  · exact EarlyJoinHardFit1At010.case12
  · exact EarlyJoinHardFit1At010.case13
private theorem covered0_14 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<14):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<7
  · exact covered0_7 j l low
  · exact covered7_14 j (by omega) h
private theorem covered14_21 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:14≤j.val) (h:j.val<21):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At010.case14
  · exact EarlyJoinHardFit1At010.case15
  · exact EarlyJoinHardFit1At010.case16
  · exact EarlyJoinHardFit1At010.case17
  · exact EarlyJoinHardFit1At010.case18
  · exact EarlyJoinHardFit1At010.case19
  · exact EarlyJoinHardFit1At020.case20
private theorem covered21_29 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:21≤j.val) (h:j.val<29):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At020.case21
  · exact EarlyJoinHardFit1At020.case22
  · exact EarlyJoinHardFit1At020.case23
  · exact EarlyJoinHardFit1At020.case24
  · exact EarlyJoinHardFit1At020.case25
  · exact EarlyJoinHardFit1At020.case26
  · exact EarlyJoinHardFit1At020.case27
  · exact EarlyJoinHardFit1At020.case28
private theorem covered14_29 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:14≤j.val) (h:j.val<29):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<21
  · exact covered14_21 j l low
  · exact covered21_29 j (by omega) h
private theorem covered0_29 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<29):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<14
  · exact covered0_14 j l low
  · exact covered14_29 j (by omega) h
private theorem covered29_36 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:29≤j.val) (h:j.val<36):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At020.case29
  · exact EarlyJoinHardFit1At030.case30
  · exact EarlyJoinHardFit1At030.case31
  · exact EarlyJoinHardFit1At030.case32
  · exact EarlyJoinHardFit1At030.case33
  · exact EarlyJoinHardFit1At030.case34
  · exact EarlyJoinHardFit1At030.case35
private theorem covered36_43 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:36≤j.val) (h:j.val<43):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At030.case36
  · exact EarlyJoinHardFit1At030.case37
  · exact EarlyJoinHardFit1At030.case38
  · exact EarlyJoinHardFit1At030.case39
  · exact EarlyJoinHardFit1At040.case40
  · exact EarlyJoinHardFit1At040.case41
  · exact EarlyJoinHardFit1At040.case42
private theorem covered29_43 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:29≤j.val) (h:j.val<43):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<36
  · exact covered29_36 j l low
  · exact covered36_43 j (by omega) h
private theorem covered43_50 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:43≤j.val) (h:j.val<50):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At040.case43
  · exact EarlyJoinHardFit1At040.case44
  · exact EarlyJoinHardFit1At040.case45
  · exact EarlyJoinHardFit1At040.case46
  · exact EarlyJoinHardFit1At040.case47
  · exact EarlyJoinHardFit1At040.case48
  · exact EarlyJoinHardFit1At040.case49
private theorem covered50_58 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:50≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At050.case50
  · exact EarlyJoinHardFit1At050.case51
  · exact EarlyJoinHardFit1At050.case52
  · exact EarlyJoinHardFit1At050.case53
  · exact EarlyJoinHardFit1At050.case54
  · exact EarlyJoinHardFit1At050.case55
  · exact EarlyJoinHardFit1At050.case56
  · exact EarlyJoinHardFit1At050.case57
private theorem covered43_58 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:43≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<50
  · exact covered43_50 j l low
  · exact covered50_58 j (by omega) h
private theorem covered29_58 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:29≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<43
  · exact covered29_43 j l low
  · exact covered43_58 j (by omega) h
private theorem covered0_58 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<58):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<29
  · exact covered0_29 j l low
  · exact covered29_58 j (by omega) h
private theorem covered58_65 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<65):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At050.case58
  · exact EarlyJoinHardFit1At050.case59
  · exact EarlyJoinHardFit1At060.case60
  · exact EarlyJoinHardFit1At060.case61
  · exact EarlyJoinHardFit1At060.case62
  · exact EarlyJoinHardFit1At060.case63
  · exact EarlyJoinHardFit1At060.case64
private theorem covered65_72 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:65≤j.val) (h:j.val<72):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At060.case65
  · exact EarlyJoinHardFit1At060.case66
  · exact EarlyJoinHardFit1At060.case67
  · exact EarlyJoinHardFit1At060.case68
  · exact EarlyJoinHardFit1At060.case69
  · exact EarlyJoinHardFit1At070.case70
  · exact EarlyJoinHardFit1At070.case71
private theorem covered58_72 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<72):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<65
  · exact covered58_65 j l low
  · exact covered65_72 j (by omega) h
private theorem covered72_79 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:72≤j.val) (h:j.val<79):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At070.case72
  · exact EarlyJoinHardFit1At070.case73
  · exact EarlyJoinHardFit1At070.case74
  · exact EarlyJoinHardFit1At070.case75
  · exact EarlyJoinHardFit1At070.case76
  · exact EarlyJoinHardFit1At070.case77
  · exact EarlyJoinHardFit1At070.case78
private theorem covered79_87 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:79≤j.val) (h:j.val<87):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At070.case79
  · exact EarlyJoinHardFit1At080.case80
  · exact EarlyJoinHardFit1At080.case81
  · exact EarlyJoinHardFit1At080.case82
  · exact EarlyJoinHardFit1At080.case83
  · exact EarlyJoinHardFit1At080.case84
  · exact EarlyJoinHardFit1At080.case85
  · exact EarlyJoinHardFit1At080.case86
private theorem covered72_87 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:72≤j.val) (h:j.val<87):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<79
  · exact covered72_79 j l low
  · exact covered79_87 j (by omega) h
private theorem covered58_87 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<87):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<72
  · exact covered58_72 j l low
  · exact covered72_87 j (by omega) h
private theorem covered87_94 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:87≤j.val) (h:j.val<94):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At080.case87
  · exact EarlyJoinHardFit1At080.case88
  · exact EarlyJoinHardFit1At080.case89
  · exact EarlyJoinHardFit1At090.case90
  · exact EarlyJoinHardFit1At090.case91
  · exact EarlyJoinHardFit1At090.case92
  · exact EarlyJoinHardFit1At090.case93
private theorem covered94_102 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:94≤j.val) (h:j.val<102):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At090.case94
  · exact EarlyJoinHardFit1At090.case95
  · exact EarlyJoinHardFit1At090.case96
  · exact EarlyJoinHardFit1At090.case97
  · exact EarlyJoinHardFit1At090.case98
  · exact EarlyJoinHardFit1At090.case99
  · exact EarlyJoinHardFit1At100.case100
  · exact EarlyJoinHardFit1At100.case101
private theorem covered87_102 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:87≤j.val) (h:j.val<102):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<94
  · exact covered87_94 j l low
  · exact covered94_102 j (by omega) h
private theorem covered102_109 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:102≤j.val) (h:j.val<109):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At100.case102
  · exact EarlyJoinHardFit1At100.case103
  · exact EarlyJoinHardFit1At100.case104
  · exact EarlyJoinHardFit1At100.case105
  · exact EarlyJoinHardFit1At100.case106
  · exact EarlyJoinHardFit1At100.case107
  · exact EarlyJoinHardFit1At100.case108
private theorem covered109_117 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:109≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At100.case109
  · exact EarlyJoinHardFit1At110.case110
  · exact EarlyJoinHardFit1At110.case111
  · exact EarlyJoinHardFit1At110.case112
  · exact EarlyJoinHardFit1At110.case113
  · exact EarlyJoinHardFit1At110.case114
  · exact EarlyJoinHardFit1At110.case115
  · exact EarlyJoinHardFit1At110.case116
private theorem covered102_117 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:102≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<109
  · exact covered102_109 j l low
  · exact covered109_117 j (by omega) h
private theorem covered87_117 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:87≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<102
  · exact covered87_102 j l low
  · exact covered102_117 j (by omega) h
private theorem covered58_117 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:58≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<87
  · exact covered58_87 j l low
  · exact covered87_117 j (by omega) h
private theorem covered0_117 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<117):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<58
  · exact covered0_58 j l low
  · exact covered58_117 j (by omega) h
private theorem covered117_124 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<124):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At110.case117
  · exact EarlyJoinHardFit1At110.case118
  · exact EarlyJoinHardFit1At110.case119
  · exact EarlyJoinHardFit1At120.case120
  · exact EarlyJoinHardFit1At120.case121
  · exact EarlyJoinHardFit1At120.case122
  · exact EarlyJoinHardFit1At120.case123
private theorem covered124_131 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:124≤j.val) (h:j.val<131):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At120.case124
  · exact EarlyJoinHardFit1At120.case125
  · exact EarlyJoinHardFit1At120.case126
  · exact EarlyJoinHardFit1At120.case127
  · exact EarlyJoinHardFit1At120.case128
  · exact EarlyJoinHardFit1At120.case129
  · exact EarlyJoinHardFit1At130.case130
private theorem covered117_131 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<131):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<124
  · exact covered117_124 j l low
  · exact covered124_131 j (by omega) h
private theorem covered131_138 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:131≤j.val) (h:j.val<138):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At130.case131
  · exact EarlyJoinHardFit1At130.case132
  · exact EarlyJoinHardFit1At130.case133
  · exact EarlyJoinHardFit1At130.case134
  · exact EarlyJoinHardFit1At130.case135
  · exact EarlyJoinHardFit1At130.case136
  · exact EarlyJoinHardFit1At130.case137
private theorem covered138_146 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:138≤j.val) (h:j.val<146):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At130.case138
  · exact EarlyJoinHardFit1At130.case139
  · exact EarlyJoinHardFit1At140.case140
  · exact EarlyJoinHardFit1At140.case141
  · exact EarlyJoinHardFit1At140.case142
  · exact EarlyJoinHardFit1At140.case143
  · exact EarlyJoinHardFit1At140.case144
  · exact EarlyJoinHardFit1At140.case145
private theorem covered131_146 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:131≤j.val) (h:j.val<146):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<138
  · exact covered131_138 j l low
  · exact covered138_146 j (by omega) h
private theorem covered117_146 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<146):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<131
  · exact covered117_131 j l low
  · exact covered131_146 j (by omega) h
private theorem covered146_153 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:146≤j.val) (h:j.val<153):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At140.case146
  · exact EarlyJoinHardFit1At140.case147
  · exact EarlyJoinHardFit1At140.case148
  · exact EarlyJoinHardFit1At140.case149
  · exact EarlyJoinHardFit1At150.case150
  · exact EarlyJoinHardFit1At150.case151
  · exact EarlyJoinHardFit1At150.case152
private theorem covered153_161 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:153≤j.val) (h:j.val<161):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At150.case153
  · exact EarlyJoinHardFit1At150.case154
  · exact EarlyJoinHardFit1At150.case155
  · exact EarlyJoinHardFit1At150.case156
  · exact EarlyJoinHardFit1At150.case157
  · exact EarlyJoinHardFit1At150.case158
  · exact EarlyJoinHardFit1At150.case159
  · exact EarlyJoinHardFit1At160.case160
private theorem covered146_161 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:146≤j.val) (h:j.val<161):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<153
  · exact covered146_153 j l low
  · exact covered153_161 j (by omega) h
private theorem covered161_168 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:161≤j.val) (h:j.val<168):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At160.case161
  · exact EarlyJoinHardFit1At160.case162
  · exact EarlyJoinHardFit1At160.case163
  · exact EarlyJoinHardFit1At160.case164
  · exact EarlyJoinHardFit1At160.case165
  · exact EarlyJoinHardFit1At160.case166
  · exact EarlyJoinHardFit1At160.case167
private theorem covered168_176 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:168≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At160.case168
  · exact EarlyJoinHardFit1At160.case169
  · exact EarlyJoinHardFit1At170.case170
  · exact EarlyJoinHardFit1At170.case171
  · exact EarlyJoinHardFit1At170.case172
  · exact EarlyJoinHardFit1At170.case173
  · exact EarlyJoinHardFit1At170.case174
  · exact EarlyJoinHardFit1At170.case175
private theorem covered161_176 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:161≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<168
  · exact covered161_168 j l low
  · exact covered168_176 j (by omega) h
private theorem covered146_176 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:146≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<161
  · exact covered146_161 j l low
  · exact covered161_176 j (by omega) h
private theorem covered117_176 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<176):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<146
  · exact covered117_146 j l low
  · exact covered146_176 j (by omega) h
private theorem covered176_183 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<183):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At170.case176
  · exact EarlyJoinHardFit1At170.case177
  · exact EarlyJoinHardFit1At170.case178
  · exact EarlyJoinHardFit1At170.case179
  · exact EarlyJoinHardFit1At180.case180
  · exact EarlyJoinHardFit1At180.case181
  · exact EarlyJoinHardFit1At180.case182
private theorem covered183_190 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:183≤j.val) (h:j.val<190):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At180.case183
  · exact EarlyJoinHardFit1At180.case184
  · exact EarlyJoinHardFit1At180.case185
  · exact EarlyJoinHardFit1At180.case186
  · exact EarlyJoinHardFit1At180.case187
  · exact EarlyJoinHardFit1At180.case188
  · exact EarlyJoinHardFit1At180.case189
private theorem covered176_190 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<190):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<183
  · exact covered176_183 j l low
  · exact covered183_190 j (by omega) h
private theorem covered190_197 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:190≤j.val) (h:j.val<197):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At190.case190
  · exact EarlyJoinHardFit1At190.case191
  · exact EarlyJoinHardFit1At190.case192
  · exact EarlyJoinHardFit1At190.case193
  · exact EarlyJoinHardFit1At190.case194
  · exact EarlyJoinHardFit1At190.case195
  · exact EarlyJoinHardFit1At190.case196
private theorem covered197_205 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:197≤j.val) (h:j.val<205):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At190.case197
  · exact EarlyJoinHardFit1At190.case198
  · exact EarlyJoinHardFit1At190.case199
  · exact EarlyJoinHardFit1At200.case200
  · exact EarlyJoinHardFit1At200.case201
  · exact EarlyJoinHardFit1At200.case202
  · exact EarlyJoinHardFit1At200.case203
  · exact EarlyJoinHardFit1At200.case204
private theorem covered190_205 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:190≤j.val) (h:j.val<205):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<197
  · exact covered190_197 j l low
  · exact covered197_205 j (by omega) h
private theorem covered176_205 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<205):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<190
  · exact covered176_190 j l low
  · exact covered190_205 j (by omega) h
private theorem covered205_212 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:205≤j.val) (h:j.val<212):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At200.case205
  · exact EarlyJoinHardFit1At200.case206
  · exact EarlyJoinHardFit1At200.case207
  · exact EarlyJoinHardFit1At200.case208
  · exact EarlyJoinHardFit1At200.case209
  · exact EarlyJoinHardFit1At210.case210
  · exact EarlyJoinHardFit1At210.case211
private theorem covered212_220 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:212≤j.val) (h:j.val<220):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At210.case212
  · exact EarlyJoinHardFit1At210.case213
  · exact EarlyJoinHardFit1At210.case214
  · exact EarlyJoinHardFit1At210.case215
  · exact EarlyJoinHardFit1At210.case216
  · exact EarlyJoinHardFit1At210.case217
  · exact EarlyJoinHardFit1At210.case218
  · exact EarlyJoinHardFit1At210.case219
private theorem covered205_220 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:205≤j.val) (h:j.val<220):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<212
  · exact covered205_212 j l low
  · exact covered212_220 j (by omega) h
private theorem covered220_227 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:220≤j.val) (h:j.val<227):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At220.case220
  · exact EarlyJoinHardFit1At220.case221
  · exact EarlyJoinHardFit1At220.case222
  · exact EarlyJoinHardFit1At220.case223
  · exact EarlyJoinHardFit1At220.case224
  · exact EarlyJoinHardFit1At220.case225
  · exact EarlyJoinHardFit1At220.case226
private theorem covered227_235 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:227≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit1At220.case227
  · exact EarlyJoinHardFit1At220.case228
  · exact EarlyJoinHardFit1At220.case229
  · exact EarlyJoinHardFit1At230.case230
  · exact EarlyJoinHardFit1At230.case231
  · exact EarlyJoinHardFit1At230.case232
  · exact EarlyJoinHardFit1At230.case233
  · exact EarlyJoinHardFit1At230.case234
private theorem covered220_235 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:220≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<227
  · exact covered220_227 j l low
  · exact covered227_235 j (by omega) h
private theorem covered205_235 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:205≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<220
  · exact covered205_220 j l low
  · exact covered220_235 j (by omega) h
private theorem covered176_235 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:176≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<205
  · exact covered176_205 j l low
  · exact covered205_235 j (by omega) h
private theorem covered117_235 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:117≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<176
  · exact covered117_176 j l low
  · exact covered176_235 j (by omega) h
private theorem covered0_235 (j:Fin EarlyJoinHighPendingSeed1.regions.size) (l:0≤j.val) (h:j.val<235):Done (0:Fin 18) (EarlyJoinHighPendingSeed1.atIndex j):=by
  by_cases low:j.val<117
  · exact covered0_117 j l low
  · exact covered117_235 j (by omega) h
theorem required:EarlyJoinHighPendingSeed1.Required:=fun j=>covered0_235 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete1
end Z6969Source2655

-- Source: Research6969.PairReceipts055
section Z6969Source2656
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1100 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,13,some 16,0,none,257319,[],[]⟩,15,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,16,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257319,[],[]⟩,16,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨64,581,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨64,581,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,17,surfaceIntersection⟩,
  ⟨⟨64,581,12,2,17,some 20,0,none,257319,[],[]⟩,17,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨23,24,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,1,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩]
private theorem paid1100 : EarlyJoinStockPairs.checked rows1100 = true := by decide +kernel
theorem route1100 (i : Fin 20) : (rows1100.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1100 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2656

-- Source: Research6969.PairReceipts056
section Z6969Source2657
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1120 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,17,some 20,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,13,some 16,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,9,some 12,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,2,4,some 8,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,1,markedWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid1120 : EarlyJoinStockPairs.checked rows1120 = true := by decide +kernel
theorem route1120 (i : Fin 20) : (rows1120.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1120 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2657

-- Source: Research6969.PairReceipts059
section Z6969Source2658
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1180 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,0,some 0,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,1,some 1,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,2,some 2,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,3,some 3,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,4,some 4,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,5,some 5,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,6,some 6,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,7,some 7,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,8,some 8,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,9,some 9,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,10,some 10,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,11,some 11,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,12,some 12,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,13,some 13,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,14,some 14,14,some 14,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,13,some 13,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨23,24,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,1,markedWhole⟩]
private theorem paid1180 : EarlyJoinStockPairs.checked rows1180 = true := by decide +kernel
theorem route1180 (i : Fin 20) : (rows1180.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1180 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2658

-- Source: Research6969.EarlyJoinHardFit2At000
section Z6969Source2659
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1120 5)
theorem case0: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1120 4)
theorem case1: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1120 3)
theorem case2: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1120 2)
theorem case3: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1120 1)
theorem case4: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1100 19)
private def leaf6 := (EarlyJoinPairReceipts.route1120 0)
private def weight7 := EarlyJoinPairRoute.weight 302619 leaf5 leaf6
theorem case5: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight7
private def leaf8 := (EarlyJoinPairReceipts.route1100 18)
theorem case6: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1180 18)
theorem case7: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route1180 17)
theorem case8: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route1180 16)
theorem case9: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit2At000
end Z6969Source2659
