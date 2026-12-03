import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes26
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit8At040
section Z6969Source3032
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit8At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5120 0)
private def leaf1 := (EarlyJoinBridgePairReceipts.route5120 1)
private def weight2 := EarlyJoinBridgePairRoute.weight 300800 leaf0 leaf1
theorem case40: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5100 19)
theorem case41: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5100 18)
theorem case42: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5100 17)
theorem case43: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5100 16)
theorem case44: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,45,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5100 14)
private def leaf8 := (EarlyJoinBridgePairReceipts.route5100 15)
private def weight9 := EarlyJoinBridgePairRoute.weight 288365 leaf7 leaf8
theorem case45: EarlyJoinBridgeNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,49,some 52⟩:=EarlyJoinBridgePairRoute.start _ weight9
end Research6969.EarlyJoinBridgeHardFit8At040
end Z6969Source3032

-- Source: Research6969.EarlyJoinBridgeHardComplete8
section Z6969Source3033
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete8
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_5 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<5):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At000.case0
  · exact EarlyJoinBridgeHardFit8At000.case1
  · exact EarlyJoinBridgeHardFit8At000.case2
  · exact EarlyJoinBridgeHardFit8At000.case3
  · exact EarlyJoinBridgeHardFit8At000.case4
private theorem covered5_11 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:5≤j.val) (h:j.val<11):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At000.case5
  · exact EarlyJoinBridgeHardFit8At000.case6
  · exact EarlyJoinBridgeHardFit8At000.case7
  · exact EarlyJoinBridgeHardFit8At000.case8
  · exact EarlyJoinBridgeHardFit8At000.case9
  · exact EarlyJoinBridgeHardFit8At010.case10
private theorem covered0_11 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<11):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<5
  · exact covered0_5 j l low
  · exact covered5_11 j (by omega) h
private theorem covered11_17 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:11≤j.val) (h:j.val<17):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At010.case11
  · exact EarlyJoinBridgeHardFit8At010.case12
  · exact EarlyJoinBridgeHardFit8At010.case13
  · exact EarlyJoinBridgeHardFit8At010.case14
  · exact EarlyJoinBridgeHardFit8At010.case15
  · exact EarlyJoinBridgeHardFit8At010.case16
private theorem covered17_23 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:17≤j.val) (h:j.val<23):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At010.case17
  · exact EarlyJoinBridgeHardFit8At010.case18
  · exact EarlyJoinBridgeHardFit8At010.case19
  · exact EarlyJoinBridgeHardFit8At020.case20
  · exact EarlyJoinBridgeHardFit8At020.case21
  · exact EarlyJoinBridgeHardFit8At020.case22
private theorem covered11_23 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:11≤j.val) (h:j.val<23):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<17
  · exact covered11_17 j l low
  · exact covered17_23 j (by omega) h
private theorem covered0_23 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<23):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<11
  · exact covered0_11 j l low
  · exact covered11_23 j (by omega) h
private theorem covered23_28 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:23≤j.val) (h:j.val<28):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At020.case23
  · exact EarlyJoinBridgeHardFit8At020.case24
  · exact EarlyJoinBridgeHardFit8At020.case25
  · exact EarlyJoinBridgeHardFit8At020.case26
  · exact EarlyJoinBridgeHardFit8At020.case27
private theorem covered28_34 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:28≤j.val) (h:j.val<34):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At020.case28
  · exact EarlyJoinBridgeHardFit8At020.case29
  · exact EarlyJoinBridgeHardFit8At030.case30
  · exact EarlyJoinBridgeHardFit8At030.case31
  · exact EarlyJoinBridgeHardFit8At030.case32
  · exact EarlyJoinBridgeHardFit8At030.case33
private theorem covered23_34 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:23≤j.val) (h:j.val<34):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<28
  · exact covered23_28 j l low
  · exact covered28_34 j (by omega) h
private theorem covered34_40 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:34≤j.val) (h:j.val<40):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At030.case34
  · exact EarlyJoinBridgeHardFit8At030.case35
  · exact EarlyJoinBridgeHardFit8At030.case36
  · exact EarlyJoinBridgeHardFit8At030.case37
  · exact EarlyJoinBridgeHardFit8At030.case38
  · exact EarlyJoinBridgeHardFit8At030.case39
private theorem covered40_46 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:40≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit8At040.case40
  · exact EarlyJoinBridgeHardFit8At040.case41
  · exact EarlyJoinBridgeHardFit8At040.case42
  · exact EarlyJoinBridgeHardFit8At040.case43
  · exact EarlyJoinBridgeHardFit8At040.case44
  · exact EarlyJoinBridgeHardFit8At040.case45
private theorem covered34_46 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:34≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<40
  · exact covered34_40 j l low
  · exact covered40_46 j (by omega) h
private theorem covered23_46 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:23≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<34
  · exact covered23_34 j l low
  · exact covered34_46 j (by omega) h
private theorem covered0_46 (j:Fin EarlyJoinBridgeHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinBridgeHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<23
  · exact covered0_23 j l low
  · exact covered23_46 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed8.Required:=fun j=>covered0_46 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete8
end Z6969Source3033

-- Source: Research6969.EarlyJoinBridgeHardFit9At000
section Z6969Source3034
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit9At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5120 12)
theorem case0: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5120 11)
theorem case1: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5120 10)
theorem case2: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5120 9)
theorem case3: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5120 8)
theorem case4: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5120 17)
theorem case5: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5120 16)
theorem case6: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5120 15)
theorem case7: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5120 14)
theorem case8: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5120 13)
theorem case9: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit9At000
end Z6969Source3034

-- Source: Research6969.PairReceipts257
section Z6969Source3035
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5140 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,8,⟨(.node 8040638179238854),.intersection,.impossible,291326⟩⟩,
  ⟨⟨64,654,12,2,41,some 48,0,none,291326,[EarlyJoinBridgeMeasuredChoices.test124,EarlyJoinBridgeMeasuredChoices.test125],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,8,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩]
private theorem paid5140 : EarlyJoinBridgeStockPairs.checked rows5140 = true := by decide +kernel
theorem route5140 (i : Fin 20) : (rows5140.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5140 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3035

-- Source: Research6969.EarlyJoinBridgeHardFit9At010
section Z6969Source3036
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit9At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5140 3)
theorem case10: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5140 2)
theorem case11: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5140 1)
theorem case12: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5140 0)
theorem case13: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5120 19)
theorem case14: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5120 18)
theorem case15: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5140 9)
theorem case16: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5140 8)
theorem case17: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5140 7)
theorem case18: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5140 6)
theorem case19: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit9At010
end Z6969Source3036

-- Source: Research6969.EarlyJoinBridgeHardFit9At020
section Z6969Source3037
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit9At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5140 5)
theorem case20: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5140 4)
theorem case21: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5140 12)
theorem case22: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5140 11)
theorem case23: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route5140 10)
theorem case24: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route5160 4)
theorem case25: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5160 3)
theorem case26: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route5160 2)
theorem case27: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route5160 1)
theorem case28: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route5140 19)
private def leaf10 := (EarlyJoinBridgePairReceipts.route5160 0)
private def weight11 := EarlyJoinBridgePairRoute.weight 302577 leaf9 leaf10
theorem case29: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight11
end Research6969.EarlyJoinBridgeHardFit9At020
end Z6969Source3037

-- Source: Research6969.EarlyJoinBridgeHardFit9At030
section Z6969Source3038
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit9At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route5140 18)
theorem case30: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route5140 17)
theorem case31: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route5140 16)
theorem case32: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route5140 14)
private def leaf4 := (EarlyJoinBridgePairReceipts.route5140 15)
private def weight5 := EarlyJoinBridgePairRoute.weight 291326 leaf3 leaf4
theorem case33: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route5140 13)
theorem case34: EarlyJoinBridgeNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,49,some 52⟩:=EarlyJoinBridgePairRoute.start _ leaf6
end Research6969.EarlyJoinBridgeHardFit9At030
end Z6969Source3038

-- Source: Research6969.EarlyJoinBridgeHardComplete9
section Z6969Source3039
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete9
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_8 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:0≤j.val) (h:j.val<8):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At000.case0
  · exact EarlyJoinBridgeHardFit9At000.case1
  · exact EarlyJoinBridgeHardFit9At000.case2
  · exact EarlyJoinBridgeHardFit9At000.case3
  · exact EarlyJoinBridgeHardFit9At000.case4
  · exact EarlyJoinBridgeHardFit9At000.case5
  · exact EarlyJoinBridgeHardFit9At000.case6
  · exact EarlyJoinBridgeHardFit9At000.case7
private theorem covered8_12 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:8≤j.val) (h:j.val<12):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At000.case8
  · exact EarlyJoinBridgeHardFit9At000.case9
  · exact EarlyJoinBridgeHardFit9At010.case10
  · exact EarlyJoinBridgeHardFit9At010.case11
private theorem covered12_17 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:12≤j.val) (h:j.val<17):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At010.case12
  · exact EarlyJoinBridgeHardFit9At010.case13
  · exact EarlyJoinBridgeHardFit9At010.case14
  · exact EarlyJoinBridgeHardFit9At010.case15
  · exact EarlyJoinBridgeHardFit9At010.case16
private theorem covered8_17 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:8≤j.val) (h:j.val<17):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<12
  · exact covered8_12 j l low
  · exact covered12_17 j (by omega) h
private theorem covered0_17 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:0≤j.val) (h:j.val<17):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<8
  · exact covered0_8 j l low
  · exact covered8_17 j (by omega) h
private theorem covered17_21 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:17≤j.val) (h:j.val<21):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At010.case17
  · exact EarlyJoinBridgeHardFit9At010.case18
  · exact EarlyJoinBridgeHardFit9At010.case19
  · exact EarlyJoinBridgeHardFit9At020.case20
private theorem covered21_26 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:21≤j.val) (h:j.val<26):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At020.case21
  · exact EarlyJoinBridgeHardFit9At020.case22
  · exact EarlyJoinBridgeHardFit9At020.case23
  · exact EarlyJoinBridgeHardFit9At020.case24
  · exact EarlyJoinBridgeHardFit9At020.case25
private theorem covered17_26 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:17≤j.val) (h:j.val<26):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<21
  · exact covered17_21 j l low
  · exact covered21_26 j (by omega) h
private theorem covered26_30 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:26≤j.val) (h:j.val<30):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At020.case26
  · exact EarlyJoinBridgeHardFit9At020.case27
  · exact EarlyJoinBridgeHardFit9At020.case28
  · exact EarlyJoinBridgeHardFit9At020.case29
private theorem covered30_35 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:30≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit9At030.case30
  · exact EarlyJoinBridgeHardFit9At030.case31
  · exact EarlyJoinBridgeHardFit9At030.case32
  · exact EarlyJoinBridgeHardFit9At030.case33
  · exact EarlyJoinBridgeHardFit9At030.case34
private theorem covered26_35 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:26≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<30
  · exact covered26_30 j l low
  · exact covered30_35 j (by omega) h
private theorem covered17_35 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:17≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<26
  · exact covered17_26 j l low
  · exact covered26_35 j (by omega) h
private theorem covered0_35 (j:Fin EarlyJoinBridgeHighPendingSeed9.regions.size) (l:0≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinBridgeHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<17
  · exact covered0_17 j l low
  · exact covered17_35 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed9.Required:=fun j=>covered0_35 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete9
end Z6969Source3039

-- Source: Research6969.EarlyJoinBridgeHardFit10At000
section Z6969Source3040
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit10At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route960 13)
theorem case0: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route960 12)
theorem case1: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route960 11)
theorem case2: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route960 10)
theorem case3: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route960 9)
theorem case4: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route960 18)
theorem case5: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route960 17)
theorem case6: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route960 16)
theorem case7: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route960 15)
theorem case8: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route960 14)
theorem case9: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit10At000
end Z6969Source3040

-- Source: Research6969.PairReceipts049
section Z6969Source3041
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows980 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,9,⟨(.node 8036199416471540),.intersection,.impossible,278061⟩⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,278061,[EarlyJoinBridgeMeasuredChoices.test104],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨64,650,12,2,49,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,17,some 20,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,13,some 16,0,none,257277,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,9,some 12,0,none,257277,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩]
private theorem paid980 : EarlyJoinBridgeStockPairs.checked rows980 = true := by decide +kernel
theorem route980 (i : Fin 20) : (rows980.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid980 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3041

-- Source: Research6969.EarlyJoinBridgeHardFit10At010
section Z6969Source3042
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit10At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route980 3)
theorem case10: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route980 2)
theorem case11: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route980 1)
theorem case12: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route980 0)
theorem case13: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route960 19)
theorem case14: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route980 10)
theorem case15: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route980 9)
theorem case16: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route980 8)
theorem case17: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route980 7)
theorem case18: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route980 6)
theorem case19: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit10At010
end Z6969Source3042

-- Source: Research6969.EarlyJoinBridgeHardFit10At020
section Z6969Source3043
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit10At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route980 4)
private def leaf1 := (EarlyJoinBridgePairReceipts.route980 5)
private def weight2 := EarlyJoinBridgePairRoute.weight 278061 leaf0 leaf1
theorem case20: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route980 19)
theorem case21: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route980 18)
theorem case22: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route980 17)
theorem case23: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route980 16)
theorem case24: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route980 15)
theorem case25: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route980 14)
theorem case26: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route980 13)
theorem case27: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route980 12)
theorem case28: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route980 11)
theorem case29: EarlyJoinBridgeNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ leaf11
end Research6969.EarlyJoinBridgeHardFit10At020
end Z6969Source3043

-- Source: Research6969.EarlyJoinBridgeHardComplete10
section Z6969Source3044
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete10
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:0≤j.val) (h:j.val<7):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit10At000.case0
  · exact EarlyJoinBridgeHardFit10At000.case1
  · exact EarlyJoinBridgeHardFit10At000.case2
  · exact EarlyJoinBridgeHardFit10At000.case3
  · exact EarlyJoinBridgeHardFit10At000.case4
  · exact EarlyJoinBridgeHardFit10At000.case5
  · exact EarlyJoinBridgeHardFit10At000.case6
private theorem covered7_15 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:7≤j.val) (h:j.val<15):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit10At000.case7
  · exact EarlyJoinBridgeHardFit10At000.case8
  · exact EarlyJoinBridgeHardFit10At000.case9
  · exact EarlyJoinBridgeHardFit10At010.case10
  · exact EarlyJoinBridgeHardFit10At010.case11
  · exact EarlyJoinBridgeHardFit10At010.case12
  · exact EarlyJoinBridgeHardFit10At010.case13
  · exact EarlyJoinBridgeHardFit10At010.case14
private theorem covered0_15 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:0≤j.val) (h:j.val<15):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  by_cases low:j.val<7
  · exact covered0_7 j l low
  · exact covered7_15 j (by omega) h
private theorem covered15_22 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:15≤j.val) (h:j.val<22):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit10At010.case15
  · exact EarlyJoinBridgeHardFit10At010.case16
  · exact EarlyJoinBridgeHardFit10At010.case17
  · exact EarlyJoinBridgeHardFit10At010.case18
  · exact EarlyJoinBridgeHardFit10At010.case19
  · exact EarlyJoinBridgeHardFit10At020.case20
  · exact EarlyJoinBridgeHardFit10At020.case21
private theorem covered22_30 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:22≤j.val) (h:j.val<30):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit10At020.case22
  · exact EarlyJoinBridgeHardFit10At020.case23
  · exact EarlyJoinBridgeHardFit10At020.case24
  · exact EarlyJoinBridgeHardFit10At020.case25
  · exact EarlyJoinBridgeHardFit10At020.case26
  · exact EarlyJoinBridgeHardFit10At020.case27
  · exact EarlyJoinBridgeHardFit10At020.case28
  · exact EarlyJoinBridgeHardFit10At020.case29
private theorem covered15_30 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:15≤j.val) (h:j.val<30):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  by_cases low:j.val<22
  · exact covered15_22 j l low
  · exact covered22_30 j (by omega) h
private theorem covered0_30 (j:Fin EarlyJoinBridgeHighPendingSeed10.regions.size) (l:0≤j.val) (h:j.val<30):Done (9:Fin 18) (EarlyJoinBridgeHighPendingSeed10.atIndex j):=by
  by_cases low:j.val<15
  · exact covered0_15 j l low
  · exact covered15_30 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed10.Required:=fun j=>covered0_30 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete10
end Z6969Source3044

-- Source: Research6969.PairReceipts050
section Z6969Source3045
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1000 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,49,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,10,surfaceIntersection⟩]
private theorem paid1000 : EarlyJoinBridgeStockPairs.checked rows1000 = true := by decide +kernel
theorem route1000 (i : Fin 20) : (rows1000.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1000 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3045

-- Source: Research6969.EarlyJoinBridgeHardFit11At000
section Z6969Source3046
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit11At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1000 3)
theorem case0: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1000 2)
theorem case1: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1000 1)
theorem case2: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1000 0)
theorem case3: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1000 7)
theorem case4: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1000 6)
theorem case5: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1000 5)
theorem case6: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1000 4)
theorem case7: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1000 11)
theorem case8: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1000 10)
theorem case9: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit11At000
end Z6969Source3046

-- Source: Research6969.PairReceipts051
section Z6969Source3047
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1020 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257277,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,9,some 12,0,none,257277,[],[]⟩,10,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,11,surfaceIntersection⟩]
private theorem paid1020 : EarlyJoinBridgeStockPairs.checked rows1020 = true := by decide +kernel
theorem route1020 (i : Fin 20) : (rows1020.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1020 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3047

-- Source: Research6969.EarlyJoinBridgeHardFit11At010
section Z6969Source3048
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit11At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1000 9)
theorem case10: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1000 8)
theorem case11: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1000 16)
theorem case12: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1000 15)
theorem case13: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1000 14)
theorem case14: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1000 13)
theorem case15: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1000 12)
theorem case16: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1020 5)
theorem case17: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1020 4)
theorem case18: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1020 3)
theorem case19: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit11At010
end Z6969Source3048

-- Source: Research6969.EarlyJoinBridgeHardFit11At020
section Z6969Source3049
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit11At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1020 2)
theorem case20: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1020 1)
theorem case21: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1020 0)
theorem case22: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1000 19)
theorem case23: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1000 18)
theorem case24: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1000 17)
theorem case25: EarlyJoinBridgeNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ leaf5
end Research6969.EarlyJoinBridgeHardFit11At020
end Z6969Source3049

-- Source: Research6969.EarlyJoinBridgeHardComplete11
section Z6969Source3050
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete11
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:0≤j.val) (h:j.val<6):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit11At000.case0
  · exact EarlyJoinBridgeHardFit11At000.case1
  · exact EarlyJoinBridgeHardFit11At000.case2
  · exact EarlyJoinBridgeHardFit11At000.case3
  · exact EarlyJoinBridgeHardFit11At000.case4
  · exact EarlyJoinBridgeHardFit11At000.case5
private theorem covered6_13 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:6≤j.val) (h:j.val<13):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit11At000.case6
  · exact EarlyJoinBridgeHardFit11At000.case7
  · exact EarlyJoinBridgeHardFit11At000.case8
  · exact EarlyJoinBridgeHardFit11At000.case9
  · exact EarlyJoinBridgeHardFit11At010.case10
  · exact EarlyJoinBridgeHardFit11At010.case11
  · exact EarlyJoinBridgeHardFit11At010.case12
private theorem covered0_13 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:0≤j.val) (h:j.val<13):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_13 j (by omega) h
private theorem covered13_19 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:13≤j.val) (h:j.val<19):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit11At010.case13
  · exact EarlyJoinBridgeHardFit11At010.case14
  · exact EarlyJoinBridgeHardFit11At010.case15
  · exact EarlyJoinBridgeHardFit11At010.case16
  · exact EarlyJoinBridgeHardFit11At010.case17
  · exact EarlyJoinBridgeHardFit11At010.case18
private theorem covered19_26 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:19≤j.val) (h:j.val<26):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit11At010.case19
  · exact EarlyJoinBridgeHardFit11At020.case20
  · exact EarlyJoinBridgeHardFit11At020.case21
  · exact EarlyJoinBridgeHardFit11At020.case22
  · exact EarlyJoinBridgeHardFit11At020.case23
  · exact EarlyJoinBridgeHardFit11At020.case24
  · exact EarlyJoinBridgeHardFit11At020.case25
private theorem covered13_26 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:13≤j.val) (h:j.val<26):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  by_cases low:j.val<19
  · exact covered13_19 j l low
  · exact covered19_26 j (by omega) h
private theorem covered0_26 (j:Fin EarlyJoinBridgeHighPendingSeed11.regions.size) (l:0≤j.val) (h:j.val<26):Done (10:Fin 18) (EarlyJoinBridgeHighPendingSeed11.atIndex j):=by
  by_cases low:j.val<13
  · exact covered0_13 j l low
  · exact covered13_26 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed11.Required:=fun j=>covered0_26 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete11
end Z6969Source3050

-- Source: Research6969.EarlyJoinBridgeHardFit12At000
section Z6969Source3051
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit12At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1020 8)
theorem case0: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1020 7)
theorem case1: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1020 6)
theorem case2: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1020 11)
theorem case3: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1020 10)
theorem case4: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1020 9)
theorem case5: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1020 14)
theorem case6: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1020 13)
theorem case7: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1020 12)
theorem case8: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1020 19)
theorem case9: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit12At000
end Z6969Source3051

-- Source: Research6969.PairReceipts052
section Z6969Source3052
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1040 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,11,⟨(.node 8036199416471540),.intersection,.impossible,278061⟩⟩,
  ⟨⟨64,654,12,2,49,some 64,0,none,278061,[EarlyJoinBridgeMeasuredChoices.test104],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257277,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩]
private theorem paid1040 : EarlyJoinBridgeStockPairs.checked rows1040 = true := by decide +kernel
theorem route1040 (i : Fin 20) : (rows1040.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1040 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3052

-- Source: Research6969.EarlyJoinBridgeHardFit12At010
section Z6969Source3053
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit12At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1020 18)
theorem case10: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1020 17)
theorem case11: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1020 16)
theorem case12: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1020 15)
theorem case13: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1040 7)
theorem case14: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1040 6)
theorem case15: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1040 5)
theorem case16: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1040 4)
theorem case17: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1040 3)
theorem case18: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1040 2)
theorem case19: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit12At010
end Z6969Source3053

-- Source: Research6969.EarlyJoinBridgeHardFit12At020
section Z6969Source3054
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit12At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1040 0)
private def leaf1 := (EarlyJoinBridgePairReceipts.route1040 1)
private def weight2 := EarlyJoinBridgePairRoute.weight 278061 leaf0 leaf1
theorem case20: EarlyJoinBridgeNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ weight2
end Research6969.EarlyJoinBridgeHardFit12At020
end Z6969Source3054

-- Source: Research6969.EarlyJoinBridgeHardComplete12
section Z6969Source3055
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete12
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_5 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:0≤j.val) (h:j.val<5):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit12At000.case0
  · exact EarlyJoinBridgeHardFit12At000.case1
  · exact EarlyJoinBridgeHardFit12At000.case2
  · exact EarlyJoinBridgeHardFit12At000.case3
  · exact EarlyJoinBridgeHardFit12At000.case4
private theorem covered5_10 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:5≤j.val) (h:j.val<10):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit12At000.case5
  · exact EarlyJoinBridgeHardFit12At000.case6
  · exact EarlyJoinBridgeHardFit12At000.case7
  · exact EarlyJoinBridgeHardFit12At000.case8
  · exact EarlyJoinBridgeHardFit12At000.case9
private theorem covered0_10 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:0≤j.val) (h:j.val<10):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  by_cases low:j.val<5
  · exact covered0_5 j l low
  · exact covered5_10 j (by omega) h
private theorem covered10_15 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:10≤j.val) (h:j.val<15):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit12At010.case10
  · exact EarlyJoinBridgeHardFit12At010.case11
  · exact EarlyJoinBridgeHardFit12At010.case12
  · exact EarlyJoinBridgeHardFit12At010.case13
  · exact EarlyJoinBridgeHardFit12At010.case14
private theorem covered15_21 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:15≤j.val) (h:j.val<21):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit12At010.case15
  · exact EarlyJoinBridgeHardFit12At010.case16
  · exact EarlyJoinBridgeHardFit12At010.case17
  · exact EarlyJoinBridgeHardFit12At010.case18
  · exact EarlyJoinBridgeHardFit12At010.case19
  · exact EarlyJoinBridgeHardFit12At020.case20
private theorem covered10_21 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:10≤j.val) (h:j.val<21):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  by_cases low:j.val<15
  · exact covered10_15 j l low
  · exact covered15_21 j (by omega) h
private theorem covered0_21 (j:Fin EarlyJoinBridgeHighPendingSeed12.regions.size) (l:0≤j.val) (h:j.val<21):Done (11:Fin 18) (EarlyJoinBridgeHighPendingSeed12.atIndex j):=by
  by_cases low:j.val<10
  · exact covered0_10 j l low
  · exact covered10_21 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed12.Required:=fun j=>covered0_21 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete12
end Z6969Source3055
