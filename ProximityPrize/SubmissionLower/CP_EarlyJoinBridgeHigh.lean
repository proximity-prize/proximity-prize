import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes27
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeStockRoutes28
section Merged_CP_EarlyJoinBridgeStockRoutes28

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit13At000
section Z6969Source3056
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit13At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1040 10)
theorem case0: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1040 9)
theorem case1: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1040 8)
theorem case2: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1040 13)
theorem case3: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1040 12)
theorem case4: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1040 11)
theorem case5: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1040 16)
theorem case6: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1040 15)
theorem case7: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1040 14)
theorem case8: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1040 19)
theorem case9: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit13At000
end Z6969Source3056

-- Source: Research6969.PairReceipts053
section Z6969Source3057
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1060 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,591,12,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,17,some 20,0,none,257277,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,13,some 16,0,none,257277,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257277,[],[]⟩,13,surfaceIntersection⟩]
private theorem paid1060 : EarlyJoinBridgeStockPairs.checked rows1060 = true := by decide +kernel
theorem route1060 (i : Fin 20) : (rows1060.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1060 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3057

-- Source: Research6969.EarlyJoinBridgeHardFit13At010
section Z6969Source3058
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit13At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1040 18)
theorem case10: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1040 17)
theorem case11: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1060 6)
theorem case12: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1060 5)
theorem case13: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1060 4)
theorem case14: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1060 3)
theorem case15: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1060 2)
theorem case16: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1060 1)
theorem case17: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1060 0)
theorem case18: EarlyJoinBridgeNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf8
end Research6969.EarlyJoinBridgeHardFit13At010
end Z6969Source3058

-- Source: Research6969.EarlyJoinBridgeHardComplete13
section Z6969Source3059
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete13
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_4 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:0≤j.val) (h:j.val<4):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit13At000.case0
  · exact EarlyJoinBridgeHardFit13At000.case1
  · exact EarlyJoinBridgeHardFit13At000.case2
  · exact EarlyJoinBridgeHardFit13At000.case3
private theorem covered4_9 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:4≤j.val) (h:j.val<9):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit13At000.case4
  · exact EarlyJoinBridgeHardFit13At000.case5
  · exact EarlyJoinBridgeHardFit13At000.case6
  · exact EarlyJoinBridgeHardFit13At000.case7
  · exact EarlyJoinBridgeHardFit13At000.case8
private theorem covered0_9 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:0≤j.val) (h:j.val<9):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  by_cases low:j.val<4
  · exact covered0_4 j l low
  · exact covered4_9 j (by omega) h
private theorem covered9_14 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:9≤j.val) (h:j.val<14):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit13At000.case9
  · exact EarlyJoinBridgeHardFit13At010.case10
  · exact EarlyJoinBridgeHardFit13At010.case11
  · exact EarlyJoinBridgeHardFit13At010.case12
  · exact EarlyJoinBridgeHardFit13At010.case13
private theorem covered14_19 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:14≤j.val) (h:j.val<19):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit13At010.case14
  · exact EarlyJoinBridgeHardFit13At010.case15
  · exact EarlyJoinBridgeHardFit13At010.case16
  · exact EarlyJoinBridgeHardFit13At010.case17
  · exact EarlyJoinBridgeHardFit13At010.case18
private theorem covered9_19 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:9≤j.val) (h:j.val<19):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  by_cases low:j.val<14
  · exact covered9_14 j l low
  · exact covered14_19 j (by omega) h
private theorem covered0_19 (j:Fin EarlyJoinBridgeHighPendingSeed13.regions.size) (l:0≤j.val) (h:j.val<19):Done (12:Fin 18) (EarlyJoinBridgeHighPendingSeed13.atIndex j):=by
  by_cases low:j.val<9
  · exact covered0_9 j l low
  · exact covered9_19 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed13.Required:=fun j=>covered0_19 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete13
end Z6969Source3059

-- Source: Research6969.PairReceipts054
section Z6969Source3060
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1080 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,628,12,2,13,some 16,0,none,257277,[],[]⟩,13,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257277,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,13,some 16,0,none,257277,[],[]⟩,14,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,15,surfaceIntersection⟩]
private theorem paid1080 : EarlyJoinBridgeStockPairs.checked rows1080 = true := by decide +kernel
theorem route1080 (i : Fin 20) : (rows1080.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1080 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source3060

-- Source: Research6969.EarlyJoinBridgeHardFit14At000
section Z6969Source3061
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit14At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1060 8)
theorem case0: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1060 7)
theorem case1: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1060 10)
theorem case2: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1060 9)
theorem case3: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1060 12)
theorem case4: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1060 11)
theorem case5: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1060 14)
theorem case6: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1060 13)
theorem case7: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1080 0)
theorem case8: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1060 19)
theorem case9: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit14At000
end Z6969Source3061

-- Source: Research6969.EarlyJoinBridgeHardFit14At010
section Z6969Source3062
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit14At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1060 18)
theorem case10: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1060 17)
theorem case11: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1060 16)
theorem case12: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1060 15)
theorem case13: EarlyJoinBridgeNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf3
end Research6969.EarlyJoinBridgeHardFit14At010
end Z6969Source3062

-- Source: Research6969.EarlyJoinBridgeHardComplete14
section Z6969Source3063
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete14
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinBridgeHighPendingSeed14.regions.size) (l:0≤j.val) (h:j.val<7):Done (13:Fin 18) (EarlyJoinBridgeHighPendingSeed14.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit14At000.case0
  · exact EarlyJoinBridgeHardFit14At000.case1
  · exact EarlyJoinBridgeHardFit14At000.case2
  · exact EarlyJoinBridgeHardFit14At000.case3
  · exact EarlyJoinBridgeHardFit14At000.case4
  · exact EarlyJoinBridgeHardFit14At000.case5
  · exact EarlyJoinBridgeHardFit14At000.case6
private theorem covered7_14 (j:Fin EarlyJoinBridgeHighPendingSeed14.regions.size) (l:7≤j.val) (h:j.val<14):Done (13:Fin 18) (EarlyJoinBridgeHighPendingSeed14.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit14At000.case7
  · exact EarlyJoinBridgeHardFit14At000.case8
  · exact EarlyJoinBridgeHardFit14At000.case9
  · exact EarlyJoinBridgeHardFit14At010.case10
  · exact EarlyJoinBridgeHardFit14At010.case11
  · exact EarlyJoinBridgeHardFit14At010.case12
  · exact EarlyJoinBridgeHardFit14At010.case13
private theorem covered0_14 (j:Fin EarlyJoinBridgeHighPendingSeed14.regions.size) (l:0≤j.val) (h:j.val<14):Done (13:Fin 18) (EarlyJoinBridgeHighPendingSeed14.atIndex j):=by
  by_cases low:j.val<7
  · exact covered0_7 j l low
  · exact covered7_14 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed14.Required:=fun j=>covered0_14 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete14
end Z6969Source3063

-- Source: Research6969.EarlyJoinBridgeHardFit15At000
section Z6969Source3064
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit15At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1080 2)
theorem case0: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1080 1)
theorem case1: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1080 4)
theorem case2: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1080 3)
theorem case3: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1080 6)
theorem case4: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1080 5)
theorem case5: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1080 8)
theorem case6: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1080 7)
theorem case7: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1080 12)
theorem case8: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1080 11)
theorem case9: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit15At000
end Z6969Source3064

-- Source: Research6969.EarlyJoinBridgeHardFit15At010
section Z6969Source3065
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit15At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1080 10)
theorem case10: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1080 9)
theorem case11: EarlyJoinBridgeNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
end Research6969.EarlyJoinBridgeHardFit15At010
end Z6969Source3065

-- Source: Research6969.EarlyJoinBridgeHardComplete15
section Z6969Source3066
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete15
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinBridgeHighPendingSeed15.regions.size) (l:0≤j.val) (h:j.val<6):Done (14:Fin 18) (EarlyJoinBridgeHighPendingSeed15.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit15At000.case0
  · exact EarlyJoinBridgeHardFit15At000.case1
  · exact EarlyJoinBridgeHardFit15At000.case2
  · exact EarlyJoinBridgeHardFit15At000.case3
  · exact EarlyJoinBridgeHardFit15At000.case4
  · exact EarlyJoinBridgeHardFit15At000.case5
private theorem covered6_12 (j:Fin EarlyJoinBridgeHighPendingSeed15.regions.size) (l:6≤j.val) (h:j.val<12):Done (14:Fin 18) (EarlyJoinBridgeHighPendingSeed15.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit15At000.case6
  · exact EarlyJoinBridgeHardFit15At000.case7
  · exact EarlyJoinBridgeHardFit15At000.case8
  · exact EarlyJoinBridgeHardFit15At000.case9
  · exact EarlyJoinBridgeHardFit15At010.case10
  · exact EarlyJoinBridgeHardFit15At010.case11
private theorem covered0_12 (j:Fin EarlyJoinBridgeHighPendingSeed15.regions.size) (l:0≤j.val) (h:j.val<12):Done (14:Fin 18) (EarlyJoinBridgeHighPendingSeed15.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_12 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed15.Required:=fun j=>covered0_12 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete15
end Z6969Source3066

-- Source: Research6969.EarlyJoinBridgeHardFit16At000
section Z6969Source3067
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit16At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1080 14)
theorem case0: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1080 13)
theorem case1: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1080 16)
theorem case2: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1080 15)
theorem case3: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1080 18)
theorem case4: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1080 17)
theorem case5: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1100 0)
theorem case6: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1080 19)
theorem case7: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1100 4)
theorem case8: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1100 3)
theorem case9: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit16At000
end Z6969Source3067

-- Source: Research6969.EarlyJoinBridgeHardFit16At010
section Z6969Source3068
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit16At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1100 2)
theorem case10: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1100 1)
theorem case11: EarlyJoinBridgeNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf1
end Research6969.EarlyJoinBridgeHardFit16At010
end Z6969Source3068

-- Source: Research6969.EarlyJoinBridgeHardComplete16
section Z6969Source3069
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete16
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinBridgeHighPendingSeed16.regions.size) (l:0≤j.val) (h:j.val<6):Done (15:Fin 18) (EarlyJoinBridgeHighPendingSeed16.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit16At000.case0
  · exact EarlyJoinBridgeHardFit16At000.case1
  · exact EarlyJoinBridgeHardFit16At000.case2
  · exact EarlyJoinBridgeHardFit16At000.case3
  · exact EarlyJoinBridgeHardFit16At000.case4
  · exact EarlyJoinBridgeHardFit16At000.case5
private theorem covered6_12 (j:Fin EarlyJoinBridgeHighPendingSeed16.regions.size) (l:6≤j.val) (h:j.val<12):Done (15:Fin 18) (EarlyJoinBridgeHighPendingSeed16.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit16At000.case6
  · exact EarlyJoinBridgeHardFit16At000.case7
  · exact EarlyJoinBridgeHardFit16At000.case8
  · exact EarlyJoinBridgeHardFit16At000.case9
  · exact EarlyJoinBridgeHardFit16At010.case10
  · exact EarlyJoinBridgeHardFit16At010.case11
private theorem covered0_12 (j:Fin EarlyJoinBridgeHighPendingSeed16.regions.size) (l:0≤j.val) (h:j.val<12):Done (15:Fin 18) (EarlyJoinBridgeHighPendingSeed16.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_12 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed16.Required:=fun j=>covered0_12 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete16
end Z6969Source3069

-- Source: Research6969.EarlyJoinBridgeHardFit17At000
section Z6969Source3070
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit17At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1100 5)
theorem case0: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1100 6)
theorem case1: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1100 7)
theorem case2: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1100 8)
theorem case3: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1100 11)
theorem case4: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1100 10)
theorem case5: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1100 9)
theorem case6: EarlyJoinBridgeNormalRoute.Done (16:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf6
end Research6969.EarlyJoinBridgeHardFit17At000
end Z6969Source3070

-- Source: Research6969.EarlyJoinBridgeHardComplete17
section Z6969Source3071
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete17
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinBridgeHighPendingSeed17.regions.size) (l:0≤j.val) (h:j.val<7):Done (16:Fin 18) (EarlyJoinBridgeHighPendingSeed17.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit17At000.case0
  · exact EarlyJoinBridgeHardFit17At000.case1
  · exact EarlyJoinBridgeHardFit17At000.case2
  · exact EarlyJoinBridgeHardFit17At000.case3
  · exact EarlyJoinBridgeHardFit17At000.case4
  · exact EarlyJoinBridgeHardFit17At000.case5
  · exact EarlyJoinBridgeHardFit17At000.case6
theorem required:EarlyJoinBridgeHighPendingSeed17.Required:=fun j=>covered0_7 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete17
end Z6969Source3071

-- Source: Research6969.EarlyJoinBridgeHardFit18At000
section Z6969Source3072
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit18At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1100 12)
theorem case0: EarlyJoinBridgeNormalRoute.Done (17:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1100 13)
theorem case1: EarlyJoinBridgeNormalRoute.Done (17:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1100 14)
theorem case2: EarlyJoinBridgeNormalRoute.Done (17:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1100 17)
theorem case3: EarlyJoinBridgeNormalRoute.Done (17:Fin 18) ⟨64,581,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1100 16)
theorem case4: EarlyJoinBridgeNormalRoute.Done (17:Fin 18) ⟨64,581,12,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1100 15)
theorem case5: EarlyJoinBridgeNormalRoute.Done (17:Fin 18) ⟨64,581,12,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf5
end Research6969.EarlyJoinBridgeHardFit18At000
end Z6969Source3072

-- Source: Research6969.EarlyJoinBridgeHardComplete18
section Z6969Source3073
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete18
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinBridgeHighPendingSeed18.regions.size) (l:0≤j.val) (h:j.val<6):Done (17:Fin 18) (EarlyJoinBridgeHighPendingSeed18.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit18At000.case0
  · exact EarlyJoinBridgeHardFit18At000.case1
  · exact EarlyJoinBridgeHardFit18At000.case2
  · exact EarlyJoinBridgeHardFit18At000.case3
  · exact EarlyJoinBridgeHardFit18At000.case4
  · exact EarlyJoinBridgeHardFit18At000.case5
theorem required:EarlyJoinBridgeHighPendingSeed18.Required:=fun j=>covered0_6 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete18
end Z6969Source3073

end Merged_CP_EarlyJoinBridgeStockRoutes28

-- merge9 module CP_EarlyJoinBridgeHigh
section Merged_CP_EarlyJoinBridgeHigh

set_option Elab.async false

namespace Research6969.EarlyJoinBridgeHigh
theorem high:EarlyJoinBridgeHighPackets.Goal:=by
  intro i
  fin_cases i
  · exact EarlyJoinBridgeHighDispatchSeed1.count EarlyJoinBridgeHardComplete1.required
  · exact EarlyJoinBridgeHighDispatchSeed2.count EarlyJoinBridgeHardComplete2.required
  · exact EarlyJoinBridgeHighDispatchSeed3.count EarlyJoinBridgeHardComplete3.required
  · exact EarlyJoinBridgeHighDispatchSeed4.count EarlyJoinBridgeHardComplete4.required
  · exact EarlyJoinBridgeHighDispatchSeed5.count EarlyJoinBridgeHardComplete5.required
  · exact EarlyJoinBridgeHighDispatchSeed6.count EarlyJoinBridgeHardComplete6.required
  · exact EarlyJoinBridgeHighDispatchSeed7.count EarlyJoinBridgeHardComplete7.required
  · exact EarlyJoinBridgeHighDispatchSeed8.count EarlyJoinBridgeHardComplete8.required
  · exact EarlyJoinBridgeHighDispatchSeed9.count EarlyJoinBridgeHardComplete9.required
  · exact EarlyJoinBridgeHighDispatchSeed10.count EarlyJoinBridgeHardComplete10.required
  · exact EarlyJoinBridgeHighDispatchSeed11.count EarlyJoinBridgeHardComplete11.required
  · exact EarlyJoinBridgeHighDispatchSeed12.count EarlyJoinBridgeHardComplete12.required
  · exact EarlyJoinBridgeHighDispatchSeed13.count EarlyJoinBridgeHardComplete13.required
  · exact EarlyJoinBridgeHighDispatchSeed14.count EarlyJoinBridgeHardComplete14.required
  · exact EarlyJoinBridgeHighDispatchSeed15.count EarlyJoinBridgeHardComplete15.required
  · exact EarlyJoinBridgeHighDispatchSeed16.count EarlyJoinBridgeHardComplete16.required
  · exact EarlyJoinBridgeHighDispatchSeed17.count EarlyJoinBridgeHardComplete17.required
  · exact EarlyJoinBridgeHighDispatchSeed18.count EarlyJoinBridgeHardComplete18.required


end Research6969.EarlyJoinBridgeHigh

end Merged_CP_EarlyJoinBridgeHigh
