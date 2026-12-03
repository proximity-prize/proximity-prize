import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes55
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit13At000
section Z6969Source3056
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit13At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1040 10)
theorem case0: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1040 9)
theorem case1: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1040 8)
theorem case2: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1040 13)
theorem case3: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1040 12)
theorem case4: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1040 11)
theorem case5: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1040 16)
theorem case6: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1040 15)
theorem case7: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1040 14)
theorem case8: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1040 19)
theorem case9: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit13At000
end Z6969Source3056

-- Source: Research6969.PairReceipts053
section Z6969Source3057
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1060 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,591,12,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,17,some 20,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨64,591,12,2,13,some 16,0,none,257319,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,13,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257319,[],[]⟩,13,surfaceIntersection⟩]
private theorem paid1060 : EarlyJoinStockPairs.checked rows1060 = true := by decide +kernel
theorem route1060 (i : Fin 20) : (rows1060.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1060 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3057

-- Source: Research6969.EarlyJoinHardFit13At010
section Z6969Source3058
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit13At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1040 18)
theorem case10: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1040 17)
theorem case11: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1060 6)
theorem case12: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1060 5)
theorem case13: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1060 4)
theorem case14: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1060 3)
theorem case15: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1060 2)
theorem case16: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1060 1)
theorem case17: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1060 0)
theorem case18: EarlyJoinNormalRoute.Done (12:Fin 18) ⟨64,591,12,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf8
end Research6969.EarlyJoinHardFit13At010
end Z6969Source3058

-- Source: Research6969.EarlyJoinHardComplete13
section Z6969Source3059
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete13
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_4 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:0≤j.val) (h:j.val<4):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit13At000.case0
  · exact EarlyJoinHardFit13At000.case1
  · exact EarlyJoinHardFit13At000.case2
  · exact EarlyJoinHardFit13At000.case3
private theorem covered4_9 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:4≤j.val) (h:j.val<9):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit13At000.case4
  · exact EarlyJoinHardFit13At000.case5
  · exact EarlyJoinHardFit13At000.case6
  · exact EarlyJoinHardFit13At000.case7
  · exact EarlyJoinHardFit13At000.case8
private theorem covered0_9 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:0≤j.val) (h:j.val<9):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  by_cases low:j.val<4
  · exact covered0_4 j l low
  · exact covered4_9 j (by omega) h
private theorem covered9_14 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:9≤j.val) (h:j.val<14):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit13At000.case9
  · exact EarlyJoinHardFit13At010.case10
  · exact EarlyJoinHardFit13At010.case11
  · exact EarlyJoinHardFit13At010.case12
  · exact EarlyJoinHardFit13At010.case13
private theorem covered14_19 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:14≤j.val) (h:j.val<19):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit13At010.case14
  · exact EarlyJoinHardFit13At010.case15
  · exact EarlyJoinHardFit13At010.case16
  · exact EarlyJoinHardFit13At010.case17
  · exact EarlyJoinHardFit13At010.case18
private theorem covered9_19 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:9≤j.val) (h:j.val<19):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  by_cases low:j.val<14
  · exact covered9_14 j l low
  · exact covered14_19 j (by omega) h
private theorem covered0_19 (j:Fin EarlyJoinHighPendingSeed13.regions.size) (l:0≤j.val) (h:j.val<19):Done (12:Fin 18) (EarlyJoinHighPendingSeed13.atIndex j):=by
  by_cases low:j.val<9
  · exact covered0_9 j l low
  · exact covered9_19 j (by omega) h
theorem required:EarlyJoinHighPendingSeed13.Required:=fun j=>covered0_19 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete13
end Z6969Source3059

-- Source: Research6969.PairReceipts054
section Z6969Source3060
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1080 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,628,12,2,13,some 16,0,none,257319,[],[]⟩,13,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,17,some 20,0,none,257319,[],[]⟩,14,surfaceIntersection⟩,
  ⟨⟨64,628,12,2,13,some 16,0,none,257319,[],[]⟩,14,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,15,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,15,surfaceIntersection⟩]
private theorem paid1080 : EarlyJoinStockPairs.checked rows1080 = true := by decide +kernel
theorem route1080 (i : Fin 20) : (rows1080.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1080 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3060

-- Source: Research6969.EarlyJoinHardFit14At000
section Z6969Source3061
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit14At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1060 8)
theorem case0: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1060 7)
theorem case1: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1060 10)
theorem case2: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1060 9)
theorem case3: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1060 12)
theorem case4: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1060 11)
theorem case5: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1060 14)
theorem case6: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1060 13)
theorem case7: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1080 0)
theorem case8: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1060 19)
theorem case9: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit14At000
end Z6969Source3061

-- Source: Research6969.EarlyJoinHardFit14At010
section Z6969Source3062
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit14At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1060 18)
theorem case10: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1060 17)
theorem case11: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1060 16)
theorem case12: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1060 15)
theorem case13: EarlyJoinNormalRoute.Done (13:Fin 18) ⟨64,628,12,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf3
end Research6969.EarlyJoinHardFit14At010
end Z6969Source3062

-- Source: Research6969.EarlyJoinHardComplete14
section Z6969Source3063
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete14
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinHighPendingSeed14.regions.size) (l:0≤j.val) (h:j.val<7):Done (13:Fin 18) (EarlyJoinHighPendingSeed14.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit14At000.case0
  · exact EarlyJoinHardFit14At000.case1
  · exact EarlyJoinHardFit14At000.case2
  · exact EarlyJoinHardFit14At000.case3
  · exact EarlyJoinHardFit14At000.case4
  · exact EarlyJoinHardFit14At000.case5
  · exact EarlyJoinHardFit14At000.case6
private theorem covered7_14 (j:Fin EarlyJoinHighPendingSeed14.regions.size) (l:7≤j.val) (h:j.val<14):Done (13:Fin 18) (EarlyJoinHighPendingSeed14.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit14At000.case7
  · exact EarlyJoinHardFit14At000.case8
  · exact EarlyJoinHardFit14At000.case9
  · exact EarlyJoinHardFit14At010.case10
  · exact EarlyJoinHardFit14At010.case11
  · exact EarlyJoinHardFit14At010.case12
  · exact EarlyJoinHardFit14At010.case13
private theorem covered0_14 (j:Fin EarlyJoinHighPendingSeed14.regions.size) (l:0≤j.val) (h:j.val<14):Done (13:Fin 18) (EarlyJoinHighPendingSeed14.atIndex j):=by
  by_cases low:j.val<7
  · exact covered0_7 j l low
  · exact covered7_14 j (by omega) h
theorem required:EarlyJoinHighPendingSeed14.Required:=fun j=>covered0_14 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete14
end Z6969Source3063

-- Source: Research6969.EarlyJoinHardFit15At000
section Z6969Source3064
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit15At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1080 2)
theorem case0: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1080 1)
theorem case1: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1080 4)
theorem case2: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1080 3)
theorem case3: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1080 6)
theorem case4: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1080 5)
theorem case5: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1080 8)
theorem case6: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1080 7)
theorem case7: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1080 12)
theorem case8: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1080 11)
theorem case9: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit15At000
end Z6969Source3064

-- Source: Research6969.EarlyJoinHardFit15At010
section Z6969Source3065
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit15At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1080 10)
theorem case10: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1080 9)
theorem case11: EarlyJoinNormalRoute.Done (14:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
end Research6969.EarlyJoinHardFit15At010
end Z6969Source3065

-- Source: Research6969.EarlyJoinHardComplete15
section Z6969Source3066
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete15
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinHighPendingSeed15.regions.size) (l:0≤j.val) (h:j.val<6):Done (14:Fin 18) (EarlyJoinHighPendingSeed15.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit15At000.case0
  · exact EarlyJoinHardFit15At000.case1
  · exact EarlyJoinHardFit15At000.case2
  · exact EarlyJoinHardFit15At000.case3
  · exact EarlyJoinHardFit15At000.case4
  · exact EarlyJoinHardFit15At000.case5
private theorem covered6_12 (j:Fin EarlyJoinHighPendingSeed15.regions.size) (l:6≤j.val) (h:j.val<12):Done (14:Fin 18) (EarlyJoinHighPendingSeed15.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit15At000.case6
  · exact EarlyJoinHardFit15At000.case7
  · exact EarlyJoinHardFit15At000.case8
  · exact EarlyJoinHardFit15At000.case9
  · exact EarlyJoinHardFit15At010.case10
  · exact EarlyJoinHardFit15At010.case11
private theorem covered0_12 (j:Fin EarlyJoinHighPendingSeed15.regions.size) (l:0≤j.val) (h:j.val<12):Done (14:Fin 18) (EarlyJoinHighPendingSeed15.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_12 j (by omega) h
theorem required:EarlyJoinHighPendingSeed15.Required:=fun j=>covered0_12 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete15
end Z6969Source3066

-- Source: Research6969.EarlyJoinHardFit16At000
section Z6969Source3067
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit16At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1080 14)
theorem case0: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1080 13)
theorem case1: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1080 16)
theorem case2: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1080 15)
theorem case3: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1080 18)
theorem case4: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1080 17)
theorem case5: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1100 0)
theorem case6: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1080 19)
theorem case7: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1100 4)
theorem case8: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1100 3)
theorem case9: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit16At000
end Z6969Source3067
