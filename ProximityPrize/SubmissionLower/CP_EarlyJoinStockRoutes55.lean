import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes54
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardComplete10
section Z6969Source3044
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete10
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:0≤j.val) (h:j.val<7):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit10At000.case0
  · exact EarlyJoinHardFit10At000.case1
  · exact EarlyJoinHardFit10At000.case2
  · exact EarlyJoinHardFit10At000.case3
  · exact EarlyJoinHardFit10At000.case4
  · exact EarlyJoinHardFit10At000.case5
  · exact EarlyJoinHardFit10At000.case6
private theorem covered7_15 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:7≤j.val) (h:j.val<15):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit10At000.case7
  · exact EarlyJoinHardFit10At000.case8
  · exact EarlyJoinHardFit10At000.case9
  · exact EarlyJoinHardFit10At010.case10
  · exact EarlyJoinHardFit10At010.case11
  · exact EarlyJoinHardFit10At010.case12
  · exact EarlyJoinHardFit10At010.case13
  · exact EarlyJoinHardFit10At010.case14
private theorem covered0_15 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:0≤j.val) (h:j.val<15):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  by_cases low:j.val<7
  · exact covered0_7 j l low
  · exact covered7_15 j (by omega) h
private theorem covered15_22 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:15≤j.val) (h:j.val<22):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit10At010.case15
  · exact EarlyJoinHardFit10At010.case16
  · exact EarlyJoinHardFit10At010.case17
  · exact EarlyJoinHardFit10At010.case18
  · exact EarlyJoinHardFit10At010.case19
  · exact EarlyJoinHardFit10At020.case20
  · exact EarlyJoinHardFit10At020.case21
private theorem covered22_30 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:22≤j.val) (h:j.val<30):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit10At020.case22
  · exact EarlyJoinHardFit10At020.case23
  · exact EarlyJoinHardFit10At020.case24
  · exact EarlyJoinHardFit10At020.case25
  · exact EarlyJoinHardFit10At020.case26
  · exact EarlyJoinHardFit10At020.case27
  · exact EarlyJoinHardFit10At020.case28
  · exact EarlyJoinHardFit10At020.case29
private theorem covered15_30 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:15≤j.val) (h:j.val<30):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  by_cases low:j.val<22
  · exact covered15_22 j l low
  · exact covered22_30 j (by omega) h
private theorem covered0_30 (j:Fin EarlyJoinHighPendingSeed10.regions.size) (l:0≤j.val) (h:j.val<30):Done (9:Fin 18) (EarlyJoinHighPendingSeed10.atIndex j):=by
  by_cases low:j.val<15
  · exact covered0_15 j l low
  · exact covered15_30 j (by omega) h
theorem required:EarlyJoinHighPendingSeed10.Required:=fun j=>covered0_30 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete10
end Z6969Source3044

-- Source: Research6969.PairReceipts050
section Z6969Source3045
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1000 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,49,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,10,surfaceIntersection⟩]
private theorem paid1000 : EarlyJoinStockPairs.checked rows1000 = true := by decide +kernel
theorem route1000 (i : Fin 20) : (rows1000.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1000 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3045

-- Source: Research6969.EarlyJoinHardFit11At000
section Z6969Source3046
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit11At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1000 3)
theorem case0: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1000 2)
theorem case1: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1000 1)
theorem case2: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1000 0)
theorem case3: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1000 7)
theorem case4: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1000 6)
theorem case5: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1000 5)
theorem case6: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1000 4)
theorem case7: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1000 11)
theorem case8: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1000 10)
theorem case9: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit11At000
end Z6969Source3046

-- Source: Research6969.PairReceipts051
section Z6969Source3047
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1020 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257319,[],[]⟩,10,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,9,some 12,0,none,257319,[],[]⟩,10,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,11,surfaceIntersection⟩]
private theorem paid1020 : EarlyJoinStockPairs.checked rows1020 = true := by decide +kernel
theorem route1020 (i : Fin 20) : (rows1020.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1020 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3047

-- Source: Research6969.EarlyJoinHardFit11At010
section Z6969Source3048
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit11At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1000 9)
theorem case10: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1000 8)
theorem case11: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1000 16)
theorem case12: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1000 15)
theorem case13: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1000 14)
theorem case14: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1000 13)
theorem case15: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1000 12)
theorem case16: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨50,63,10,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1020 5)
theorem case17: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1020 4)
theorem case18: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1020 3)
theorem case19: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit11At010
end Z6969Source3048

-- Source: Research6969.EarlyJoinHardFit11At020
section Z6969Source3049
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit11At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1020 2)
theorem case20: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1020 1)
theorem case21: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1020 0)
theorem case22: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1000 19)
theorem case23: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1000 18)
theorem case24: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1000 17)
theorem case25: EarlyJoinNormalRoute.Done (10:Fin 18) ⟨64,654,12,2,49,some 56⟩:=EarlyJoinPairRoute.start _ leaf5
end Research6969.EarlyJoinHardFit11At020
end Z6969Source3049

-- Source: Research6969.EarlyJoinHardComplete11
section Z6969Source3050
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete11
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:0≤j.val) (h:j.val<6):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit11At000.case0
  · exact EarlyJoinHardFit11At000.case1
  · exact EarlyJoinHardFit11At000.case2
  · exact EarlyJoinHardFit11At000.case3
  · exact EarlyJoinHardFit11At000.case4
  · exact EarlyJoinHardFit11At000.case5
private theorem covered6_13 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:6≤j.val) (h:j.val<13):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit11At000.case6
  · exact EarlyJoinHardFit11At000.case7
  · exact EarlyJoinHardFit11At000.case8
  · exact EarlyJoinHardFit11At000.case9
  · exact EarlyJoinHardFit11At010.case10
  · exact EarlyJoinHardFit11At010.case11
  · exact EarlyJoinHardFit11At010.case12
private theorem covered0_13 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:0≤j.val) (h:j.val<13):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_13 j (by omega) h
private theorem covered13_19 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:13≤j.val) (h:j.val<19):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit11At010.case13
  · exact EarlyJoinHardFit11At010.case14
  · exact EarlyJoinHardFit11At010.case15
  · exact EarlyJoinHardFit11At010.case16
  · exact EarlyJoinHardFit11At010.case17
  · exact EarlyJoinHardFit11At010.case18
private theorem covered19_26 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:19≤j.val) (h:j.val<26):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit11At010.case19
  · exact EarlyJoinHardFit11At020.case20
  · exact EarlyJoinHardFit11At020.case21
  · exact EarlyJoinHardFit11At020.case22
  · exact EarlyJoinHardFit11At020.case23
  · exact EarlyJoinHardFit11At020.case24
  · exact EarlyJoinHardFit11At020.case25
private theorem covered13_26 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:13≤j.val) (h:j.val<26):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  by_cases low:j.val<19
  · exact covered13_19 j l low
  · exact covered19_26 j (by omega) h
private theorem covered0_26 (j:Fin EarlyJoinHighPendingSeed11.regions.size) (l:0≤j.val) (h:j.val<26):Done (10:Fin 18) (EarlyJoinHighPendingSeed11.atIndex j):=by
  by_cases low:j.val<13
  · exact covered0_13 j l low
  · exact covered13_26 j (by omega) h
theorem required:EarlyJoinHighPendingSeed11.Required:=fun j=>covered0_26 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete11
end Z6969Source3050

-- Source: Research6969.EarlyJoinHardFit12At000
section Z6969Source3051
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit12At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1020 8)
theorem case0: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1020 7)
theorem case1: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1020 6)
theorem case2: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1020 11)
theorem case3: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1020 10)
theorem case4: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1020 9)
theorem case5: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1020 14)
theorem case6: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1020 13)
theorem case7: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1020 12)
theorem case8: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1020 19)
theorem case9: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit12At000
end Z6969Source3051

-- Source: Research6969.PairReceipts052
section Z6969Source3052
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1040 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,11,⟨(.node 8031943019257400),.intersection,.impossible,278103⟩⟩,
  ⟨⟨64,654,12,2,49,some 64,0,none,278103,[EarlyJoinMeasuredChoices.test104],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257319,[],[]⟩,11,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,12,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,12,⟨.surface,.intersection,.surface,0⟩⟩]
private theorem paid1040 : EarlyJoinStockPairs.checked rows1040 = true := by decide +kernel
theorem route1040 (i : Fin 20) : (rows1040.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1040 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3052

-- Source: Research6969.EarlyJoinHardFit12At010
section Z6969Source3053
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit12At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1020 18)
theorem case10: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1020 17)
theorem case11: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1020 16)
theorem case12: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1020 15)
theorem case13: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨50,63,10,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1040 7)
theorem case14: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1040 6)
theorem case15: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1040 5)
theorem case16: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1040 4)
theorem case17: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1040 3)
theorem case18: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1040 2)
theorem case19: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit12At010
end Z6969Source3053

-- Source: Research6969.EarlyJoinHardFit12At020
section Z6969Source3054
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit12At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1040 0)
private def leaf1 := (EarlyJoinPairReceipts.route1040 1)
private def weight2 := EarlyJoinPairRoute.weight 278103 leaf0 leaf1
theorem case20: EarlyJoinNormalRoute.Done (11:Fin 18) ⟨64,654,12,2,49,some 64⟩:=EarlyJoinPairRoute.start _ weight2
end Research6969.EarlyJoinHardFit12At020
end Z6969Source3054

-- Source: Research6969.EarlyJoinHardComplete12
section Z6969Source3055
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete12
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_5 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:0≤j.val) (h:j.val<5):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit12At000.case0
  · exact EarlyJoinHardFit12At000.case1
  · exact EarlyJoinHardFit12At000.case2
  · exact EarlyJoinHardFit12At000.case3
  · exact EarlyJoinHardFit12At000.case4
private theorem covered5_10 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:5≤j.val) (h:j.val<10):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit12At000.case5
  · exact EarlyJoinHardFit12At000.case6
  · exact EarlyJoinHardFit12At000.case7
  · exact EarlyJoinHardFit12At000.case8
  · exact EarlyJoinHardFit12At000.case9
private theorem covered0_10 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:0≤j.val) (h:j.val<10):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  by_cases low:j.val<5
  · exact covered0_5 j l low
  · exact covered5_10 j (by omega) h
private theorem covered10_15 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:10≤j.val) (h:j.val<15):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit12At010.case10
  · exact EarlyJoinHardFit12At010.case11
  · exact EarlyJoinHardFit12At010.case12
  · exact EarlyJoinHardFit12At010.case13
  · exact EarlyJoinHardFit12At010.case14
private theorem covered15_21 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:15≤j.val) (h:j.val<21):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit12At010.case15
  · exact EarlyJoinHardFit12At010.case16
  · exact EarlyJoinHardFit12At010.case17
  · exact EarlyJoinHardFit12At010.case18
  · exact EarlyJoinHardFit12At010.case19
  · exact EarlyJoinHardFit12At020.case20
private theorem covered10_21 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:10≤j.val) (h:j.val<21):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  by_cases low:j.val<15
  · exact covered10_15 j l low
  · exact covered15_21 j (by omega) h
private theorem covered0_21 (j:Fin EarlyJoinHighPendingSeed12.regions.size) (l:0≤j.val) (h:j.val<21):Done (11:Fin 18) (EarlyJoinHighPendingSeed12.atIndex j):=by
  by_cases low:j.val<10
  · exact covered0_10 j l low
  · exact covered10_21 j (by omega) h
theorem required:EarlyJoinHighPendingSeed12.Required:=fun j=>covered0_21 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete12
end Z6969Source3055
