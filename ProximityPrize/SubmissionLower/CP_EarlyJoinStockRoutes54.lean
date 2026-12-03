import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes53
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit8At040
section Z6969Source3032
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit8At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5120 0)
private def leaf1 := (EarlyJoinPairReceipts.route5120 1)
private def weight2 := EarlyJoinPairRoute.weight 300842 leaf0 leaf1
theorem case40: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route5100 19)
theorem case41: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5100 18)
theorem case42: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,37,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5100 17)
theorem case43: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,41,some 44⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5100 16)
theorem case44: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,45,some 48⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5100 14)
private def leaf8 := (EarlyJoinPairReceipts.route5100 15)
private def weight9 := EarlyJoinPairRoute.weight 288407 leaf7 leaf8
theorem case45: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,49,some 52⟩:=EarlyJoinPairRoute.start _ weight9
end Research6969.EarlyJoinHardFit8At040
end Z6969Source3032

-- Source: Research6969.EarlyJoinHardComplete8
section Z6969Source3033
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete8
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_5 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<5):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At000.case0
  · exact EarlyJoinHardFit8At000.case1
  · exact EarlyJoinHardFit8At000.case2
  · exact EarlyJoinHardFit8At000.case3
  · exact EarlyJoinHardFit8At000.case4
private theorem covered5_11 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:5≤j.val) (h:j.val<11):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At000.case5
  · exact EarlyJoinHardFit8At000.case6
  · exact EarlyJoinHardFit8At000.case7
  · exact EarlyJoinHardFit8At000.case8
  · exact EarlyJoinHardFit8At000.case9
  · exact EarlyJoinHardFit8At010.case10
private theorem covered0_11 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<11):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<5
  · exact covered0_5 j l low
  · exact covered5_11 j (by omega) h
private theorem covered11_17 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:11≤j.val) (h:j.val<17):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At010.case11
  · exact EarlyJoinHardFit8At010.case12
  · exact EarlyJoinHardFit8At010.case13
  · exact EarlyJoinHardFit8At010.case14
  · exact EarlyJoinHardFit8At010.case15
  · exact EarlyJoinHardFit8At010.case16
private theorem covered17_23 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:17≤j.val) (h:j.val<23):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At010.case17
  · exact EarlyJoinHardFit8At010.case18
  · exact EarlyJoinHardFit8At010.case19
  · exact EarlyJoinHardFit8At020.case20
  · exact EarlyJoinHardFit8At020.case21
  · exact EarlyJoinHardFit8At020.case22
private theorem covered11_23 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:11≤j.val) (h:j.val<23):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<17
  · exact covered11_17 j l low
  · exact covered17_23 j (by omega) h
private theorem covered0_23 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<23):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<11
  · exact covered0_11 j l low
  · exact covered11_23 j (by omega) h
private theorem covered23_28 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:23≤j.val) (h:j.val<28):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At020.case23
  · exact EarlyJoinHardFit8At020.case24
  · exact EarlyJoinHardFit8At020.case25
  · exact EarlyJoinHardFit8At020.case26
  · exact EarlyJoinHardFit8At020.case27
private theorem covered28_34 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:28≤j.val) (h:j.val<34):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At020.case28
  · exact EarlyJoinHardFit8At020.case29
  · exact EarlyJoinHardFit8At030.case30
  · exact EarlyJoinHardFit8At030.case31
  · exact EarlyJoinHardFit8At030.case32
  · exact EarlyJoinHardFit8At030.case33
private theorem covered23_34 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:23≤j.val) (h:j.val<34):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<28
  · exact covered23_28 j l low
  · exact covered28_34 j (by omega) h
private theorem covered34_40 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:34≤j.val) (h:j.val<40):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At030.case34
  · exact EarlyJoinHardFit8At030.case35
  · exact EarlyJoinHardFit8At030.case36
  · exact EarlyJoinHardFit8At030.case37
  · exact EarlyJoinHardFit8At030.case38
  · exact EarlyJoinHardFit8At030.case39
private theorem covered40_46 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:40≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit8At040.case40
  · exact EarlyJoinHardFit8At040.case41
  · exact EarlyJoinHardFit8At040.case42
  · exact EarlyJoinHardFit8At040.case43
  · exact EarlyJoinHardFit8At040.case44
  · exact EarlyJoinHardFit8At040.case45
private theorem covered34_46 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:34≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<40
  · exact covered34_40 j l low
  · exact covered40_46 j (by omega) h
private theorem covered23_46 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:23≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<34
  · exact covered23_34 j l low
  · exact covered34_46 j (by omega) h
private theorem covered0_46 (j:Fin EarlyJoinHighPendingSeed8.regions.size) (l:0≤j.val) (h:j.val<46):Done (7:Fin 18) (EarlyJoinHighPendingSeed8.atIndex j):=by
  by_cases low:j.val<23
  · exact covered0_23 j l low
  · exact covered23_46 j (by omega) h
theorem required:EarlyJoinHighPendingSeed8.Required:=fun j=>covered0_46 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete8
end Z6969Source3033

-- Source: Research6969.EarlyJoinHardFit9At000
section Z6969Source3034
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit9At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5120 12)
theorem case0: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5120 11)
theorem case1: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5120 10)
theorem case2: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5120 9)
theorem case3: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5120 8)
theorem case4: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5120 17)
theorem case5: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5120 16)
theorem case6: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5120 15)
theorem case7: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5120 14)
theorem case8: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5120 13)
theorem case9: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit9At000
end Z6969Source3034

-- Source: Research6969.PairReceipts257
section Z6969Source3035
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5140 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,49,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,8,⟨(.node 8040722489174878),.intersection,.impossible,291368⟩⟩,
  ⟨⟨64,654,12,2,41,some 48,0,none,291368,[EarlyJoinMeasuredChoices.test124,EarlyJoinMeasuredChoices.test125],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,8,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩]
private theorem paid5140 : EarlyJoinStockPairs.checked rows5140 = true := by decide +kernel
theorem route5140 (i : Fin 20) : (rows5140.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5140 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3035

-- Source: Research6969.EarlyJoinHardFit9At010
section Z6969Source3036
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit9At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5140 3)
theorem case10: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5140 2)
theorem case11: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5140 1)
theorem case12: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5140 0)
theorem case13: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5120 19)
theorem case14: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5120 18)
theorem case15: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5140 9)
theorem case16: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5140 8)
theorem case17: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5140 7)
theorem case18: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5140 6)
theorem case19: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit9At010
end Z6969Source3036

-- Source: Research6969.EarlyJoinHardFit9At020
section Z6969Source3037
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit9At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5140 5)
theorem case20: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5140 4)
theorem case21: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5140 12)
theorem case22: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5140 11)
theorem case23: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5140 10)
theorem case24: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5160 4)
theorem case25: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5160 3)
theorem case26: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5160 2)
theorem case27: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5160 1)
theorem case28: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5140 19)
private def leaf10 := (EarlyJoinPairReceipts.route5160 0)
private def weight11 := EarlyJoinPairRoute.weight 302619 leaf9 leaf10
theorem case29: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight11
end Research6969.EarlyJoinHardFit9At020
end Z6969Source3037

-- Source: Research6969.EarlyJoinHardFit9At030
section Z6969Source3038
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit9At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5140 18)
theorem case30: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5140 17)
theorem case31: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5140 16)
theorem case32: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,37,some 40⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5140 14)
private def leaf4 := (EarlyJoinPairReceipts.route5140 15)
private def weight5 := EarlyJoinPairRoute.weight 291368 leaf3 leaf4
theorem case33: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,41,some 48⟩:=EarlyJoinPairRoute.start _ weight5
private def leaf6 := (EarlyJoinPairReceipts.route5140 13)
theorem case34: EarlyJoinNormalRoute.Done (8:Fin 18) ⟨64,654,12,2,49,some 52⟩:=EarlyJoinPairRoute.start _ leaf6
end Research6969.EarlyJoinHardFit9At030
end Z6969Source3038

-- Source: Research6969.EarlyJoinHardComplete9
section Z6969Source3039
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete9
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_8 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:0≤j.val) (h:j.val<8):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At000.case0
  · exact EarlyJoinHardFit9At000.case1
  · exact EarlyJoinHardFit9At000.case2
  · exact EarlyJoinHardFit9At000.case3
  · exact EarlyJoinHardFit9At000.case4
  · exact EarlyJoinHardFit9At000.case5
  · exact EarlyJoinHardFit9At000.case6
  · exact EarlyJoinHardFit9At000.case7
private theorem covered8_12 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:8≤j.val) (h:j.val<12):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At000.case8
  · exact EarlyJoinHardFit9At000.case9
  · exact EarlyJoinHardFit9At010.case10
  · exact EarlyJoinHardFit9At010.case11
private theorem covered12_17 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:12≤j.val) (h:j.val<17):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At010.case12
  · exact EarlyJoinHardFit9At010.case13
  · exact EarlyJoinHardFit9At010.case14
  · exact EarlyJoinHardFit9At010.case15
  · exact EarlyJoinHardFit9At010.case16
private theorem covered8_17 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:8≤j.val) (h:j.val<17):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<12
  · exact covered8_12 j l low
  · exact covered12_17 j (by omega) h
private theorem covered0_17 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:0≤j.val) (h:j.val<17):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<8
  · exact covered0_8 j l low
  · exact covered8_17 j (by omega) h
private theorem covered17_21 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:17≤j.val) (h:j.val<21):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At010.case17
  · exact EarlyJoinHardFit9At010.case18
  · exact EarlyJoinHardFit9At010.case19
  · exact EarlyJoinHardFit9At020.case20
private theorem covered21_26 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:21≤j.val) (h:j.val<26):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At020.case21
  · exact EarlyJoinHardFit9At020.case22
  · exact EarlyJoinHardFit9At020.case23
  · exact EarlyJoinHardFit9At020.case24
  · exact EarlyJoinHardFit9At020.case25
private theorem covered17_26 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:17≤j.val) (h:j.val<26):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<21
  · exact covered17_21 j l low
  · exact covered21_26 j (by omega) h
private theorem covered26_30 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:26≤j.val) (h:j.val<30):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At020.case26
  · exact EarlyJoinHardFit9At020.case27
  · exact EarlyJoinHardFit9At020.case28
  · exact EarlyJoinHardFit9At020.case29
private theorem covered30_35 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:30≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit9At030.case30
  · exact EarlyJoinHardFit9At030.case31
  · exact EarlyJoinHardFit9At030.case32
  · exact EarlyJoinHardFit9At030.case33
  · exact EarlyJoinHardFit9At030.case34
private theorem covered26_35 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:26≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<30
  · exact covered26_30 j l low
  · exact covered30_35 j (by omega) h
private theorem covered17_35 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:17≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<26
  · exact covered17_26 j l low
  · exact covered26_35 j (by omega) h
private theorem covered0_35 (j:Fin EarlyJoinHighPendingSeed9.regions.size) (l:0≤j.val) (h:j.val<35):Done (8:Fin 18) (EarlyJoinHighPendingSeed9.atIndex j):=by
  by_cases low:j.val<17
  · exact covered0_17 j l low
  · exact covered17_35 j (by omega) h
theorem required:EarlyJoinHighPendingSeed9.Required:=fun j=>covered0_35 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete9
end Z6969Source3039

-- Source: Research6969.EarlyJoinHardFit10At000
section Z6969Source3040
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit10At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route960 13)
theorem case0: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route960 12)
theorem case1: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route960 11)
theorem case2: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route960 10)
theorem case3: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route960 9)
theorem case4: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route960 18)
theorem case5: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route960 17)
theorem case6: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route960 16)
theorem case7: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route960 15)
theorem case8: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route960 14)
theorem case9: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit10At000
end Z6969Source3040

-- Source: Research6969.PairReceipts049
section Z6969Source3041
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows980 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,9,⟨(.node 8031943019257400),.intersection,.impossible,278103⟩⟩,
  ⟨⟨50,63,10,2,49,some 64,0,none,278103,[EarlyJoinMeasuredChoices.test104],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨64,650,12,2,49,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,17,some 20,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,13,some 16,0,none,257319,[],[]⟩,9,surfaceIntersection⟩,
  ⟨⟨64,650,12,2,9,some 12,0,none,257319,[],[]⟩,9,⟨.surface,.intersection,.surface,0⟩⟩]
private theorem paid980 : EarlyJoinStockPairs.checked rows980 = true := by decide +kernel
theorem route980 (i : Fin 20) : (rows980.get i).Done :=
  EarlyJoinStockPairs.doneAt paid980 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3041

-- Source: Research6969.EarlyJoinHardFit10At010
section Z6969Source3042
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit10At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route980 3)
theorem case10: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route980 2)
theorem case11: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route980 1)
theorem case12: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route980 0)
theorem case13: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route960 19)
theorem case14: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route980 10)
theorem case15: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route980 9)
theorem case16: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route980 8)
theorem case17: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route980 7)
theorem case18: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route980 6)
theorem case19: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit10At010
end Z6969Source3042

-- Source: Research6969.EarlyJoinHardFit10At020
section Z6969Source3043
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit10At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route980 4)
private def leaf1 := (EarlyJoinPairReceipts.route980 5)
private def weight2 := EarlyJoinPairRoute.weight 278103 leaf0 leaf1
theorem case20: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨50,63,10,2,49,some 64⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route980 19)
theorem case21: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route980 18)
theorem case22: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route980 17)
theorem case23: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route980 16)
theorem case24: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route980 15)
theorem case25: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route980 14)
theorem case26: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route980 13)
theorem case27: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route980 12)
theorem case28: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route980 11)
theorem case29: EarlyJoinNormalRoute.Done (9:Fin 18) ⟨64,650,12,2,49,some 56⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit10At020
end Z6969Source3043
