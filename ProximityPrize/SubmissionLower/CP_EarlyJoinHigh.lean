import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes56
set_option Elab.async false

-- merge9 module CP_EarlyJoinStockRoutes57
section Merged_CP_EarlyJoinStockRoutes57

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit16At010
section Z6969Source3068
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit16At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1100 2)
theorem case10: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1100 1)
theorem case11: EarlyJoinNormalRoute.Done (15:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
end Research6969.EarlyJoinHardFit16At010
end Z6969Source3068

-- Source: Research6969.EarlyJoinHardComplete16
section Z6969Source3069
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete16
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinHighPendingSeed16.regions.size) (l:0≤j.val) (h:j.val<6):Done (15:Fin 18) (EarlyJoinHighPendingSeed16.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit16At000.case0
  · exact EarlyJoinHardFit16At000.case1
  · exact EarlyJoinHardFit16At000.case2
  · exact EarlyJoinHardFit16At000.case3
  · exact EarlyJoinHardFit16At000.case4
  · exact EarlyJoinHardFit16At000.case5
private theorem covered6_12 (j:Fin EarlyJoinHighPendingSeed16.regions.size) (l:6≤j.val) (h:j.val<12):Done (15:Fin 18) (EarlyJoinHighPendingSeed16.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit16At000.case6
  · exact EarlyJoinHardFit16At000.case7
  · exact EarlyJoinHardFit16At000.case8
  · exact EarlyJoinHardFit16At000.case9
  · exact EarlyJoinHardFit16At010.case10
  · exact EarlyJoinHardFit16At010.case11
private theorem covered0_12 (j:Fin EarlyJoinHighPendingSeed16.regions.size) (l:0≤j.val) (h:j.val<12):Done (15:Fin 18) (EarlyJoinHighPendingSeed16.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_12 j (by omega) h
theorem required:EarlyJoinHighPendingSeed16.Required:=fun j=>covered0_12 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete16
end Z6969Source3069

-- Source: Research6969.EarlyJoinHardFit17At000
section Z6969Source3070
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit17At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1100 5)
theorem case0: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1100 6)
theorem case1: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1100 7)
theorem case2: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1100 8)
theorem case3: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1100 11)
theorem case4: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨64,628,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1100 10)
theorem case5: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨64,628,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1100 9)
theorem case6: EarlyJoinNormalRoute.Done (16:Fin 18) ⟨64,628,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf6
end Research6969.EarlyJoinHardFit17At000
end Z6969Source3070

-- Source: Research6969.EarlyJoinHardComplete17
section Z6969Source3071
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete17
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_7 (j:Fin EarlyJoinHighPendingSeed17.regions.size) (l:0≤j.val) (h:j.val<7):Done (16:Fin 18) (EarlyJoinHighPendingSeed17.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit17At000.case0
  · exact EarlyJoinHardFit17At000.case1
  · exact EarlyJoinHardFit17At000.case2
  · exact EarlyJoinHardFit17At000.case3
  · exact EarlyJoinHardFit17At000.case4
  · exact EarlyJoinHardFit17At000.case5
  · exact EarlyJoinHardFit17At000.case6
theorem required:EarlyJoinHighPendingSeed17.Required:=fun j=>covered0_7 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete17
end Z6969Source3071

-- Source: Research6969.EarlyJoinHardFit18At000
section Z6969Source3072
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit18At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1100 12)
theorem case0: EarlyJoinNormalRoute.Done (17:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1100 13)
theorem case1: EarlyJoinNormalRoute.Done (17:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1100 14)
theorem case2: EarlyJoinNormalRoute.Done (17:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1100 17)
theorem case3: EarlyJoinNormalRoute.Done (17:Fin 18) ⟨64,581,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1100 16)
theorem case4: EarlyJoinNormalRoute.Done (17:Fin 18) ⟨64,581,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1100 15)
theorem case5: EarlyJoinNormalRoute.Done (17:Fin 18) ⟨64,581,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf5
end Research6969.EarlyJoinHardFit18At000
end Z6969Source3072

-- Source: Research6969.EarlyJoinHardComplete18
section Z6969Source3073
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete18
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin EarlyJoinHighPendingSeed18.regions.size) (l:0≤j.val) (h:j.val<6):Done (17:Fin 18) (EarlyJoinHighPendingSeed18.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit18At000.case0
  · exact EarlyJoinHardFit18At000.case1
  · exact EarlyJoinHardFit18At000.case2
  · exact EarlyJoinHardFit18At000.case3
  · exact EarlyJoinHardFit18At000.case4
  · exact EarlyJoinHardFit18At000.case5
theorem required:EarlyJoinHighPendingSeed18.Required:=fun j=>covered0_6 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete18
end Z6969Source3073

end Merged_CP_EarlyJoinStockRoutes57

-- merge9 module CP_EarlyJoinHigh
section Merged_CP_EarlyJoinHigh

set_option Elab.async false

namespace Research6969.EarlyJoinHigh
theorem high:EarlyJoinHighPackets.Goal:=by
  intro i
  fin_cases i
  · exact EarlyJoinHighDispatchSeed1.count EarlyJoinHardComplete1.required
  · exact EarlyJoinHighDispatchSeed2.count EarlyJoinHardComplete2.required
  · exact EarlyJoinHighDispatchSeed3.count EarlyJoinHardComplete3.required
  · exact EarlyJoinHighDispatchSeed4.count EarlyJoinHardComplete4.required
  · exact EarlyJoinHighDispatchSeed5.count EarlyJoinHardComplete5.required
  · exact EarlyJoinHighDispatchSeed6.count EarlyJoinHardComplete6.required
  · exact EarlyJoinHighDispatchSeed7.count EarlyJoinHardComplete7.required
  · exact EarlyJoinHighDispatchSeed8.count EarlyJoinHardComplete8.required
  · exact EarlyJoinHighDispatchSeed9.count EarlyJoinHardComplete9.required
  · exact EarlyJoinHighDispatchSeed10.count EarlyJoinHardComplete10.required
  · exact EarlyJoinHighDispatchSeed11.count EarlyJoinHardComplete11.required
  · exact EarlyJoinHighDispatchSeed12.count EarlyJoinHardComplete12.required
  · exact EarlyJoinHighDispatchSeed13.count EarlyJoinHardComplete13.required
  · exact EarlyJoinHighDispatchSeed14.count EarlyJoinHardComplete14.required
  · exact EarlyJoinHighDispatchSeed15.count EarlyJoinHardComplete15.required
  · exact EarlyJoinHighDispatchSeed16.count EarlyJoinHardComplete16.required
  · exact EarlyJoinHighDispatchSeed17.count EarlyJoinHardComplete17.required
  · exact EarlyJoinHighDispatchSeed18.count EarlyJoinHardComplete18.required


end Research6969.EarlyJoinHigh

end Merged_CP_EarlyJoinHigh
