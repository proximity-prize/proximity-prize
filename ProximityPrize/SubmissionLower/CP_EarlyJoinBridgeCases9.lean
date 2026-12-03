import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMainPlans15_9e30554bc790decc
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans10
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans11

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedMarkedExitCandidates1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4010,57,768,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates1.plan Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1.plan Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 6 41 56 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates1.plan, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates1.price, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates1.valid, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates1.priced, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates1.sources,
   Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1.plan, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1.price, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1.sources, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 206359236797241789 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedMarkedExitCandidates1

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedMarkedExitCandidates2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4015,52,702,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates2.plan Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2.plan Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 7 41 56 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates2.plan, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates2.price, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates2.valid, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates2.priced, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates2.sources,
   Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2.plan, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2.price, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2.sources, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 197396761392567245 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedMarkedExitCandidates2

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4851,177,5929,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons0.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 19 19 307311 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons0.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons0.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons0.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons0.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons0.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 232231329041613106 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons0

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4977,177,5412,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons1.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 20 20 307195 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons1.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons1.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons1.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons1.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons1.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 230076225643227782 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons1

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons10
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4528,127,1845,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons10.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 29 29 305890 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons10.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons10.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons10.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons10.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons10.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 204444181452497558 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons10

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons11
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4498,116,1684,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons11.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 30 30 305715 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons11.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons11.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons11.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons11.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons11.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201906383793087771 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons11

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons12
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4469,116,1543,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 31 31 305534 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons12.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201149647642029030 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons12
