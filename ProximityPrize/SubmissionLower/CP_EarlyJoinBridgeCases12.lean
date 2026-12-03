import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMainPlans15_9e30554bc790decc
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans18
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans14
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans15

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4620,153,2442,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 26 26 306378 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons7.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 210759690783152172 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons7

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4589,153,2231,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 27 27 306221 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons8.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209543380180102864 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons8

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4558,147,1947,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 28 28 306058 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons9.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207213004301786521 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons9

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4418,78,1160,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 26 29 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals0.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209745973588083747 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals0

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4325,78,1046,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 30 33 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals1.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209902866597855779 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals1

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4231,78,932,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 34 37 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals2.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209811060249229701 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals2

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4149,76,843,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 38 40 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals3.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209279936687669965 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals3
