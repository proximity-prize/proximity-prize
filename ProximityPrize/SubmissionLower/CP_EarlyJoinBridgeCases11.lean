import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMainPlans15_9e30554bc790decc
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans12
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans13

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4773,177,4532,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 21 21 307074 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons2.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 225491071775433754 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons2

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4248,73,999,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 39 39 303876 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons20.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 191989925084039542 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons20

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4223,69,969,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 40 40 303642 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons21.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 191038286357220143 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons21

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4906,177,4164,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 22 22 306947 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons3.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223490742621168336 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons3

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4716,163,3567,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 23 23 306813 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons4.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 218977354781199552 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons4

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4684,163,3146,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 24 24 306674 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons5.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 215844768000425895 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons5

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4652,163,2809,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 25 25 306529 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons6.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213975785315727489 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons6
