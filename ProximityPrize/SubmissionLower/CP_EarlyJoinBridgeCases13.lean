import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans18
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans19
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans15
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans16

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4092,69,827,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 41 44 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals4.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 210650911181012734 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals4

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4023,65,787,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 45 48 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals5.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 212181518064588641 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals5

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,3962,62,753,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 4 49 52 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals6.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 208873162130080846 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals6

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,3908,58,742,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7.plan Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 4 53 56 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7.plan, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7.price, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7.valid, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7.priced, Lower6960.EarlyJoinBridgeMainCases.QuarticIntervals7.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7.plan, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7.price, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7.sources, Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 199186434273536612 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuarticIntervals7

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedRepricedHelperCases0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4150,73,1063,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases0.plan Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0.plan Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 41 56 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases0.plan, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases0.price, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases0.valid, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases0.priced, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases0.sources,
   Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0.plan, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0.price, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0.sources, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 231638316877706572 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedRepricedHelperCases0

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedRepricedHelperCases1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4321,65,994,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases1.plan Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1.plan Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 26 40 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases1.plan, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases1.price, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases1.valid, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases1.priced, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases1.sources,
   Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1.plan, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1.price, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1.sources, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 230436437601836839 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedRepricedHelperCases1

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedRepricedHelperCases2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4041,61,849,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2.plan Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2.plan Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 5 41 56 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2.plan, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2.price, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2.valid, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2.priced, Lower6960.EarlyJoinBridgeMainCases.RepricedHelperCases2.sources,
   Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2.plan, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2.price, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2.sources, Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 217451129641112105 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedRepricedHelperCases2
