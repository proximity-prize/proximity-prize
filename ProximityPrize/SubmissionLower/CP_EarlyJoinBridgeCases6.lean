import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans12
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans7
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans8

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases11
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4548,65,1065,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 16 25 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213212941155201382 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases11

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases12
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4801,96,764,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 1 1 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 185857125606888823 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases12

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases13
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4861,68,784,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 2 3 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 187084641015373735 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases13

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases14
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4816,64,800,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 4 8 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases14.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193382046625814777 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases14

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4572,57,811,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 9 15 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases15.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 195392189363983585 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases15

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4429,57,795,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 6 16 25 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases16.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 208439216445719236 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases16

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4590,93,540,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 1 1 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases17.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 176178107395231283 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases17
