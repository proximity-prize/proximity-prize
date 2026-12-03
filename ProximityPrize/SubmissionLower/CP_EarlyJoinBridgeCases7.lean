import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans12
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans8
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans9

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4571,65,555,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 2 3 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases18.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 177751625538331964 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases18

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4535,57,598,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 4 8 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases19.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 183046144835524922 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases19

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5268,143,2397,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 1 1 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases2.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 200537932293050043 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases2

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4444,52,616,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 9 15 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases20.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 189429925030388860 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases20

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4384,55,639,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 16 25 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases21.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 202892162389553880 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases21

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases22
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4291,52,695,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 7 26 40 900472 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases22.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 226036920893783881 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases22

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5238,122,2350,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 2 3 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases3.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 203652628187290789 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases3
