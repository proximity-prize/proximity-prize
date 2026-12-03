import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans12
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans13
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans9
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans10

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5178,86,2342,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 4 8 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases4.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213667843135317158 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases4

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5030,86,2070,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 9 15 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases5.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 221760701151308012 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases5

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4825,78,1706,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 16 25 514555 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases6.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 231090873449223340 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases6

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5067,112,1241,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 1 1 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases7.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 192497829637398590 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases7

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5042,83,1220,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 2 3 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases8.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193975215653659419 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases8

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4900,75,1198,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 4 8 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases9.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 200837619198314567 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases9

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedMarkedExitCandidates0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4368,57,815,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0.plan Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0.plan Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 6 26 40 771833 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0.plan, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0.price, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0.valid, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0.priced, Lower6960.EarlyJoinBridgeMainCases.MarkedExitCandidates0.sources,
   Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0.plan, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0.price, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0.sources, Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 219840216428249917 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedMarkedExitCandidates0
