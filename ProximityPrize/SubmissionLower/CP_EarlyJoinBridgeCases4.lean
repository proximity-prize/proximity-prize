import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans4
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons34
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨338,4217,79,945,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons34.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 38 38 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons34.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons34.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons34.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons34.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons34.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201173191049978126 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons34

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons35
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4194,78,917,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons35.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 39 39 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons35.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons35.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons35.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons35.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons35.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201356619546022262 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons35

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons36
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4172,73,919,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons36.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 40 40 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons36.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons36.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons36.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons36.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons36.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 200851657219911463 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons36

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5085,157,5197,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons4.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 8 8 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons4.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons4.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons4.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons4.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons4.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223192899073636750 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons4

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5052,145,5066,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons5.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 9 9 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons5.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons5.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons5.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons5.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons5.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223085766851574423 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons5

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,5027,132,4721,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons6.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 10 10 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons6.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons6.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons6.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons6.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons6.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224198558869812470 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons6

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4994,124,4584,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons7.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 11 11 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons7.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons7.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons7.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons7.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons7.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224578389800540358 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons7
