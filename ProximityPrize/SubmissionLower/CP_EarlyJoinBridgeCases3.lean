import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans3
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons28
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4369,103,1185,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons28.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 32 32 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons28.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons28.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons28.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons28.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons28.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 206650172897606217 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons28

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons29
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4344,94,1136,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons29.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 33 33 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons29.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons29.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons29.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons29.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons29.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 205388822173254989 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons29

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5119,155,5614,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons3.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 7 7 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons3.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons3.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons3.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons3.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons3.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 222559730115312726 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons3

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons30
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4319,94,1085,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons30.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 34 34 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons30.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons30.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons30.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons30.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons30.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 204243251486712533 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons30

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons31
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4288,87,1064,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons31.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 35 35 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons31.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons31.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons31.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons31.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons31.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 203535854147986229 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons31

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons32
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4264,86,1017,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons32.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 36 36 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons32.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons32.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons32.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons32.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons32.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 202966860082581983 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons32

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons33
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4240,81,972,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons33.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 37 37 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons33.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons33.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons33.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons33.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons33.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201756832477944564 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons33
