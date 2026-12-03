import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeMainPlans3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans2
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans3

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4558,113,1864,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 25 25 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons21.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 212535807149276706 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons21

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons22
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4530,114,1675,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 26 26 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons22.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 210518931425546723 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons22

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons23
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4502,114,1571,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 27 27 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons23.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209371829344090626 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons23

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons24
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4474,114,1480,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 28 28 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons24.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209014028479142073 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons24

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons25
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4447,112,1402,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 29 29 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons25.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 208009232685189716 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons25

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons26
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4420,105,1316,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 30 30 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons26.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207495576708449591 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons26

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons27
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4394,103,1245,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons27.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 31 31 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons27.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons27.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons27.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons27.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons27.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 206444360733369325 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons27
