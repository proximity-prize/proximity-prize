import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans2

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4737,124,2829,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons15.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons15.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 19 19 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons15.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons15.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons15.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons15.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons15.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons15.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons15.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons15.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons15.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 219481469651163333 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons15

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4706,124,2656,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons16.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons16.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 20 20 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons16.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons16.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons16.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons16.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons16.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons16.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons16.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons16.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons16.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 219398775417861965 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons16

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4675,113,2448,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons17.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons17.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 21 21 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons17.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons17.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons17.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons17.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons17.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons17.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons17.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons17.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons17.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 217213354545076615 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons17

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4646,113,2267,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons18.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons18.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 22 22 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons18.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons18.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons18.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons18.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons18.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons18.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons18.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons18.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons18.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 215939792479834609 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons18

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4616,113,2121,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons19.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons19.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 23 23 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons19.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons19.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons19.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons19.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons19.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons19.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons19.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons19.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons19.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 214568930389441954 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons19

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5152,155,5706,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons2.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 6 6 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons2.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons2.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons2.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons2.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons2.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 220054347668090890 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons2

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4587,113,1983,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons20.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 24 24 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons20.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons20.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons20.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons20.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons20.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213447284903686977 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons20
