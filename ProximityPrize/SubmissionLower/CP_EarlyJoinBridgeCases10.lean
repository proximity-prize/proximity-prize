import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMainPlans15_9e30554bc790decc
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans11
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeRescuePlans12

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons13
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4440,105,1395,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 32 32 305348 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons13.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 198715784945646785 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons13

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons14
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4412,105,1362,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 33 33 305155 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons14.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 199524893251833790 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons14

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4385,97,1235,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 34 34 304957 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons15.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 196906623168872501 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons15

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4358,89,1168,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 35 35 304753 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons16.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 195953760372440920 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons16

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4331,87,1117,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 36 36 304543 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons17.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 194839708193756515 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons17

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4306,80,1089,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 37 37 304326 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons18.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193826132166209662 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons18

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4273,80,1046,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19.plan Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 38 38 304104 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19.plan, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19.price, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19.valid, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19.priced, Lower6960.EarlyJoinBridgeMainCases.QuadraticSingletons19.sources,
   Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19.plan, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19.price, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19.sources, Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193708278165915549 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedQuadraticSingletons19
