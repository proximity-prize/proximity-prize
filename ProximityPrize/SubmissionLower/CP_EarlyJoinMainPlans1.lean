import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans10
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
set_option Elab.async false

-- merge9 module CP_EarlyJoinRescuePlans11
section Merged_CP_EarlyJoinRescuePlans11

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,20⟩
  bank i := ![bank236 40111, bank236 45124, bank246 45124, bank245 50764, bank252 64247, bank270 81311, bank315 115771, bank361 185441, bank332 475797, bank359 1085143, bank386 297039] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 40, 40, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307237
  seedFloor := 20

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank236 40111
    · exact Checkpoint.EarlyJoinRanks.rank236 45124
    · exact Checkpoint.EarlyJoinRanks.rank246 45124
    · exact Checkpoint.EarlyJoinRanks.rank245 50764
    · exact Checkpoint.EarlyJoinRanks.rank252 64247
    · exact Checkpoint.EarlyJoinRanks.rank270 81311
    · exact Checkpoint.EarlyJoinRanks.rank315 115771
    · exact Checkpoint.EarlyJoinRanks.rank361 185441
    · exact Checkpoint.EarlyJoinRanks.rank332 475797
    · exact Checkpoint.EarlyJoinRanks.rank359 1085143
    · exact Checkpoint.EarlyJoinRanks.rank386 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover414⟩
    · exact ⟨_, cover415⟩
    · exact ⟨_, cover416⟩
    · exact ⟨_, cover417⟩
    · exact ⟨_, cover418⟩
    · exact ⟨_, cover419⟩
    · exact ⟨_, cover420⟩
    · exact ⟨_, cover422⟩
    · exact ⟨_, cover421⟩
    · exact ⟨_, cover423⟩
    · exact ⟨_, cover424⟩

def price : EarlyPrice := ⟨2, 20, 10, 85/100, 80/100, ![8448770392837, 481237191209, 23435435590, 1171793000], 9991480916425811⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons1


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons10
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,29⟩
  bank i := ![bank204 9763, bank222 10983, bank222 12355, bank222 13899, bank228 13899, bank228 17590, bank237 22261, bank271 35655, bank346 72277, bank383 115771, bank370 146522] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305932
  seedFloor := 29

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank222 10983
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 17590
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank271 35655
    · exact Checkpoint.EarlyJoinRanks.rank346 72277
    · exact Checkpoint.EarlyJoinRanks.rank383 115771
    · exact Checkpoint.EarlyJoinRanks.rank370 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover314⟩
    · exact ⟨_, cover315⟩
    · exact ⟨_, cover316⟩
    · exact ⟨_, cover317⟩
    · exact ⟨_, cover318⟩
    · exact ⟨_, cover319⟩
    · exact ⟨_, cover320⟩
    · exact ⟨_, cover321⟩
    · exact ⟨_, cover322⟩
    · exact ⟨_, cover324⟩
    · exact ⟨_, cover323⟩

def price : EarlyPrice := ⟨2, 29, 10, 70/100, 70/100, ![1654159239868, 167933213502, 34658746580, 1195151000], 1797762483574644⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons10


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons11
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,30⟩
  bank i := ![bank196 10983, bank204 9763, bank221 12355, bank222 13899, bank228 13899, bank237 17590, bank242 25043, bank304 35655, bank357 81311, bank380 185441, bank370 115771] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305757
  seedFloor := 30

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 10983
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank221 12355
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank237 17590
    · exact Checkpoint.EarlyJoinRanks.rank242 25043
    · exact Checkpoint.EarlyJoinRanks.rank304 35655
    · exact Checkpoint.EarlyJoinRanks.rank357 81311
    · exact Checkpoint.EarlyJoinRanks.rank380 185441
    · exact Checkpoint.EarlyJoinRanks.rank370 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover301⟩
    · exact ⟨_, cover302⟩
    · exact ⟨_, cover303⟩
    · exact ⟨_, cover304⟩
    · exact ⟨_, cover305⟩
    · exact ⟨_, cover306⟩
    · exact ⟨_, cover307⟩
    · exact ⟨_, cover308⟩
    · exact ⟨_, cover309⟩
    · exact ⟨_, cover311⟩
    · exact ⟨_, cover310⟩

def price : EarlyPrice := ⟨2, 30, 10, 70/100, 70/100, ![2165725940067, 199280741434, 35853876090, 1195151000], 1798327321046267⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons11


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons12
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,31⟩
  bank i := ![bank196 8679, bank204 8679, bank204 9763, bank204 8679, bank222 10983, bank228 12355, bank228 15636, bank237 15636, bank243 19788, bank301 40111, bank380 130242] i
  reserve i := ![0, 1, 2, 1, 4, 6, 8, 10, 16, 40, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305576
  seedFloor := 31

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank222 10983
    · exact Checkpoint.EarlyJoinRanks.rank228 12355
    · exact Checkpoint.EarlyJoinRanks.rank228 15636
    · exact Checkpoint.EarlyJoinRanks.rank237 15636
    · exact Checkpoint.EarlyJoinRanks.rank243 19788
    · exact Checkpoint.EarlyJoinRanks.rank301 40111
    · exact Checkpoint.EarlyJoinRanks.rank380 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover289⟩
    · exact ⟨_, cover290⟩
    · exact ⟨_, cover291⟩
    · exact ⟨_, cover290⟩
    · exact ⟨_, cover292⟩
    · exact ⟨_, cover293⟩
    · exact ⟨_, cover294⟩
    · exact ⟨_, cover295⟩
    · exact ⟨_, cover296⟩
    · exact ⟨_, cover297⟩
    · exact ⟨_, cover298⟩

def price : EarlyPrice := ⟨2, 31, 10, 70/100, 70/100, ![1571770745118, 182028046278, 37049002530, 1195151000], 1518297225979856⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons12


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons13
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,32⟩
  bank i := ![bank195 7715, bank205 7715, bank204 8679, bank204 9763, bank222 9763, bank222 12355, bank228 15636, bank253 28173, bank330 50764, bank381 102908, bank356 102908] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305390
  seedFloor := 32

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank195 7715
    · exact Checkpoint.EarlyJoinRanks.rank205 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank222 9763
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank228 15636
    · exact Checkpoint.EarlyJoinRanks.rank253 28173
    · exact Checkpoint.EarlyJoinRanks.rank330 50764
    · exact Checkpoint.EarlyJoinRanks.rank381 102908
    · exact Checkpoint.EarlyJoinRanks.rank356 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover278⟩
    · exact ⟨_, cover279⟩
    · exact ⟨_, cover280⟩
    · exact ⟨_, cover281⟩
    · exact ⟨_, cover282⟩
    · exact ⟨_, cover283⟩
    · exact ⟨_, cover284⟩
    · exact ⟨_, cover285⟩
    · exact ⟨_, cover286⟩
    · exact ⟨_, cover288⟩
    · exact ⟨_, cover287⟩

def price : EarlyPrice := ⟨2, 32, 10, 70/100, 70/100, ![1281963237776, 174626616744, 39240721800, 1226295000], 1380011424637235⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons13


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons14
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,33⟩
  bank i := ![bank196 6858, bank196 7715, bank193 8679, bank204 8679, bank204 9763, bank222 13899, bank228 13899, bank237 19788, bank253 22261, bank329 50764, bank356 81311] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 16, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305197
  seedFloor := 33

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 6858
    · exact Checkpoint.EarlyJoinRanks.rank196 7715
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank237 19788
    · exact Checkpoint.EarlyJoinRanks.rank253 22261
    · exact Checkpoint.EarlyJoinRanks.rank329 50764
    · exact Checkpoint.EarlyJoinRanks.rank356 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover265⟩
    · exact ⟨_, cover266⟩
    · exact ⟨_, cover267⟩
    · exact ⟨_, cover268⟩
    · exact ⟨_, cover269⟩
    · exact ⟨_, cover270⟩
    · exact ⟨_, cover271⟩
    · exact ⟨_, cover272⟩
    · exact ⟨_, cover273⟩
    · exact ⟨_, cover274⟩
    · exact ⟨_, cover275⟩

def price : EarlyPrice := ⟨2, 33, 10, 70/100, 70/100, ![1044575177815, 128107133120, 27209236470, 824537400], 1153531608204847⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons14

end Merged_CP_EarlyJoinRescuePlans11

-- merge9 module CP_EarlyJoinCases9
section Merged_CP_EarlyJoinCases9

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedMarkedExitCandidates1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4010,57,768,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.MarkedExitCandidates1.plan Lower6960.EarlyJoinRescueData.MarkedExitCandidates1.plan Lower6960.EarlyJoinRescueData.MarkedExitCandidates1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 6 41 56 771959 :=
  ⟨Lower6960.EarlyJoinMainCases.MarkedExitCandidates1.plan, Lower6960.EarlyJoinMainCases.MarkedExitCandidates1.price, Lower6960.EarlyJoinMainCases.MarkedExitCandidates1.valid, Lower6960.EarlyJoinMainCases.MarkedExitCandidates1.priced, Lower6960.EarlyJoinMainCases.MarkedExitCandidates1.sources,
   Lower6960.EarlyJoinRescueData.MarkedExitCandidates1.plan, Lower6960.EarlyJoinRescueData.MarkedExitCandidates1.price, Lower6960.EarlyJoinRescueData.MarkedExitCandidates1.sources, Lower6960.EarlyJoinRescueData.MarkedExitCandidates1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 206346215300408979 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedMarkedExitCandidates1

namespace Lower6960.EarlyJoinPrefix.NearSavedMarkedExitCandidates2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4015,52,702,true⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.MarkedExitCandidates2.plan Lower6960.EarlyJoinRescueData.MarkedExitCandidates2.plan Lower6960.EarlyJoinRescueData.MarkedExitCandidates2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  exact ⟨by decide, by decide +kernel⟩

def data : NearCase 7 41 56 900619 :=
  ⟨Lower6960.EarlyJoinMainCases.MarkedExitCandidates2.plan, Lower6960.EarlyJoinMainCases.MarkedExitCandidates2.price, Lower6960.EarlyJoinMainCases.MarkedExitCandidates2.valid, Lower6960.EarlyJoinMainCases.MarkedExitCandidates2.priced, Lower6960.EarlyJoinMainCases.MarkedExitCandidates2.sources,
   Lower6960.EarlyJoinRescueData.MarkedExitCandidates2.plan, Lower6960.EarlyJoinRescueData.MarkedExitCandidates2.price, Lower6960.EarlyJoinRescueData.MarkedExitCandidates2.sources, Lower6960.EarlyJoinRescueData.MarkedExitCandidates2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 197383479178035401 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedMarkedExitCandidates2

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4851,177,5929,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons0.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons0.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 19 19 307353 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons0.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons0.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons0.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons0.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons0.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons0.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons0.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons0.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 232201558310417675 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons0

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4977,177,5412,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons1.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons1.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 20 20 307237 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons1.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons1.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons1.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons1.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons1.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons1.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons1.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons1.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 230046870854970335 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons1

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons10
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4528,127,1845,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons10.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons10.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 29 29 305932 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons10.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons10.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons10.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons10.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons10.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons10.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons10.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons10.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons10.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 204420249667777191 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons10

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons11
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4498,116,1684,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons11.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons11.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 30 30 305757 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons11.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons11.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons11.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons11.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons11.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons11.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons11.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons11.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons11.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201882860053400047 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons11

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons12
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4469,116,1543,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons12.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons12.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 31 31 305576 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons12.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons12.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons12.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons12.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons12.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons12.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons12.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons12.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons12.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 201126254545825703 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons12

end Merged_CP_EarlyJoinCases9

-- merge9 module CP_Batch_EarlyJoinPhysical1_44651d0231d8ce6d
section Merged_CP_Batch_EarlyJoinPhysical1_44651d0231d8ce6d

/- Transported from Checkpoint.EarlyJoinPhysical1. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src195 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,2,2,1,303918,39⟩

theorem cover195 : Cover (Triangular src195) 2411 2334 [2349, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src196 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,3,2,1,303918,39⟩

theorem cover196 : Cover (Triangular src196) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src197 : Request := ⟨⟨⟨690,962,212,6096⟩,10065769922560,23997864317⟩,4,2,1,303918,39⟩

theorem cover197 : Cover (Triangular src197) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src198 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,6,2,1,303918,39⟩

theorem cover198 : Cover (Triangular src198) 2411 2334 [2349, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src199 : Request := ⟨⟨⟨825,1151,260,9763⟩,17518948515840,50057971890⟩,10,2,1,303918,39⟩

theorem cover199 : Cover (Triangular src199) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src200 : Request := ⟨⟨⟨1450,2022,445,17590⟩,92998964346880,465769321795⟩,25,2,1,303918,39⟩

theorem cover200 : Cover (Triangular src200) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src201 : Request := ⟨⟨⟨2100,2929,662,22261⟩,288013660979200,2090961110089⟩,40,2,1,303918,39⟩

theorem cover201 : Cover (Triangular src201) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src202 : Request := ⟨⟨⟨3950,5510,1213,45124⟩,1877062482395136,25622281045803⟩,85,2,1,303918,39⟩

theorem cover202 : Cover (Triangular src202) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src203 : Request := ⟨⟨⟨8300,11577,2548,91474⟩,17399709518790656,498847383098023⟩,190,2,1,303918,39⟩

theorem cover203 : Cover (Triangular src203) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src204 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,2,1,304146,38⟩

theorem cover204 : Cover (Triangular src204) 2411 2334 [2345, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src205 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,1,2,1,304146,38⟩

theorem cover205 : Cover (Triangular src205) 2411 2334 [2343, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src206 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,2,2,1,304146,38⟩

theorem cover206 : Cover (Triangular src206) 2411 2334 [2355, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src207 : Request := ⟨⟨⟨690,962,212,6096⟩,10065769922560,23997864317⟩,3,2,1,304146,38⟩

theorem cover207 : Cover (Triangular src207) 2411 2334 [2348, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src208 : Request := ⟨⟨⟨690,962,208,6858⟩,9921631092736,23645774460⟩,4,2,1,304146,38⟩

theorem cover208 : Cover (Triangular src208) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src209 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,6,2,1,304146,38⟩

theorem cover209 : Cover (Triangular src209) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src210 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,8,2,1,304146,38⟩

theorem cover210 : Cover (Triangular src210) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src211 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,16,2,1,304146,38⟩

theorem cover211 : Cover (Triangular src211) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src212 : Request := ⟨⟨⟨1750,2441,551,15636⟩,166595992223744,1008217465165⟩,25,2,1,304146,38⟩

theorem cover212 : Cover (Triangular src212) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src213 : Request := ⟨⟨⟨2600,3627,819,28173⟩,546063062138880,4910333421859⟩,50,2,1,304146,38⟩

theorem cover213 : Cover (Triangular src213) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src214 : Request := ⟨⟨⟨6900,9625,2118,72277⟩,9997036108906496,238335796784464⟩,145,2,1,304146,38⟩

theorem cover214 : Cover (Triangular src214) 2411 2334 [2336, 2345, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src219 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,0,2,1,304368,37⟩

theorem cover219 : Cover (Triangular src219) 2411 2334 [2344, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src220 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,1,2,1,304368,37⟩

theorem cover220 : Cover (Triangular src220) 2411 2334 [2341, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src221 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,2,2,1,304368,37⟩

theorem cover221 : Cover (Triangular src221) 2411 2334 [2348, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src222 : Request := ⟨⟨⟨690,962,208,6858⟩,9921631092736,23645774460⟩,3,2,1,304368,37⟩

theorem cover222 : Cover (Triangular src222) 2411 2334 [2346, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src223 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,4,2,1,304368,37⟩

theorem cover223 : Cover (Triangular src223) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src224 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,8,2,1,304368,37⟩

theorem cover224 : Cover (Triangular src224) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src225 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,16,2,1,304368,37⟩

theorem cover225 : Cover (Triangular src225) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src226 : Request := ⟨⟨⟨2100,2929,662,19788⟩,288013660979200,2090961110089⟩,32,2,1,304368,37⟩

theorem cover226 : Cover (Triangular src226) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src227 : Request := ⟨⟨⟨5700,7951,1796,57109⟩,5749327563587584,113288194826317⟩,110,2,1,304368,37⟩

theorem cover227 : Cover (Triangular src227) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src228 : Request := ⟨⟨⟨6900,9625,2174,81311⟩,10196763128627200,243221551977378⟩,145,2,1,304368,37⟩

theorem cover228 : Cover (Triangular src228) 2411 2334 [2339, 2355, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src229 : Request := ⟨⟨⟨10000,13950,3150,91474⟩,31027650042265600,1072717072025530⟩,190,2,1,304368,37⟩

theorem cover229 : Cover (Triangular src229) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src232 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,0,2,1,304585,36⟩

theorem cover232 : Cover (Triangular src232) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src233 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,1,2,1,304585,36⟩

theorem cover233 : Cover (Triangular src233) 2411 2334 [2346, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src234 : Request := ⟨⟨⟨690,962,217,6096⟩,10244384358400,24434817260⟩,2,2,1,304585,36⟩

theorem cover234 : Cover (Triangular src234) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src235 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,3,2,1,304585,36⟩

theorem cover235 : Cover (Triangular src235) 2411 2334 [2345, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical5. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src349 : Request := ⟨⟨⟨1000,1395,307,15636⟩,30557599170560,105715278267⟩,0,2,1,306420,26⟩

theorem cover349 : Cover (Triangular src349) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src350 : Request := ⟨⟨⟨1000,1395,307,19788⟩,30557599170560,105715278267⟩,1,2,1,306420,26⟩

theorem cover350 : Cover (Triangular src350) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src351 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,1,2,1,306420,26⟩

theorem cover351 : Cover (Triangular src351) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src352 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,2,2,1,306420,26⟩

theorem cover352 : Cover (Triangular src352) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src353 : Request := ⟨⟨⟨1450,2023,445,19788⟩,92998964346880,466511127281⟩,4,2,1,306420,26⟩

theorem cover353 : Cover (Triangular src353) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src354 : Request := ⟨⟨⟨1750,2442,537,28173⟩,163381988556800,989573241440⟩,8,2,1,306420,26⟩

theorem cover354 : Cover (Triangular src354) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src355 : Request := ⟨⟨⟨2100,2930,645,35655⟩,282396798484480,2051392203643⟩,13,2,1,306420,26⟩

theorem cover355 : Cover (Triangular src355) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src356 : Request := ⟨⟨⟨4800,6698,1474,72277⟩,3367547627110400,55918169002031⟩,40,2,1,306420,26⟩

theorem cover356 : Cover (Triangular src356) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src357 : Request := ⟨⟨⟨8300,11581,2548,164837⟩,17399709518790656,499402661779949⟩,85,2,1,306420,26⟩

theorem cover357 : Cover (Triangular src357) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src358 : Request := ⟨⟨⟨10000,13954,3070,130242⟩,30428373265940480,1052440252760428⟩,85,2,1,306420,26⟩

theorem cover358 : Cover (Triangular src358) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src359 : Request := ⟨⟨⟨10000,13953,3070,264035⟩,30428373265940480,1052197377228338⟩,110,2,1,306420,26⟩

theorem cover359 : Cover (Triangular src359) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src360 : Request := ⟨⟨⟨1000,1395,307,19788⟩,30557599170560,105715278267⟩,0,2,1,306571,25⟩

theorem cover360 : Cover (Triangular src360) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src361 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,1,2,1,306571,25⟩

theorem cover361 : Cover (Triangular src361) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src362 : Request := ⟨⟨⟨1450,2023,445,19788⟩,92998964346880,466511127281⟩,2,2,1,306571,25⟩

theorem cover362 : Cover (Triangular src362) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src363 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,3,2,1,306571,25⟩

theorem cover363 : Cover (Triangular src363) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src364 : Request := ⟨⟨⟨1450,2023,445,25043⟩,92998964346880,466511127281⟩,4,2,1,306571,25⟩

theorem cover364 : Cover (Triangular src364) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src365 : Request := ⟨⟨⟨1750,2442,537,28173⟩,163381988556800,989573241440⟩,6,2,1,306571,25⟩

theorem cover365 : Cover (Triangular src365) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src366 : Request := ⟨⟨⟨2100,2930,645,35655⟩,282396798484480,2051392203643⟩,10,2,1,306571,25⟩

theorem cover366 : Cover (Triangular src366) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src367 : Request := ⟨⟨⟨3200,4465,982,50764⟩,997767489781760,11043969901736⟩,20,2,1,306571,25⟩

theorem cover367 : Cover (Triangular src367) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src368 : Request := ⟨⟨⟨4800,6698,1474,91474⟩,3367547627110400,55918169002031⟩,40,2,1,306571,25⟩

theorem cover368 : Cover (Triangular src368) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src369 : Request := ⟨⟨⟨8300,11581,2498,297039⟩,17139238515245056,491743896877039⟩,85,2,1,306571,25⟩

theorem cover369 : Cover (Triangular src369) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src370 : Request := ⟨⟨⟨10000,13954,3070,164837⟩,30428373265940480,1052440252760428⟩,85,2,1,306571,25⟩

theorem cover370 : Cover (Triangular src370) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src371 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,0,2,1,306716,24⟩

theorem cover371 : Cover (Triangular src371) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src372 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,1,2,1,306716,24⟩

theorem cover372 : Cover (Triangular src372) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src373 : Request := ⟨⟨⟨1450,2023,445,25043⟩,92998964346880,466511127281⟩,2,2,1,306716,24⟩

theorem cover373 : Cover (Triangular src373) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src374 : Request := ⟨⟨⟨1750,2442,537,28173⟩,163381988556800,989573241440⟩,4,2,1,306716,24⟩

theorem cover374 : Cover (Triangular src374) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src375 : Request := ⟨⟨⟨2100,2930,645,35655⟩,282396798484480,2051392203643⟩,8,2,1,306716,24⟩

theorem cover375 : Cover (Triangular src375) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src376 : Request := ⟨⟨⟨2600,3628,798,45124⟩,535425056505856,4816500515660⟩,13,2,1,306716,24⟩

theorem cover376 : Cover (Triangular src376) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src377 : Request := ⟨⟨⟨4800,6698,1474,81311⟩,3367547627110400,55918169002031⟩,32,2,1,306716,24⟩

theorem cover377 : Cover (Triangular src377) 2411 2334 [2336, 2345, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src378 : Request := ⟨⟨⟨6900,9628,2077,264035⟩,9849424459857920,234966243278304⟩,65,2,1,306716,24⟩

theorem cover378 : Cover (Triangular src378) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src379 : Request := ⟨⟨⟨8300,11582,2548,146522⟩,17399709518790656,499541547131788⟩,65,2,1,306716,24⟩

theorem cover379 : Cover (Triangular src379) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src380 : Request := ⟨⟨⟨8300,11581,2498,857398⟩,17139238515245056,491743896877039⟩,85,2,1,306716,24⟩

theorem cover380 : Cover (Triangular src380) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src381 : Request := ⟨⟨⟨1200,1674,368,25043⟩,52718727069696,218807905514⟩,0,2,1,306855,23⟩

theorem cover381 : Cover (Triangular src381) 2411 2334 [2339, 2356, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src382 : Request := ⟨⟨⟨1450,2023,445,25043⟩,92998964346880,466511127281⟩,1,2,1,306855,23⟩

theorem cover382 : Cover (Triangular src382) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src383 : Request := ⟨⟨⟨1750,2442,527,31694⟩,161065121873920,975196209190⟩,3,2,1,306855,23⟩

theorem cover383 : Cover (Triangular src383) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical33. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1487 : Request := ⟨⟨⟨4800,6692,1474,677451⟩,3367547627110400,55757027345056⟩,190,5,1,643299,16⟩

theorem cover1487 : Cover (Triangular src1487) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1488 : Request := ⟨⟨⟨10000,13948,3070,185441⟩,30428373265940480,1050983571587703⟩,245,5,1,643299,16⟩

theorem cover1488 : Cover (Triangular src1488) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1495 : Request := ⟨⟨⟨325,453,100,6096⟩,1061047500800,1193036697⟩,0,5,1,643299,26⟩

theorem cover1495 : Cover (Triangular src1495) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1496 : Request := ⟨⟨⟨400,558,123,6096⟩,1971918995456,2734096379⟩,1,5,1,643299,26⟩

theorem cover1496 : Cover (Triangular src1496) 2411 2334 [2355, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1497 : Request := ⟨⟨⟨470,655,141,7715⟩,3134317133824,5085275599⟩,3,5,1,643299,26⟩

theorem cover1497 : Cover (Triangular src1497) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1498 : Request := ⟨⟨⟨560,781,172,8679⟩,5388141854720,10440670587⟩,6,5,1,643299,26⟩

theorem cover1498 : Cover (Triangular src1498) 2411 2334 [2343, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1499 : Request := ⟨⟨⟨825,1151,253,12355⟩,17161575202816,49010625289⟩,13,5,1,643299,26⟩

theorem cover1499 : Cover (Triangular src1499) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1500 : Request := ⟨⟨⟨1450,2022,445,22261⟩,92998964346880,465769321795⟩,32,5,1,643299,26⟩

theorem cover1500 : Cover (Triangular src1500) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1501 : Request := ⟨⟨⟨3200,4463,982,50764⟩,997767489781760,11028049925768⟩,85,5,1,643299,26⟩

theorem cover1501 : Cover (Triangular src1501) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1502 : Request := ⟨⟨⟨3200,4462,982,102908⟩,997767489781760,11020095796464⟩,110,5,1,643299,26⟩

theorem cover1502 : Cover (Triangular src1502) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1503 : Request := ⟨⟨⟨3950,5507,1244,164837⟩,1913299978158080,26084011577468⟩,145,5,1,643299,26⟩

theorem cover1503 : Cover (Triangular src1503) 2411 2334 [2334, 2337, 2346, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1504 : Request := ⟨⟨⟨4800,6692,1474,422931⟩,3367547627110400,55757027345056⟩,190,5,1,643299,26⟩

theorem cover1504 : Cover (Triangular src1504) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1505 : Request := ⟨⟨⟨6900,9623,2174,102908⟩,10196763128627200,243058712908678⟩,190,5,1,643299,26⟩

theorem cover1505 : Cover (Triangular src1505) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1510 : Request := ⟨⟨⟨275,383,84,3807⟩,640970915840,608607683⟩,0,5,1,643299,41⟩

theorem cover1510 : Cover (Triangular src1510) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1511 : Request := ⟨⟨⟨325,453,100,3807⟩,1061047500800,1193036697⟩,1,5,1,643299,41⟩

theorem cover1511 : Cover (Triangular src1511) 2411 2334 [2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1512 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,3,5,1,643299,41⟩

theorem cover1512 : Cover (Triangular src1512) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1513 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,6,5,1,643299,41⟩

theorem cover1513 : Cover (Triangular src1513) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1514 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,10,5,1,643299,41⟩

theorem cover1514 : Cover (Triangular src1514) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1515 : Request := ⟨⟨⟨1200,1673,368,13899⟩,52718727069696,218387554859⟩,32,5,1,643299,41⟩

theorem cover1515 : Cover (Triangular src1515) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1516 : Request := ⟨⟨⟨2100,2928,645,25043⟩,282396798484480,2046887686018⟩,65,5,1,643299,41⟩

theorem cover1516 : Cover (Triangular src1516) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1519 : Request := ⟨⟨⟨3950,5507,1244,57109⟩,1913299978158080,26084011577468⟩,145,5,1,643299,41⟩

theorem cover1519 : Cover (Triangular src1519) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1520 : Request := ⟨⟨⟨5700,7948,1750,64247⟩,5637370734182400,110890906752819⟩,190,5,1,643299,41⟩

theorem cover1520 : Cover (Triangular src1520) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1521 : Request := ⟨⟨⟨5620,7835,1720,334168⟩,5390441861611520,104477286568219⟩,237,5,1,643299,41⟩

theorem cover1521 : Cover (Triangular src1521) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1544 : Request := ⟨⟨⟨556,772,170,7530⟩,5255817068544,9968090926⟩,10,5,2,643298,2⟩

theorem cover1544 : Cover (Triangular src1544) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1545 : Request := ⟨⟨⟨556,772,170,7448⟩,5255817068544,9968090926⟩,10,5,2,643298,3⟩

theorem cover1545 : Cover (Triangular src1545) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1546 : Request := ⟨⟨⟨556,772,170,7285⟩,5255817068544,9968090926⟩,10,5,2,643298,5⟩

theorem cover1546 : Cover (Triangular src1546) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1547 : Request := ⟨⟨⟨556,772,170,6888⟩,5255817068544,9968090926⟩,10,5,2,643298,10⟩

theorem cover1547 : Cover (Triangular src1547) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1548 : Request := ⟨⟨⟨556,772,170,6357⟩,5255817068544,9968090926⟩,10,5,2,643298,17⟩

theorem cover1548 : Cover (Triangular src1548) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1549 : Request := ⟨⟨⟨556,772,170,5664⟩,5255817068544,9968090926⟩,10,5,2,643298,27⟩

theorem cover1549 : Cover (Triangular src1549) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1550 : Request := ⟨⟨⟨556,772,170,5412⟩,5255817068544,9968090926⟩,10,5,2,643298,31⟩

theorem cover1550 : Cover (Triangular src1550) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1551 : Request := ⟨⟨⟨556,772,170,5177⟩,5255817068544,9968090926⟩,10,5,2,643298,35⟩

theorem cover1551 : Cover (Triangular src1551) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1552 : Request := ⟨⟨⟨556,772,170,4961⟩,5255817068544,9968090926⟩,10,5,2,643298,39⟩

theorem cover1552 : Cover (Triangular src1552) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1553 : Request := ⟨⟨⟨556,772,170,4811⟩,5255817068544,9968090926⟩,10,5,2,643298,42⟩

theorem cover1553 : Cover (Triangular src1553) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1554 : Request := ⟨⟨⟨556,772,170,4628⟩,5255817068544,9968090926⟩,10,5,2,643298,46⟩

theorem cover1554 : Cover (Triangular src1554) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1555 : Request := ⟨⟨⟨556,772,170,4466⟩,5255817068544,9968090926⟩,10,5,2,643298,50⟩

theorem cover1555 : Cover (Triangular src1555) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical27. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1229 : Request := ⟨⟨⟨5700,7952,1716,208621⟩,5553838907981824,109384694947514⟩,85,4,1,514639,2⟩

theorem cover1229 : Cover (Triangular src1229) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1230 : Request := ⟨⟨⟨10000,13952,3010,334168⟩,29974681586237440,1035886358306578⟩,145,4,1,514639,2⟩

theorem cover1230 : Cover (Triangular src1230) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1231 : Request := ⟨⟨⟨560,781,169,22261⟩,5316921262080,10299257375⟩,0,4,1,514639,4⟩

theorem cover1231 : Cover (Triangular src1231) 2411 2334 [2347, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1232 : Request := ⟨⟨⟨560,781,172,25043⟩,5388141854720,10440670587⟩,1,4,1,514639,4⟩

theorem cover1232 : Cover (Triangular src1232) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1233 : Request := ⟨⟨⟨690,962,212,28173⟩,10065769922560,23997864317⟩,3,4,1,514639,4⟩

theorem cover1233 : Cover (Triangular src1233) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1234 : Request := ⟨⟨⟨1000,1395,307,45124⟩,30557599170560,105715278267⟩,10,4,1,514639,4⟩

theorem cover1234 : Cover (Triangular src1234) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1235 : Request := ⟨⟨⟨1750,2441,527,64247⟩,161065121873920,973912060302⟩,20,4,1,514639,4⟩

theorem cover1235 : Cover (Triangular src1235) 2411 2334 [2346, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1236 : Request := ⟨⟨⟨2100,2929,645,91474⟩,282396798484480,2049139102608⟩,32,4,1,514639,4⟩

theorem cover1236 : Cover (Triangular src1236) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1238 : Request := ⟨⟨⟨2100,2929,645,375939⟩,282396798484480,2049139102608⟩,50,4,1,514639,4⟩

theorem cover1238 : Cover (Triangular src1238) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1240 : Request := ⟨⟨⟨4800,6697,1474,146522⟩,3367547627110400,55891290082931⟩,65,4,1,514639,4⟩

theorem cover1240 : Cover (Triangular src1240) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1241 : Request := ⟨⟨⟨3200,4463,982,964572⟩,997767489781760,11028049925768⟩,85,4,1,514639,4⟩

theorem cover1241 : Cover (Triangular src1241) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1242 : Request := ⟨⟨⟨10000,13950,3070,422931⟩,30428373265940480,1051468979452278⟩,190,4,1,514639,4⟩

theorem cover1242 : Cover (Triangular src1242) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1243 : Request := ⟨⟨⟨560,781,172,17590⟩,5388141854720,10440670587⟩,0,4,1,514639,9⟩

theorem cover1243 : Cover (Triangular src1243) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1244 : Request := ⟨⟨⟨690,963,208,19788⟩,9921631092736,23724874690⟩,1,4,1,514639,9⟩

theorem cover1244 : Cover (Triangular src1244) 2411 2334 [2350, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1245 : Request := ⟨⟨⟨690,962,208,22261⟩,9921631092736,23645774460⟩,2,4,1,514639,9⟩

theorem cover1245 : Cover (Triangular src1245) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1246 : Request := ⟨⟨⟨690,962,208,28173⟩,9921631092736,23645774460⟩,4,4,1,514639,9⟩

theorem cover1246 : Cover (Triangular src1246) 2411 2334 [2348, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1247 : Request := ⟨⟨⟨825,1151,248,25043⟩,16903818182656,48256472894⟩,4,4,1,514639,9⟩

theorem cover1247 : Cover (Triangular src1247) 2411 2334 [2345, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1248 : Request := ⟨⟨⟨1000,1395,301,31694⟩,30103476895744,104105680031⟩,8,4,1,514639,9⟩

theorem cover1248 : Cover (Triangular src1248) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1249 : Request := ⟨⟨⟨1200,1674,368,50764⟩,52718727069696,218807905514⟩,16,4,1,514639,9⟩

theorem cover1249 : Cover (Triangular src1249) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1250 : Request := ⟨⟨⟨2100,2930,645,57109⟩,282396798484480,2051392203643⟩,25,4,1,514639,9⟩

theorem cover1250 : Cover (Triangular src1250) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1253 : Request := ⟨⟨⟨3200,4463,982,762132⟩,997767489781760,11028049925768⟩,85,4,1,514639,9⟩

theorem cover1253 : Cover (Triangular src1253) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1254 : Request := ⟨⟨⟨4800,6696,1474,164837⟩,3367547627110400,55864419956306⟩,85,4,1,514639,9⟩

theorem cover1254 : Cover (Triangular src1254) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1255 : Request := ⟨⟨⟨8300,11579,2548,264035⟩,17399709518790656,499124969898998⟩,145,4,1,514639,9⟩

theorem cover1255 : Cover (Triangular src1255) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1258 : Request := ⟨⟨⟨690,963,212,12355⟩,10065769922560,24078187611⟩,0,4,1,514639,16⟩

theorem cover1258 : Cover (Triangular src1258) 2411 2334 [2344, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1259 : Request := ⟨⟨⟨690,963,208,13899⟩,9921631092736,23724874690⟩,1,4,1,514639,16⟩

theorem cover1259 : Cover (Triangular src1259) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1260 : Request := ⟨⟨⟨825,1151,248,17590⟩,16903818182656,48256472894⟩,4,4,1,514639,16⟩

theorem cover1260 : Cover (Triangular src1260) 2411 2334 [2338, 2353, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1261 : Request := ⟨⟨⟨1000,1395,307,22261⟩,30557599170560,105715278267⟩,8,4,1,514639,16⟩

theorem cover1261 : Cover (Triangular src1261) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1262 : Request := ⟨⟨⟨1450,2023,445,40111⟩,92998964346880,466511127281⟩,20,4,1,514639,16⟩

theorem cover1262 : Cover (Triangular src1262) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1263 : Request := ⟨⟨⟨2100,2929,645,208621⟩,282396798484480,2049139102608⟩,50,4,1,514639,16⟩

theorem cover1263 : Cover (Triangular src1263) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1264 : Request := ⟨⟨⟨3200,4464,982,72277⟩,997767489781760,11036007960531⟩,50,4,1,514639,16⟩

theorem cover1264 : Cover (Triangular src1264) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1265 : Request := ⟨⟨⟨8300,11579,2548,185441⟩,17399709518790656,499124969898998⟩,145,4,1,514639,16⟩

theorem cover1265 : Cover (Triangular src1265) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1266 : Request := ⟨⟨⟨6900,9623,2118,762132⟩,9997036108906496,238176347849000⟩,190,4,1,514639,16⟩

theorem cover1266 : Cover (Triangular src1266) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1267 : Request := ⟨⟨⟨8300,11575,2548,2784236⟩,17399709518790656,498569901356632⟩,245,4,1,514639,16⟩

theorem cover1267 : Cover (Triangular src1267) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1274 : Request := ⟨⟨⟨470,655,144,7715⟩,3184589537280,5168862572⟩,0,4,1,514639,26⟩

theorem cover1274 : Cover (Triangular src1274) 2411 2334 [2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1275 : Request := ⟨⟨⟨560,781,172,7715⟩,5388141854720,10440670587⟩,1,4,1,514639,26⟩

theorem cover1275 : Cover (Triangular src1275) 2411 2334 [2346, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical28. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1276 : Request := ⟨⟨⟨560,781,172,8679⟩,5388141854720,10440670587⟩,2,4,1,514639,26⟩

theorem cover1276 : Cover (Triangular src1276) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1277 : Request := ⟨⟨⟨690,962,212,12355⟩,10065769922560,23997864317⟩,6,4,1,514639,26⟩

theorem cover1277 : Cover (Triangular src1277) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1278 : Request := ⟨⟨⟨1200,1674,361,19788⟩,51955677528064,215563369662⟩,16,4,1,514639,26⟩

theorem cover1278 : Cover (Triangular src1278) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1279 : Request := ⟨⟨⟨2600,3627,798,45124⟩,535425056505856,4812227595495⟩,50,4,1,514639,26⟩

theorem cover1279 : Cover (Triangular src1279) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1280 : Request := ⟨⟨⟨3200,4463,982,208621⟩,997767489781760,11028049925768⟩,85,4,1,514639,26⟩

theorem cover1280 : Cover (Triangular src1280) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1281 : Request := ⟨⟨⟨8300,11577,2548,164837⟩,17399709518790656,498847383098023⟩,190,4,1,514639,26⟩

theorem cover1281 : Cover (Triangular src1281) 2411 2334 [2348, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1282 : Request := ⟨⟨⟨10000,13950,3150,130242⟩,31027650042265600,1072717072025530⟩,190,4,1,514639,26⟩

theorem cover1282 : Cover (Triangular src1282) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1283 : Request := ⟨⟨⟨8300,11575,2548,1085143⟩,17399709518790656,498569901356632⟩,245,4,1,514639,26⟩

theorem cover1283 : Cover (Triangular src1283) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1286 : Request := ⟨⟨⟨400,558,123,6858⟩,1971918995456,2734096379⟩,0,4,1,514639,30⟩

theorem cover1286 : Cover (Triangular src1286) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1287 : Request := ⟨⟨⟨470,655,144,6858⟩,3184589537280,5168862572⟩,1,4,1,514639,30⟩

theorem cover1287 : Cover (Triangular src1287) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1288 : Request := ⟨⟨⟨560,781,172,7715⟩,5388141854720,10440670587⟩,3,4,1,514639,30⟩

theorem cover1288 : Cover (Triangular src1288) 2411 2334 [2351, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1289 : Request := ⟨⟨⟨690,962,208,9763⟩,9921631092736,23645774460⟩,6,4,1,514639,30⟩

theorem cover1289 : Cover (Triangular src1289) 2411 2334 [2343, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1290 : Request := ⟨⟨⟨825,1151,260,9763⟩,17518948515840,50057971890⟩,8,4,1,514639,30⟩

theorem cover1290 : Cover (Triangular src1290) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1291 : Request := ⟨⟨⟨1200,1674,378,13899⟩,53798525730816,223406703910⟩,16,4,1,514639,30⟩

theorem cover1291 : Cover (Triangular src1291) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1292 : Request := ⟨⟨⟨2100,2929,645,28173⟩,282396798484480,2049139102608⟩,40,4,1,514639,30⟩

theorem cover1292 : Cover (Triangular src1292) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1293 : Request := ⟨⟨⟨3950,5509,1213,164837⟩,1877062482395136,25607310424524⟩,110,4,1,514639,30⟩

theorem cover1293 : Cover (Triangular src1293) 2411 2334 [2334, 2337, 2346, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1294 : Request := ⟨⟨⟨4800,6695,1474,72277⟩,3367547627110400,55837558620681⟩,110,4,1,514639,30⟩

theorem cover1294 : Cover (Triangular src1294) 2411 2334 [2344, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1295 : Request := ⟨⟨⟨8300,11577,2548,115771⟩,17399709518790656,498847383098023⟩,190,4,1,514639,30⟩

theorem cover1295 : Cover (Triangular src1295) 2411 2334 [2345, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1296 : Request := ⟨⟨⟨8300,11575,2548,422931⟩,17399709518790656,498569901356632⟩,245,4,1,514639,30⟩

theorem cover1296 : Cover (Triangular src1296) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1299 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,0,4,1,514639,34⟩

theorem cover1299 : Cover (Triangular src1299) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1300 : Request := ⟨⟨⟨470,655,141,5419⟩,3134317133824,5085275599⟩,1,4,1,514639,34⟩

theorem cover1300 : Cover (Triangular src1300) 2411 2334 [2348, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1301 : Request := ⟨⟨⟨470,655,144,6096⟩,3184589537280,5168862572⟩,2,4,1,514639,34⟩

theorem cover1301 : Cover (Triangular src1301) 2411 2334 [2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1302 : Request := ⟨⟨⟨470,655,144,6858⟩,3184589537280,5168862572⟩,3,4,1,514639,34⟩

theorem cover1302 : Cover (Triangular src1302) 2411 2334 [2344, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1303 : Request := ⟨⟨⟨560,781,169,6858⟩,5316921262080,10299257375⟩,4,4,1,514639,34⟩

theorem cover1303 : Cover (Triangular src1303) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1304 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,8,4,1,514639,34⟩

theorem cover1304 : Cover (Triangular src1304) 2411 2334 [2348, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1305 : Request := ⟨⟨⟨1200,1673,368,19788⟩,52718727069696,218387554859⟩,25,4,1,514639,34⟩

theorem cover1305 : Cover (Triangular src1305) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1306 : Request := ⟨⟨⟨2600,3626,798,40111⟩,535425056505856,4807957255301⟩,65,4,1,514639,34⟩

theorem cover1306 : Cover (Triangular src1306) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1307 : Request := ⟨⟨⟨6900,9623,2174,102908⟩,10196763128627200,243058712908678⟩,190,4,1,514639,34⟩

theorem cover1307 : Cover (Triangular src1307) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1308 : Request := ⟨⟨⟨8300,11575,2615,164837⟩,17745461310914560,508734991702659⟩,245,4,1,514639,34⟩

theorem cover1308 : Cover (Triangular src1308) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1309 : Request := ⟨⟨⟨10000,13948,3070,115771⟩,30428373265940480,1050983571587703⟩,245,4,1,514639,34⟩

theorem cover1309 : Cover (Triangular src1309) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1310 : Request := ⟨⟨⟨325,453,100,4817⟩,1061047500800,1193036697⟩,0,4,1,514639,38⟩

theorem cover1310 : Cover (Triangular src1310) 2411 2334 [2349, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1311 : Request := ⟨⟨⟨400,558,120,4817⟩,1935519252480,2682384904⟩,1,4,1,514639,38⟩

theorem cover1311 : Cover (Triangular src1311) 2411 2334 [2347, 2395, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1312 : Request := ⟨⟨⟨400,558,123,5419⟩,1971918995456,2734096379⟩,2,4,1,514639,38⟩

theorem cover1312 : Cover (Triangular src1312) 2411 2334 [2350, 2407, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1313 : Request := ⟨⟨⟨470,655,144,6096⟩,3184589537280,5168862572⟩,4,4,1,514639,38⟩

theorem cover1313 : Cover (Triangular src1313) 2411 2334 [2348, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1314 : Request := ⟨⟨⟨560,781,169,6858⟩,5316921262080,10299257375⟩,6,4,1,514639,38⟩

theorem cover1314 : Cover (Triangular src1314) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical29. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1315 : Request := ⟨⟨⟨690,962,208,8679⟩,9921631092736,23645774460⟩,10,4,1,514639,38⟩

theorem cover1315 : Cover (Triangular src1315) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1316 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,20,4,1,514639,38⟩

theorem cover1316 : Cover (Triangular src1316) 2411 2334 [2338, 2352, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1317 : Request := ⟨⟨⟨1750,2441,537,19788⟩,163381988556800,988269431527⟩,40,4,1,514639,38⟩

theorem cover1317 : Cover (Triangular src1317) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1318 : Request := ⟨⟨⟨2600,3626,819,28173⟩,546063062138880,4905972788959⟩,65,4,1,514639,38⟩

theorem cover1318 : Cover (Triangular src1318) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1319 : Request := ⟨⟨⟨4800,6694,1512,72277⟩,3433136573644800,56926029739529⟩,145,4,1,514639,38⟩

theorem cover1319 : Cover (Triangular src1319) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1320 : Request := ⟨⟨⟨8300,11575,2615,102908⟩,17745461310914560,508734991702659⟩,245,4,1,514639,38⟩

theorem cover1320 : Cover (Triangular src1320) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1321 : Request := ⟨⟨⟨325,453,100,3807⟩,1061047500800,1193036697⟩,0,4,1,514639,41⟩

theorem cover1321 : Cover (Triangular src1321) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1322 : Request := ⟨⟨⟨400,558,126,3807⟩,2007957766144,2785382344⟩,1,4,1,514639,41⟩

theorem cover1322 : Cover (Triangular src1322) 2411 2334 [2348, 2399, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1323 : Request := ⟨⟨⟨400,558,126,4282⟩,2007957766144,2785382344⟩,2,4,1,514639,41⟩

theorem cover1323 : Cover (Triangular src1323) 2411 2334 [2345, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1324 : Request := ⟨⟨⟨400,558,123,5419⟩,1971918995456,2734096379⟩,3,4,1,514639,41⟩

theorem cover1324 : Cover (Triangular src1324) 2411 2334 [2349, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1325 : Request := ⟨⟨⟨470,655,141,5419⟩,3134317133824,5085275599⟩,4,4,1,514639,41⟩

theorem cover1325 : Cover (Triangular src1325) 2411 2334 [2344, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1326 : Request := ⟨⟨⟨560,781,176,6858⟩,5482316038144,10627925923⟩,8,4,1,514639,41⟩

theorem cover1326 : Cover (Triangular src1326) 2411 2334 [2345, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1327 : Request := ⟨⟨⟨825,1150,253,9763⟩,17161575202816,48873782027⟩,16,4,1,514639,41⟩

theorem cover1327 : Cover (Triangular src1327) 2411 2334 [2347, 2389, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1330 : Request := ⟨⟨⟨3200,4463,1008,31694⟩,1017717693874176,11254299374432⟩,85,4,1,514639,41⟩

theorem cover1330 : Cover (Triangular src1330) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1331 : Request := ⟨⟨⟨4800,6694,1474,57109⟩,3367547627110400,55810706074581⟩,145,4,1,514639,41⟩

theorem cover1331 : Cover (Triangular src1331) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1332 : Request := ⟨⟨⟨5700,7948,1796,91474⟩,5749327563587584,113150499898987⟩,190,4,1,514639,41⟩

theorem cover1332 : Cover (Triangular src1332) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1333 : Request := ⟨⟨⟨8300,11575,2548,91474⟩,17399709518790656,498569901356632⟩,245,4,1,514639,41⟩

theorem cover1333 : Cover (Triangular src1333) 2411 2334 [2347, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1334 : Request := ⟨⟨⟨325,453,98,3384⟩,1045036793856,1174588250⟩,0,4,1,514639,45⟩

theorem cover1334 : Cover (Triangular src1334) 2411 2334 [2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1335 : Request := ⟨⟨⟨325,453,100,3807⟩,1061047500800,1193036697⟩,1,4,1,514639,45⟩

theorem cover1335 : Cover (Triangular src1335) 2411 2334 [2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1336 : Request := ⟨⟨⟨400,558,123,3807⟩,1971918995456,2734096379⟩,2,4,1,514639,45⟩

theorem cover1336 : Cover (Triangular src1336) 2411 2334 [2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1337 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,3,4,1,514639,45⟩

theorem cover1337 : Cover (Triangular src1337) 2411 2334 [2355, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1338 : Request := ⟨⟨⟨400,558,123,5419⟩,1971918995456,2734096379⟩,4,4,1,514639,45⟩

theorem cover1338 : Cover (Triangular src1338) 2411 2334 [2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1339 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,6,4,1,514639,45⟩

theorem cover1339 : Cover (Triangular src1339) 2411 2334 [2349, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1340 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,13,4,1,514639,45⟩

theorem cover1340 : Cover (Triangular src1340) 2411 2334 [2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1341 : Request := ⟨⟨⟨1200,1673,368,13899⟩,52718727069696,218387554859⟩,32,4,1,514639,45⟩

theorem cover1341 : Cover (Triangular src1341) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1342 : Request := ⟨⟨⟨2100,2928,662,25043⟩,288013660979200,2088662039796⟩,65,4,1,514639,45⟩

theorem cover1342 : Cover (Triangular src1342) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1343 : Request := ⟨⟨⟨5700,7948,1796,64247⟩,5749327563587584,113150499898987⟩,190,4,1,514639,45⟩

theorem cover1343 : Cover (Triangular src1343) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1344 : Request := ⟨⟨⟨6900,9621,2174,91474⟩,10196763128627200,242895948111878⟩,245,4,1,514639,45⟩

theorem cover1344 : Cover (Triangular src1344) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1345 : Request := ⟨⟨⟨275,383,83,3384⟩,635228389376,603020643⟩,0,4,1,514639,49⟩

theorem cover1345 : Cover (Triangular src1345) 2411 2334 [2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1346 : Request := ⟨⟨⟨325,453,98,3384⟩,1045036793856,1174588250⟩,1,4,1,514639,49⟩

theorem cover1346 : Cover (Triangular src1346) 2411 2334 [2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1347 : Request := ⟨⟨⟨325,453,100,3807⟩,1061047500800,1193036697⟩,2,4,1,514639,49⟩

theorem cover1347 : Cover (Triangular src1347) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1348 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,4,4,1,514639,49⟩

theorem cover1348 : Cover (Triangular src1348) 2411 2334 [2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1349 : Request := ⟨⟨⟨470,655,144,6096⟩,3184589537280,5168862572⟩,8,4,1,514639,49⟩

theorem cover1349 : Cover (Triangular src1349) 2411 2334 [2348, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1350 : Request := ⟨⟨⟨690,962,217,7715⟩,10244384358400,24434817260⟩,16,4,1,514639,49⟩

theorem cover1350 : Cover (Triangular src1350) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1351 : Request := ⟨⟨⟨1450,2022,445,13899⟩,92998964346880,465769321795⟩,40,4,1,514639,49⟩

theorem cover1351 : Cover (Triangular src1351) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical17. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src791 : Request := ⟨⟨⟨1200,1674,368,31694⟩,52718727069696,218807905514⟩,1,3,1,385979,15⟩

theorem cover791 : Cover (Triangular src791) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src792 : Request := ⟨⟨⟨1200,1674,361,35655⟩,51955677528064,215563369662⟩,2,3,1,385979,15⟩

theorem cover792 : Cover (Triangular src792) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src793 : Request := ⟨⟨⟨1200,1674,361,45124⟩,51955677528064,215563369662⟩,4,3,1,385979,15⟩

theorem cover793 : Cover (Triangular src793) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src794 : Request := ⟨⟨⟨1450,2023,445,57109⟩,92998964346880,466511127281⟩,8,3,1,385979,15⟩

theorem cover794 : Cover (Triangular src794) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src795 : Request := ⟨⟨⟨2100,2930,632,57109⟩,278060332482560,2019119590628⟩,10,3,1,385979,15⟩

theorem cover795 : Cover (Triangular src795) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src796 : Request := ⟨⟨⟨2100,2930,632,81311⟩,278060332482560,2019119590628⟩,16,3,1,385979,15⟩

theorem cover796 : Cover (Triangular src796) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src798 : Request := ⟨⟨⟨3200,4465,963,102908⟩,983050615259136,10877088344236⟩,25,3,1,385979,15⟩

theorem cover798 : Cover (Triangular src798) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src800 : Request := ⟨⟨⟨4800,6697,1445,185441⟩,3317023033262080,55032215749682⟩,50,3,1,385979,15⟩

theorem cover800 : Cover (Triangular src800) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src801 : Request := ⟨⟨⟨5700,7952,1716,602179⟩,5553838907981824,109384694947514⟩,85,3,1,385979,15⟩

theorem cover801 : Cover (Triangular src801) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src802 : Request := ⟨⟨⟨10000,13954,3070,264035⟩,30428373265940480,1052440252760428⟩,85,3,1,385979,15⟩

theorem cover802 : Cover (Triangular src802) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src803 : Request := ⟨⟨⟨1000,1395,301,28173⟩,30103476895744,104105680031⟩,0,3,1,385979,16⟩

theorem cover803 : Cover (Triangular src803) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src804 : Request := ⟨⟨⟨1000,1395,301,31694⟩,30103476895744,104105680031⟩,1,3,1,385979,16⟩

theorem cover804 : Cover (Triangular src804) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src805 : Request := ⟨⟨⟨1200,1674,361,40111⟩,51955677528064,215563369662⟩,4,3,1,385979,16⟩

theorem cover805 : Cover (Triangular src805) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src806 : Request := ⟨⟨⟨1750,2442,527,57109⟩,161065121873920,975196209190⟩,10,3,1,385979,16⟩

theorem cover806 : Cover (Triangular src806) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src808 : Request := ⟨⟨⟨3200,4465,982,91474⟩,997767489781760,11043969901736⟩,25,3,1,385979,16⟩

theorem cover808 : Cover (Triangular src808) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src810 : Request := ⟨⟨⟨3200,4464,963,234698⟩,983050615259136,10869251283552⟩,40,3,1,385979,16⟩

theorem cover810 : Cover (Triangular src810) 2411 2334 [2339, 2356, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src811 : Request := ⟨⟨⟨8300,11581,2498,264035⟩,17139238515245056,491743896877039⟩,85,3,1,385979,16⟩

theorem cover811 : Cover (Triangular src811) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src812 : Request := ⟨⟨⟨6900,9626,2077,964572⟩,9849424459857920,234809190715807⟩,110,3,1,385979,16⟩

theorem cover812 : Cover (Triangular src812) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src813 : Request := ⟨⟨⟨10000,13953,3010,334168⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,16⟩

theorem cover813 : Cover (Triangular src813) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src814 : Request := ⟨⟨⟨1000,1395,301,25043⟩,30103476895744,104105680031⟩,0,3,1,385979,17⟩

theorem cover814 : Cover (Triangular src814) 2411 2334 [2337, 2349, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src815 : Request := ⟨⟨⟨1000,1395,301,28173⟩,30103476895744,104105680031⟩,1,3,1,385979,17⟩

theorem cover815 : Cover (Triangular src815) 2411 2334 [2338, 2352, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src816 : Request := ⟨⟨⟨1200,1674,361,31694⟩,51955677528064,215563369662⟩,2,3,1,385979,17⟩

theorem cover816 : Cover (Triangular src816) 2411 2334 [2347, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src817 : Request := ⟨⟨⟨1200,1674,368,35655⟩,52718727069696,218807905514⟩,4,3,1,385979,17⟩

theorem cover817 : Cover (Triangular src817) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src818 : Request := ⟨⟨⟨1450,2023,445,40111⟩,92998964346880,466511127281⟩,6,3,1,385979,17⟩

theorem cover818 : Cover (Triangular src818) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src819 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,10,3,1,385979,17⟩

theorem cover819 : Cover (Triangular src819) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src820 : Request := ⟨⟨⟨2600,3628,783,81311⟩,527755772952576,4745819470168⟩,20,3,1,385979,17⟩

theorem cover820 : Cover (Triangular src820) 2411 2334 [2345, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src823 : Request := ⟨⟨⟨3950,5511,1213,130242⟩,1877062482395136,25637257621145⟩,40,3,1,385979,17⟩

theorem cover823 : Cover (Triangular src823) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src824 : Request := ⟨⟨⟨5700,7952,1716,535271⟩,5553838907981824,109384694947514⟩,85,3,1,385979,17⟩

theorem cover824 : Cover (Triangular src824) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src825 : Request := ⟨⟨⟨10000,13953,3070,297039⟩,30428373265940480,1052197377228338⟩,110,3,1,385979,17⟩

theorem cover825 : Cover (Triangular src825) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src826 : Request := ⟨⟨⟨825,1151,253,25043⟩,17161575202816,49010625289⟩,0,3,1,385979,18⟩

theorem cover826 : Cover (Triangular src826) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src827 : Request := ⟨⟨⟨1200,1674,368,25043⟩,52718727069696,218807905514⟩,1,3,1,385979,18⟩

theorem cover827 : Cover (Triangular src827) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src828 : Request := ⟨⟨⟨1200,1674,361,28173⟩,51955677528064,215563369662⟩,2,3,1,385979,18⟩

theorem cover828 : Cover (Triangular src828) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src829 : Request := ⟨⟨⟨1200,1674,361,35655⟩,51955677528064,215563369662⟩,4,3,1,385979,18⟩

theorem cover829 : Cover (Triangular src829) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src830 : Request := ⟨⟨⟨1750,2442,537,45124⟩,163381988556800,989573241440⟩,10,3,1,385979,18⟩

theorem cover830 : Cover (Triangular src830) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src833 : Request := ⟨⟨⟨3950,5512,1213,91474⟩,1877062482395136,25652240151764⟩,32,3,1,385979,18⟩

theorem cover833 : Cover (Triangular src833) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical18. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src834 : Request := ⟨⟨⟨4800,6697,1474,264035⟩,3367547627110400,55891290082931⟩,65,3,1,385979,18⟩

theorem cover834 : Cover (Triangular src834) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src835 : Request := ⟨⟨⟨8300,11581,2548,208621⟩,17399709518790656,499402661779949⟩,85,3,1,385979,18⟩

theorem cover835 : Cover (Triangular src835) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src836 : Request := ⟨⟨⟨6900,9626,2077,857398⟩,9849424459857920,234809190715807⟩,110,3,1,385979,18⟩

theorem cover836 : Cover (Triangular src836) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src837 : Request := ⟨⟨⟨825,1151,253,22261⟩,17161575202816,49010625289⟩,0,3,1,385979,19⟩

theorem cover837 : Cover (Triangular src837) 2411 2334 [2338, 2353, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src838 : Request := ⟨⟨⟨1200,1674,368,22261⟩,52718727069696,218807905514⟩,1,3,1,385979,19⟩

theorem cover838 : Cover (Triangular src838) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src839 : Request := ⟨⟨⟨1200,1674,361,25043⟩,51955677528064,215563369662⟩,2,3,1,385979,19⟩

theorem cover839 : Cover (Triangular src839) 2411 2334 [2337, 2348, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src840 : Request := ⟨⟨⟨1200,1674,361,31694⟩,51955677528064,215563369662⟩,4,3,1,385979,19⟩

theorem cover840 : Cover (Triangular src840) 2411 2334 [2343, 2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src841 : Request := ⟨⟨⟨1450,2023,445,40111⟩,92998964346880,466511127281⟩,8,3,1,385979,19⟩

theorem cover841 : Cover (Triangular src841) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src842 : Request := ⟨⟨⟨2100,2930,632,57109⟩,278060332482560,2019119590628⟩,16,3,1,385979,19⟩

theorem cover842 : Cover (Triangular src842) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src844 : Request := ⟨⟨⟨3200,4465,963,72277⟩,983050615259136,10877088344236⟩,25,3,1,385979,19⟩

theorem cover844 : Cover (Triangular src844) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src846 : Request := ⟨⟨⟨3200,4464,963,164837⟩,983050615259136,10869251283552⟩,40,3,1,385979,19⟩

theorem cover846 : Cover (Triangular src846) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src847 : Request := ⟨⟨⟨6900,9628,2118,146522⟩,9997036108906496,238575106344005⟩,65,3,1,385979,19⟩

theorem cover847 : Cover (Triangular src847) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src848 : Request := ⟨⟨⟨5700,7952,1716,422931⟩,5553838907981824,109384694947514⟩,85,3,1,385979,19⟩

theorem cover848 : Cover (Triangular src848) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src849 : Request := ⟨⟨⟨6900,9626,2077,762132⟩,9849424459857920,234809190715807⟩,110,3,1,385979,19⟩

theorem cover849 : Cover (Triangular src849) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src850 : Request := ⟨⟨⟨1000,1395,301,19788⟩,30103476895744,104105680031⟩,0,3,1,385979,20⟩

theorem cover850 : Cover (Triangular src850) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src851 : Request := ⟨⟨⟨1000,1395,301,22261⟩,30103476895744,104105680031⟩,1,3,1,385979,20⟩

theorem cover851 : Cover (Triangular src851) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src852 : Request := ⟨⟨⟨1000,1395,301,25043⟩,30103476895744,104105680031⟩,2,3,1,385979,20⟩

theorem cover852 : Cover (Triangular src852) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src853 : Request := ⟨⟨⟨1200,1674,361,28173⟩,51955677528064,215563369662⟩,4,3,1,385979,20⟩

theorem cover853 : Cover (Triangular src853) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src854 : Request := ⟨⟨⟨1450,2023,445,35655⟩,92998964346880,466511127281⟩,8,3,1,385979,20⟩

theorem cover854 : Cover (Triangular src854) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src855 : Request := ⟨⟨⟨2100,2930,645,50764⟩,282396798484480,2051392203643⟩,16,3,1,385979,20⟩

theorem cover855 : Cover (Triangular src855) 2411 2334 [2339, 2356, 2404, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src857 : Request := ⟨⟨⟨2600,3628,798,72277⟩,535425056505856,4816500515660⟩,25,3,1,385979,20⟩

theorem cover857 : Cover (Triangular src857) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src859 : Request := ⟨⟨⟨3200,4464,963,146522⟩,983050615259136,10869251283552⟩,40,3,1,385979,20⟩

theorem cover859 : Cover (Triangular src859) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src860 : Request := ⟨⟨⟨5700,7953,1750,146522⟩,5637370734182400,111115710437454⟩,65,3,1,385979,20⟩

theorem cover860 : Cover (Triangular src860) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src861 : Request := ⟨⟨⟨6900,9626,2077,677451⟩,9849424459857920,234809190715807⟩,110,3,1,385979,20⟩

theorem cover861 : Cover (Triangular src861) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src862 : Request := ⟨⟨⟨10000,13953,3010,234698⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,20⟩

theorem cover862 : Cover (Triangular src862) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src863 : Request := ⟨⟨⟨1000,1395,301,17590⟩,30103476895744,104105680031⟩,0,3,1,385979,21⟩

theorem cover863 : Cover (Triangular src863) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src864 : Request := ⟨⟨⟨1000,1395,301,19788⟩,30103476895744,104105680031⟩,1,3,1,385979,21⟩

theorem cover864 : Cover (Triangular src864) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src865 : Request := ⟨⟨⟨1000,1395,301,22261⟩,30103476895744,104105680031⟩,2,3,1,385979,21⟩

theorem cover865 : Cover (Triangular src865) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src866 : Request := ⟨⟨⟨1200,1674,368,22261⟩,52718727069696,218807905514⟩,3,3,1,385979,21⟩

theorem cover866 : Cover (Triangular src866) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src867 : Request := ⟨⟨⟨1200,1674,361,25043⟩,51955677528064,215563369662⟩,4,3,1,385979,21⟩

theorem cover867 : Cover (Triangular src867) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src868 : Request := ⟨⟨⟨1450,2023,445,31694⟩,92998964346880,466511127281⟩,8,3,1,385979,21⟩

theorem cover868 : Cover (Triangular src868) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src870 : Request := ⟨⟨⟨2600,3628,798,64247⟩,535425056505856,4816500515660⟩,25,3,1,385979,21⟩

theorem cover870 : Cover (Triangular src870) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src872 : Request := ⟨⟨⟨5700,7953,1750,130242⟩,5637370734182400,111115710437454⟩,65,3,1,385979,21⟩

theorem cover872 : Cover (Triangular src872) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src873 : Request := ⟨⟨⟨6900,9626,2077,535271⟩,9849424459857920,234809190715807⟩,110,3,1,385979,21⟩

theorem cover873 : Cover (Triangular src873) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src874 : Request := ⟨⟨⟨10000,13953,3010,208621⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,21⟩

theorem cover874 : Cover (Triangular src874) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinPhysical1_44651d0231d8ce6d

-- merge9 module CP_EarlyJoinRescuePlans12
section Merged_CP_EarlyJoinRescuePlans12

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons15
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,34⟩
  bank i := ![bank156 6858, bank196 6858, bank193 7715, bank204 7715, bank204 8679, bank222 9763, bank222 10983, bank237 15636, bank254 19788, bank300 40111, bank369 91474] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 25, 50, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304999
  seedFloor := 34

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank196 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank222 9763
    · exact Checkpoint.EarlyJoinRanks.rank222 10983
    · exact Checkpoint.EarlyJoinRanks.rank237 15636
    · exact Checkpoint.EarlyJoinRanks.rank254 19788
    · exact Checkpoint.EarlyJoinRanks.rank300 40111
    · exact Checkpoint.EarlyJoinRanks.rank369 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover254⟩
    · exact ⟨_, cover255⟩
    · exact ⟨_, cover256⟩
    · exact ⟨_, cover257⟩
    · exact ⟨_, cover258⟩
    · exact ⟨_, cover259⟩
    · exact ⟨_, cover260⟩
    · exact ⟨_, cover261⟩
    · exact ⟨_, cover262⟩
    · exact ⟨_, cover263⟩
    · exact ⟨_, cover264⟩

def price : EarlyPrice := ⟨2, 34, 10, 65/100, 60/100, ![1210746022092, 154257955712, 34612030170, 1018019500], 1098986056235377⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons15


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons16
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,35⟩
  bank i := ![bank155 6096, bank197 6096, bank193 6858, bank193 7715, bank204 7715, bank204 9763, bank223 12355, bank238 13899, bank249 25043, bank311 40111, bank377 115771] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304795
  seedFloor := 35

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank155 6096
    · exact Checkpoint.EarlyJoinRanks.rank197 6096
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank223 12355
    · exact Checkpoint.EarlyJoinRanks.rank238 13899
    · exact Checkpoint.EarlyJoinRanks.rank249 25043
    · exact Checkpoint.EarlyJoinRanks.rank311 40111
    · exact Checkpoint.EarlyJoinRanks.rank377 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover243⟩
    · exact ⟨_, cover244⟩
    · exact ⟨_, cover245⟩
    · exact ⟨_, cover246⟩
    · exact ⟨_, cover247⟩
    · exact ⟨_, cover248⟩
    · exact ⟨_, cover249⟩
    · exact ⟨_, cover250⟩
    · exact ⟨_, cover251⟩
    · exact ⟨_, cover252⟩
    · exact ⟨_, cover253⟩

def price : EarlyPrice := ⟨2, 35, 10, 65/100, 70/100, ![1577408817750, 193312370300, 41829517500, 1195151000], 1142370466946708⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons16


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons17
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,36⟩
  bank i := ![bank156 5419, bank156 6096, bank194 6096, bank193 6858, bank193 7715, bank204 8679, bank222 10983, bank243 17590, bank268 25043, bank341 64247, bank377 102908] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 40, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304585
  seedFloor := 36

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank194 6096
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank222 10983
    · exact Checkpoint.EarlyJoinRanks.rank243 17590
    · exact Checkpoint.EarlyJoinRanks.rank268 25043
    · exact Checkpoint.EarlyJoinRanks.rank341 64247
    · exact Checkpoint.EarlyJoinRanks.rank377 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover232⟩
    · exact ⟨_, cover233⟩
    · exact ⟨_, cover234⟩
    · exact ⟨_, cover235⟩
    · exact ⟨_, cover236⟩
    · exact ⟨_, cover237⟩
    · exact ⟨_, cover238⟩
    · exact ⟨_, cover239⟩
    · exact ⟨_, cover240⟩
    · exact ⟨_, cover241⟩
    · exact ⟨_, cover242⟩

def price : EarlyPrice := ⟨2, 36, 10, 65/100, 70/100, ![1442208591044, 192540312240, 43024647010, 1195151000], 1083472364183709⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons17


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons18
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,37⟩
  bank i := ![bank142 5419, bank156 5419, bank156 6858, bank192 6858, bank193 6858, bank204 9763, bank228 13899, bank250 19788, bank341 57109, bank378 91474, bank354 81311] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304368
  seedFloor := 37

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank192 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank250 19788
    · exact Checkpoint.EarlyJoinRanks.rank341 57109
    · exact Checkpoint.EarlyJoinRanks.rank378 91474
    · exact Checkpoint.EarlyJoinRanks.rank354 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover219⟩
    · exact ⟨_, cover220⟩
    · exact ⟨_, cover221⟩
    · exact ⟨_, cover222⟩
    · exact ⟨_, cover223⟩
    · exact ⟨_, cover224⟩
    · exact ⟨_, cover225⟩
    · exact ⟨_, cover226⟩
    · exact ⟨_, cover227⟩
    · exact ⟨_, cover229⟩
    · exact ⟨_, cover228⟩

def price : EarlyPrice := ⟨2, 37, 10, 65/100, 60/100, ![1317576494264, 191172257000, 45372083400, 1226295000], 1000337769128717⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons18


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons19
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,38⟩
  bank i := ![bank142 4817, bank155 5419, bank156 6096, bank193 6096, bank192 6858, bank193 8679, bank204 8679, bank228 12355, bank243 15636, bank268 28173, bank353 72277] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 25, 50, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304146
  seedFloor := 38

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank155 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank193 6096
    · exact Checkpoint.EarlyJoinRanks.rank192 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 8679
    · exact Checkpoint.EarlyJoinRanks.rank228 12355
    · exact Checkpoint.EarlyJoinRanks.rank243 15636
    · exact Checkpoint.EarlyJoinRanks.rank268 28173
    · exact Checkpoint.EarlyJoinRanks.rank353 72277
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover204⟩
    · exact ⟨_, cover205⟩
    · exact ⟨_, cover206⟩
    · exact ⟨_, cover207⟩
    · exact ⟨_, cover208⟩
    · exact ⟨_, cover209⟩
    · exact ⟨_, cover210⟩
    · exact ⟨_, cover211⟩
    · exact ⟨_, cover212⟩
    · exact ⟨_, cover213⟩
    · exact ⟨_, cover214⟩

def price : EarlyPrice := ⟨2, 38, 10, 65/100, 60/100, ![1069202912456, 139189447996, 31331845104, 824537400], 813749032109491⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons19


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons2
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,21⟩
  bank i := ![bank246 31694, bank245 35655, bank245 40111, bank252 45124, bank245 50764, bank271 57109, bank303 91474, bank348 130242, bank332 375939, bank359 857398, bank387 234698] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 32, 40, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307116
  seedFloor := 21

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank246 31694
    · exact Checkpoint.EarlyJoinRanks.rank245 35655
    · exact Checkpoint.EarlyJoinRanks.rank245 40111
    · exact Checkpoint.EarlyJoinRanks.rank252 45124
    · exact Checkpoint.EarlyJoinRanks.rank245 50764
    · exact Checkpoint.EarlyJoinRanks.rank271 57109
    · exact Checkpoint.EarlyJoinRanks.rank303 91474
    · exact Checkpoint.EarlyJoinRanks.rank348 130242
    · exact Checkpoint.EarlyJoinRanks.rank332 375939
    · exact Checkpoint.EarlyJoinRanks.rank359 857398
    · exact Checkpoint.EarlyJoinRanks.rank387 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover403⟩
    · exact ⟨_, cover404⟩
    · exact ⟨_, cover405⟩
    · exact ⟨_, cover407⟩
    · exact ⟨_, cover406⟩
    · exact ⟨_, cover408⟩
    · exact ⟨_, cover409⟩
    · exact ⟨_, cover410⟩
    · exact ⟨_, cover411⟩
    · exact ⟨_, cover412⟩
    · exact ⟨_, cover413⟩

def price : EarlyPrice := ⟨2, 21, 10, 80/100, 80/100, ![7009358974496, 395515614152, 25097716640, 1195151000], 8442963153729451⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons2

end Merged_CP_EarlyJoinRescuePlans12

-- merge9 module CP_EarlyJoinCases10
section Merged_CP_EarlyJoinCases10

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons13
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4440,105,1395,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons13.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons13.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 32 32 305390 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons13.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons13.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons13.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons13.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons13.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons13.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons13.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons13.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons13.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 198692823175687537 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons13

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons14
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4412,105,1362,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons14.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons14.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 33 33 305197 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons14.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons14.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons14.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons14.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons14.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons14.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons14.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons14.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons14.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 199501598225820016 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons14

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4385,97,1235,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons15.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons15.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons15.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 34 34 304999 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons15.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons15.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons15.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons15.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons15.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons15.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons15.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons15.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons15.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 196883856218295579 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons15

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4358,89,1168,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons16.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons16.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons16.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 35 35 304795 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons16.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons16.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons16.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons16.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons16.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons16.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons16.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons16.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons16.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 195931195541679181 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons16

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4331,87,1117,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons17.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons17.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons17.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 36 36 304585 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons17.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons17.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons17.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons17.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons17.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons17.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons17.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons17.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons17.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 194817126694117972 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons17

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4306,80,1089,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons18.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons18.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons18.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 37 37 304368 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons18.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons18.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons18.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons18.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons18.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons18.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons18.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons18.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons18.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193803713008125090 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons18

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4273,80,1046,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons19.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons19.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons19.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 38 38 304146 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons19.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons19.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons19.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons19.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons19.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons19.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons19.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons19.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons19.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 193685752979107554 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons19

end Merged_CP_EarlyJoinCases10

-- merge9 module CP_EarlyJoinRescuePlans13
section Merged_CP_EarlyJoinRescuePlans13

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons20
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,39⟩
  bank i := ![bank142 4817, bank157 4817, bank156 5419, bank156 6096, bank193 6096, bank193 7715, bank205 9763, bank233 17590, bank250 22261, bank310 45124, bank365 91474] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 40, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 303918
  seedFloor := 39

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank157 4817
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6096
    · exact Checkpoint.EarlyJoinRanks.rank193 6096
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank205 9763
    · exact Checkpoint.EarlyJoinRanks.rank233 17590
    · exact Checkpoint.EarlyJoinRanks.rank250 22261
    · exact Checkpoint.EarlyJoinRanks.rank310 45124
    · exact Checkpoint.EarlyJoinRanks.rank365 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover193⟩
    · exact ⟨_, cover194⟩
    · exact ⟨_, cover195⟩
    · exact ⟨_, cover196⟩
    · exact ⟨_, cover197⟩
    · exact ⟨_, cover198⟩
    · exact ⟨_, cover199⟩
    · exact ⟨_, cover200⟩
    · exact ⟨_, cover201⟩
    · exact ⟨_, cover202⟩
    · exact ⟨_, cover203⟩

def price : EarlyPrice := ⟨2, 39, 10, 65/100, 70/100, ![1388796778554, 172692907409, 38684808708, 991936400], 884086502744807⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons20


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons21
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,40⟩
  bank i := ![bank142 4282, bank142 4817, bank155 5419, bank157 5419, bank156 6858, bank193 6858, bank205 8679, bank228 13899, bank267 25043, bank325 50764, bank375 115771] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 303684
  seedFloor := 40

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank155 5419
    · exact Checkpoint.EarlyJoinRanks.rank157 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank205 8679
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank267 25043
    · exact Checkpoint.EarlyJoinRanks.rank325 50764
    · exact Checkpoint.EarlyJoinRanks.rank375 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover176⟩
    · exact ⟨_, cover177⟩
    · exact ⟨_, cover178⟩
    · exact ⟨_, cover179⟩
    · exact ⟨_, cover180⟩
    · exact ⟨_, cover181⟩
    · exact ⟨_, cover182⟩
    · exact ⟨_, cover183⟩
    · exact ⟨_, cover184⟩
    · exact ⟨_, cover185⟩
    · exact ⟨_, cover186⟩

def price : EarlyPrice := ⟨2, 40, 10, 65/100, 70/100, ![1802752901494, 214458755192, 47805161980, 1195151000], 961597033951338⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons21


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons3
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,22⟩
  bank i := ![bank227 31694, bank237 31694, bank237 35655, bank246 40111, bank252 45124, bank270 57109, bank316 81311, bank359 185441, bank386 208621, bank359 602179, bank374 234698] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 50, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306989
  seedFloor := 22

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank227 31694
    · exact Checkpoint.EarlyJoinRanks.rank237 31694
    · exact Checkpoint.EarlyJoinRanks.rank237 35655
    · exact Checkpoint.EarlyJoinRanks.rank246 40111
    · exact Checkpoint.EarlyJoinRanks.rank252 45124
    · exact Checkpoint.EarlyJoinRanks.rank270 57109
    · exact Checkpoint.EarlyJoinRanks.rank316 81311
    · exact Checkpoint.EarlyJoinRanks.rank359 185441
    · exact Checkpoint.EarlyJoinRanks.rank386 208621
    · exact Checkpoint.EarlyJoinRanks.rank359 602179
    · exact Checkpoint.EarlyJoinRanks.rank374 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover392⟩
    · exact ⟨_, cover393⟩
    · exact ⟨_, cover394⟩
    · exact ⟨_, cover395⟩
    · exact ⟨_, cover396⟩
    · exact ⟨_, cover397⟩
    · exact ⟨_, cover398⟩
    · exact ⟨_, cover399⟩
    · exact ⟨_, cover402⟩
    · exact ⟨_, cover400⟩
    · exact ⟨_, cover401⟩

def price : EarlyPrice := ⟨2, 22, 10, 80/100, 80/100, ![5157328925655, 299098408895, 25778979450, 1171793000], 6366238848189443⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons3


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons4
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,23⟩
  bank i := ![bank228 25043, bank237 25043, bank245 31694, bank245 35655, bank252 40111, bank253 45124, bank271 57109, bank333 102908, bank387 164837, bank359 422931, bank371 3000000] i
  reserve i := ![0, 1, 3, 4, 6, 8, 13, 32, 65, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306855
  seedFloor := 23

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank228 25043
    · exact Checkpoint.EarlyJoinRanks.rank237 25043
    · exact Checkpoint.EarlyJoinRanks.rank245 31694
    · exact Checkpoint.EarlyJoinRanks.rank245 35655
    · exact Checkpoint.EarlyJoinRanks.rank252 40111
    · exact Checkpoint.EarlyJoinRanks.rank253 45124
    · exact Checkpoint.EarlyJoinRanks.rank271 57109
    · exact Checkpoint.EarlyJoinRanks.rank333 102908
    · exact Checkpoint.EarlyJoinRanks.rank387 164837
    · exact Checkpoint.EarlyJoinRanks.rank359 422931
    · exact Checkpoint.EarlyJoinRanks.rank371 3000000
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover381⟩
    · exact ⟨_, cover382⟩
    · exact ⟨_, cover383⟩
    · exact ⟨_, cover384⟩
    · exact ⟨_, cover385⟩
    · exact ⟨_, cover386⟩
    · exact ⟨_, cover387⟩
    · exact ⟨_, cover388⟩
    · exact ⟨_, cover390⟩
    · exact ⟨_, cover389⟩
    · exact ⟨_, cover391⟩

def price : EarlyPrice := ⟨2, 23, 10, 80/100, 70/100, ![26861211000000, 1249226793171, 27487972590, 1195151000], 12629646278472171⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons4


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons5
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,24⟩
  bank i := ![bank228 19788, bank237 22261, bank237 25043, bank246 28173, bank253 35655, bank271 45124, bank333 81311, bank359 264035, bank374 146522, bank371 857398, bank359 264035] i
  reserve i := ![0, 1, 2, 4, 8, 13, 32, 65, 65, 85, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306716
  seedFloor := 24

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank228 19788
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank237 25043
    · exact Checkpoint.EarlyJoinRanks.rank246 28173
    · exact Checkpoint.EarlyJoinRanks.rank253 35655
    · exact Checkpoint.EarlyJoinRanks.rank271 45124
    · exact Checkpoint.EarlyJoinRanks.rank333 81311
    · exact Checkpoint.EarlyJoinRanks.rank359 264035
    · exact Checkpoint.EarlyJoinRanks.rank374 146522
    · exact Checkpoint.EarlyJoinRanks.rank371 857398
    · exact Checkpoint.EarlyJoinRanks.rank359 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover371⟩
    · exact ⟨_, cover372⟩
    · exact ⟨_, cover373⟩
    · exact ⟨_, cover374⟩
    · exact ⟨_, cover375⟩
    · exact ⟨_, cover376⟩
    · exact ⟨_, cover377⟩
    · exact ⟨_, cover378⟩
    · exact ⟨_, cover379⟩
    · exact ⟨_, cover380⟩
    · exact ⟨_, cover378⟩

def price : EarlyPrice := ⟨2, 24, 10, 75/100, 70/100, ![8010695235940, 418647782890, 23806040440, 991936400], 5438776712591874⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons5


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons6
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,25⟩
  bank i := ![bank222 19788, bank228 19788, bank237 19788, bank237 22261, bank237 25043, bank246 28173, bank253 35655, bank304 50764, bank333 91474, bank371 297039, bank385 164837] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 40, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306571
  seedFloor := 25

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank222 19788
    · exact Checkpoint.EarlyJoinRanks.rank228 19788
    · exact Checkpoint.EarlyJoinRanks.rank237 19788
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank237 25043
    · exact Checkpoint.EarlyJoinRanks.rank246 28173
    · exact Checkpoint.EarlyJoinRanks.rank253 35655
    · exact Checkpoint.EarlyJoinRanks.rank304 50764
    · exact Checkpoint.EarlyJoinRanks.rank333 91474
    · exact Checkpoint.EarlyJoinRanks.rank371 297039
    · exact Checkpoint.EarlyJoinRanks.rank385 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover360⟩
    · exact ⟨_, cover361⟩
    · exact ⟨_, cover362⟩
    · exact ⟨_, cover363⟩
    · exact ⟨_, cover364⟩
    · exact ⟨_, cover365⟩
    · exact ⟨_, cover366⟩
    · exact ⟨_, cover367⟩
    · exact ⟨_, cover368⟩
    · exact ⟨_, cover369⟩
    · exact ⟨_, cover370⟩

def price : EarlyPrice := ⟨2, 25, 10, 75/100, 70/100, ![2890879491597, 204035972509, 29878231610, 1195151000], 3442840565187010⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons6

end Merged_CP_EarlyJoinRescuePlans13

-- merge9 module CP_EarlyJoinCases11
section Merged_CP_EarlyJoinCases11

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4773,177,4532,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons2.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons2.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 21 21 307116 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons2.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons2.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons2.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons2.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons2.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons2.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons2.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons2.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 225462939118538794 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons2

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4248,73,999,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons20.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons20.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons20.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 39 39 303918 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons20.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons20.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons20.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons20.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons20.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons20.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons20.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons20.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons20.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 191967722554612578 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons20

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4223,69,969,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons21.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons21.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons21.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 40 40 303684 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons21.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons21.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons21.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons21.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons21.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons21.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons21.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons21.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons21.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 191016160285901382 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons21

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4906,177,4164,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons3.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons3.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 22 22 306989 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons3.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons3.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons3.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons3.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons3.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons3.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons3.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons3.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223462954008739049 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons3

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4716,163,3567,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons4.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons4.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons4.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 23 23 306855 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons4.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons4.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons4.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons4.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons4.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons4.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons4.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons4.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons4.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 218949596257640755 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons4

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4684,163,3146,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons5.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons5.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons5.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 24 24 306716 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons5.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons5.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons5.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons5.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons5.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons5.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons5.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons5.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons5.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 215818460006796187 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons5

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4652,163,2809,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons6.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons6.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons6.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 25 25 306571 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons6.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons6.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons6.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons6.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons6.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons6.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons6.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons6.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons6.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 213949916543148747 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons6

end Merged_CP_EarlyJoinCases11

-- merge9 module CP_EarlyJoinMainPlans18
section Merged_CP_EarlyJoinMainPlans18

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.QuarticIntervals0
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 14, 18, 21, 21, 41, 30, 41, 76, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank30 1953, bank40 2218, bank54 2755, bank68 3168, bank90 3666, bank84 5564, bank127 3592, bank152 6378, bank168 4492, bank125 29117, bank188 40375, bank212 10770, bank177 92547, bank173 184768, bank169 292467] i
  head := src1549
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15672, 161380, 743838, 3330327],
    ![25417/2, 236789/2, 537617, 2411809],
    ![54680/9, 516070/9, 537617, 2411448],
    ![29433/8, 139003/4, 2517752/9, 3470144/3],
    ![63824/25, 598218/25, 408177/2, 3814209/4],
    ![72196/49, 677252/49, 3054664/25, 4919524/9],
    ![89110/121, 836510/121, 3792076/49, 15604320/49],
    ![89110/121, 836510/121, 3792076/49, 15604320/49],
    ![254616/361, 2311272/361, 3050112/49, 13439556/49],
    ![63754/121, 2311272/361, 3050112/49, 13439556/49],
    ![63754/121, 670580/121, 2921456/49, 201601],
    ![63754/121, 8256528/1681, 2319858/49, 9031248/49],
    ![63754/121, 8256528/1681, 2319858/49, 8480896/49],
    ![675632/1681, 8256528/1681, 2319858/49, 8480896/49],
    ![486507/1369, 8256528/1681, 2319858/49, 8480896/49],
    ![486507/1369, 6048819/1369, 6865875/169, 47445440/289],
    ![935333/2738, 6048819/1369, 6865875/169, 47445440/289],
    ![461692/1369, 6048819/1369, 6865875/169, 47445440/289],
    ![459151/1369, 6048819/1369, 6865875/169, 47445440/289]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 8, 7, 0, 1, 14, 14, 0, 0, 0, 10, 1, 0, 0, 0, 3, 0, 0, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 26 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5664, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1549⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_14_68_3168
    · exact Checkpoint.EarlyJoinFreeRows.free_18_90_3666
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_21_127_3592
    · exact Checkpoint.EarlyJoinFreeRows.free_41_152_6378
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_125_29117
    · exact Checkpoint.EarlyJoinFreeRows.free_76_188_40375
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_177_92547
    · exact Checkpoint.EarlyJoinFreeRows.free_76_173_184768
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [312369428, 312321291, 310582973, 311818578, 310880062, 310226033, 149404041, 149310446, 149307550, 149399334, 78104594, 93450520, 60294637, 93264841, 93468242, 99853536, 130083661, 165598540, 229106458], [1127356, 1127602, 1136498, 1130175, 1134977, 1138324, 2577498, 2579055, 2579103, 2577576, 5118206, 4242502, 6686912, 4251868, 4241608, 3961927, 2988179, 2308169, 1620428],
  ![121614290035560, 1612303922492, 206195812200, 5058325860], 167934552332399633⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 14, 12, 18, 12, 12, 11, 8, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals0


namespace Lower6960.EarlyJoinMainCases.QuarticIntervals1
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank115 3521, bank92 5432, bank140 3997, bank130 22726, bank164 6138, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1550
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 160609, 738157, 3373585],
    ![25417/2, 232127/2, 527033, 2411809],
    ![54680/9, 505990/9, 527033, 2304159],
    ![29433/8, 68147/2, 2468864/9, 3315752/3],
    ![5710/3, 103495/6, 703551/4, 2788533/4],
    ![18775/16, 353595/32, 3196512/25, 13037508/25],
    ![86808/121, 75858/11, 3753420/49, 8242641/25],
    ![73478/121, 75858/11, 3753420/49, 8242641/25],
    ![73478/121, 815372/121, 3662572/49, 13724832/49],
    ![73478/121, 815372/121, 3446640/49, 13724832/49],
    ![73478/121, 815372/121, 3446640/49, 13724832/49],
    ![73478/121, 815372/121, 3446640/49, 9628609/36],
    ![73478/121, 2441900/441, 897855/16, 1361118/7],
    ![73478/121, 2441900/441, 897855/16, 1361118/7],
    ![73478/121, 2441900/441, 897855/16, 1361118/7],
    ![33463/82, 2441900/441, 897855/16, 1361118/7],
    ![33463/82, 8092128/1681, 2272446/49, 8304714/49],
    ![33463/82, 5922252/1369, 6865875/169, 12888100/81],
    ![481425/1369, 5922252/1369, 6865875/169, 12888100/81],
    ![462882/1369, 5922252/1369, 6865875/169, 12888100/81],
    ![459151/1369, 5922252/1369, 6865875/169, 12888100/81]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 30 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5412, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1550⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [305902360, 304802763, 305561139, 305664996, 304414993, 304778544, 305661345, 304833414, 163955059, 163955138, 163955797, 163822679, 58931745, 81498679, 74330152, 74251148, 91595014, 91608080, 118888003, 165463173, 228802845], [1160449, 1166076, 1162195, 1161664, 1168060, 1166200, 1161682, 1165919, 2335502, 2335500, 2335489, 2337703, 6843831, 4894339, 5383447, 5389728, 4336096, 4335437, 3295500, 2310420, 1622925],
  ![121453126182900, 1612631784120, 205922560500, 5158529810], 164669259760870562⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 18, 13, 15, 15, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals1


namespace Lower6960.EarlyJoinMainCases.QuarticIntervals2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 18, 14, 18, 21, 21, 30, 41, 41, 76, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank65 3612, bank69 4787, bank82 2965, bank104 3359, bank137 3540, bank114 3710, bank168 4492, bank131 21237, bank161 6246, bank214 10456, bank190 37026, bank179 76613, bank174 148759, bank169 292467] i
  head := src1551
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![15845, 158523, 730701, 3268911],
    ![25417/2, 455559/4, 521808, 2411809],
    ![54680/9, 165530/3, 521808, 8816431/4],
    ![29433/8, 535071/16, 807758/3, 9515326/9],
    ![64334/25, 570569/25, 204050, 3705625/4],
    ![17323/9, 610657/36, 2749287/16, 10555903/16],
    ![18775/16, 694265/64, 3138467/25, 12471393/25],
    ![89110/121, 804855/121, 3648898/49, 303601],
    ![89110/121, 804855/121, 3648898/49, 303601],
    ![221128/361, 804855/121, 3446640/49, 303601],
    ![221128/361, 804855/121, 3446640/49, 303601],
    ![221128/361, 2218876/361, 3090280/49, 11282881/49],
    ![221128/361, 646388/121, 2841885/49, 9163290/49],
    ![221128/361, 58024/11, 5499213/98, 9163290/49],
    ![221128/361, 58024/11, 5499213/98, 20178064/121],
    ![688141/1681, 58024/11, 5499213/98, 20178064/121],
    ![688141/1681, 7912596/1681, 8896211/196, 20178064/121],
    ![688141/1681, 5792346/1369, 104230987/2601, 109327936/729],
    ![489643/1369, 5792346/1369, 104230987/2601, 109327936/729],
    ![470505/1369, 5792346/1369, 104230987/2601, 109327936/729],
    ![462882/1369, 5792346/1369, 104230987/2601, 109327936/729],
    ![459151/1369, 5792346/1369, 104230987/2601, 109327936/729]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 0, 8, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 34 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5177, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1551⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_18_104_3359
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_21_114_3710
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_190_37026
    · exact Checkpoint.EarlyJoinFreeRows.free_76_179_76613
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [301679581, 301333188, 299406335, 300849015, 300034565, 300181871, 300437441, 129714449, 129037580, 129280863, 127934186, 127417410, 68525359, 100245077, 63868360, 59336897, 88683276, 88686852, 92918911, 116643406, 164405171, 227993477], [1182058, 1183830, 1193691, 1186308, 1190476, 1189722, 1188414, 2996276, 3011700, 3005785, 3042553, 3057003, 5859794, 3945398, 6302037, 6797183, 4482966, 4482786, 4269317, 3358263, 2328016, 1629581],
  ![121023497461140, 1613505895888, 205194129300, 5333257510], 161371152872641440⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 9, 8, 9, 9, 16, 11, 17, 18, 12, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals2


namespace Lower6960.EarlyJoinMainCases.QuarticIntervals3
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 21, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank113 3716, bank138 3813, bank144 4704, bank131 21237, bank164 6138, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1552
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 158609, 729394, 3291536],
    ![25417/2, 447567/4, 521808, 2411809],
    ![54680/9, 162650/3, 521808, 8448583/4],
    ![29433/8, 525783/16, 793790/3, 9118318/9],
    ![5710/3, 149605/9, 1356139/8, 10224621/16],
    ![18775/16, 682385/64, 617023/5, 11951049/25],
    ![86808/121, 73234/11, 3625336/49, 8242641/25],
    ![73478/121, 73234/11, 3625336/49, 8242641/25],
    ![73478/121, 783351/121, 3520507/49, 6431296/25],
    ![73478/121, 783351/121, 3446640/49, 6431296/25],
    ![73478/121, 783351/121, 3446640/49, 6431296/25],
    ![73478/121, 783351/121, 3446640/49, 254446],
    ![73478/121, 626507/121, 2689509/49, 9217538/49],
    ![73478/121, 626507/121, 2689509/49, 9217538/49],
    ![73478/121, 1538869/300, 6256320/121, 4375602/25],
    ![688141/1681, 1538869/300, 6256320/121, 4375602/25],
    ![688141/1681, 7765604/1681, 311685/7, 13533608/81],
    ![688141/1681, 5680458/1369, 6014099/153, 90776378/625],
    ![481425/1369, 5680458/1369, 6014099/153, 90776378/625],
    ![462882/1369, 5680458/1369, 6014099/153, 90776378/625],
    ![459151/1369, 5680458/1369, 6014099/153, 90776378/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 38 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4961, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1552⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [297535972, 297359944, 295907052, 297159107, 296532082, 296008603, 295907211, 302139850, 161061189, 160916332, 161031887, 161065120, 82059243, 82042919, 68458490, 68476484, 91654113, 91595608, 116574538, 163149708, 227036044], [1203262, 1204162, 1211597, 1205190, 1208399, 1211077, 1211596, 1179703, 2383629, 2386038, 2384117, 2383564, 4861043, 4862013, 5865856, 5864224, 4333115, 4336066, 3360189, 2348895, 1637455],
  ![120515272876080, 1614540300956, 204332439600, 5158494110], 159464201936715420⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 16, 16, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals3


namespace Lower6960.EarlyJoinMainCases.QuarticIntervals4
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 15, 14, 20, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank39 1983, bank46 2247, bank55 2427, bank53 2871, bank65 3612, bank82 2965, bank87 4698, bank105 3304, bank137 3540, bank144 4704, bank131 21237, bank164 6138, bank214 10456, bank186 46700, bank175 125592, bank169 292467] i
  head := src1553
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15974, 156708, 720671, 3129300],
    ![25417/2, 442017/4, 521808, 2411809],
    ![54680/9, 53550, 521808, 8193133/4],
    ![29433/8, 519333/16, 784090/3, 8842618/9],
    ![64334/25, 553367/25, 204050, 3705625/4],
    ![11819/6, 293641/18, 2651839/16, 9540213/16],
    ![2483/2, 165257/16, 2995166/25, 10810317/25],
    ![45497/50, 734927/100, 361623/4, 3892099/12],
    ![86808/121, 795974/121, 3582736/49, 3892099/12],
    ![86808/121, 795974/121, 3582736/49, 3892099/12],
    ![86808/121, 795974/121, 3582736/49, 2852923/10],
    ![27452/49, 279442/49, 467451/8, 272484],
    ![27452/49, 279442/49, 467451/8, 1986943/9],
    ![27452/49, 622964/121, 2737575/49, 8515470/49],
    ![27452/49, 1516519/300, 20492409/400, 4243302/25],
    ![688141/1681, 1516519/300, 20492409/400, 4243302/25],
    ![688141/1681, 7657004/1681, 2151645/49, 13124408/81],
    ![688141/1681, 5602758/1369, 100856833/2601, 88031678/625],
    ![481425/1369, 5602758/1369, 100856833/2601, 88031678/625],
    ![929061/2738, 5602758/1369, 100856833/2601, 88031678/625],
    ![459151/1369, 5602758/1369, 100856833/2601, 88031678/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 3, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 0, 7, 0, 0, 8, 8, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 41 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4811, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1553⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_39_1983
    · exact Checkpoint.EarlyJoinFreeRows.free_7_46_2247
    · exact Checkpoint.EarlyJoinFreeRows.free_9_55_2427
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_20_87_4698
    · exact Checkpoint.EarlyJoinFreeRows.free_18_105_3304
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [293703200, 293120772, 292630037, 292615054, 292793544, 293182102, 293718789, 220000000, 147343005, 147345410, 147219505, 146920865, 147117200, 94617548, 66588137, 75779345, 86987117, 87064495, 107555739, 162630037, 226371160], [1222875, 1225855, 1228366, 1228443, 1227530, 1225541, 1222795, 1695320, 2611775, 2611735, 2613829, 2618925, 2615530, 4183636, 6035398, 5278839, 4568522, 4564619, 3663881, 2357538, 1642923],
  ![120162339151200, 1615258814840, 203734044000, 5435040590], 156580386008795939⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 5, 7, 7, 7, 8, 7, 12, 16, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals4


namespace Lower6960.EarlyJoinMainCases.QuarticIntervals5
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 10, 15, 14, 18, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank43 2152, bank50 2450, bank54 2755, bank61 2536, bank70 3511, bank85 2903, bank76 4276, bank113 3716, bank140 3997, bank165 6130, bank126 26574, bank199 9241, bank216 10294, bank183 54742, bank174 148759, bank169 292467] i
  head := src1554
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![16028, 155910, 718633, 3089451],
    ![25417/2, 217623/2, 521808, 2411809],
    ![54680/9, 158210/3, 521808, 1970371],
    ![29433/8, 63933/2, 772256/3, 8506264/9],
    ![64334/25, 544766/25, 204050, 3705625/4],
    ![73988/49, 615752/49, 1050176/9, 4631104/9],
    ![81680/81, 694180/81, 782926/9, 1500625/4],
    ![89110/121, 769170/121, 3487492/49, 303601],
    ![89110/121, 759708/121, 3415612/49, 6431296/25],
    ![89110/121, 759708/121, 3415612/49, 6431296/25],
    ![89110/121, 759708/121, 3415612/49, 6431296/25],
    ![230520/361, 2240600/361, 3224104/49, 6431296/25],
    ![230520/361, 607526/121, 372180/7, 8598824/49],
    ![230520/361, 607526/121, 372180/7, 8598824/49],
    ![984976/1681, 7537584/1681, 657136/15, 113478560/729],
    ![1355575/3362, 7537584/1681, 657136/15, 113478560/729],
    ![1355575/3362, 5502220/1323, 21050998/529, 21383674/147],
    ![1355575/3362, 5508363/1369, 33034736/867, 26491609/196],
    ![954471/2738, 5508363/1369, 33034736/867, 26491609/196],
    ![462882/1369, 5508363/1369, 33034736/867, 26491609/196],
    ![459151/1369, 5508363/1369, 33034736/867, 26491609/196]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 8, 8, 0, 0, 0, 0, 1, 1, 14, 15, 1, 0, 0, 0, 0, 3, 22, 24, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 4 45 514639 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 4628, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1554⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_6_43_2152
    · exact Checkpoint.EarlyJoinFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_15_70_3511
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_18_76_4276
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_216_10294
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [290203014, 290116218, 289618583, 289907164, 290078075, 289463400, 290017662, 294620954, 160253510, 160263680, 160274431, 160113907, 85867206, 80045799, 56158550, 78103578, 90570474, 90835054, 114155029, 161185441, 225538278], [1240786, 1241230, 1243776, 1242300, 1241425, 1244571, 1241734, 1218178, 2397062, 2396893, 2396714, 2399384, 4634866, 4984104, 7192705, 5118276, 4387774, 4374429, 3434728, 2381563, 1649773],
  ![119720228727960, 1616158154892, 202984450200, 5220009970], 154475153047254224⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 14, 19, 14, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.QuarticIntervals5

end Merged_CP_EarlyJoinMainPlans18

-- merge9 module CP_EarlyJoinRescuePlans14
section Merged_CP_EarlyJoinRescuePlans14

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons7
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,26⟩
  bank i := ![bank222 15636, bank228 15636, bank228 17590, bank222 19788, bank237 19788, bank246 28173, bank253 35655, bank333 72277, bank383 264035, bank385 130242, bank372 164837] i
  reserve i := ![0, 1, 2, 1, 4, 8, 13, 40, 110, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306420
  seedFloor := 26

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank222 15636
    · exact Checkpoint.EarlyJoinRanks.rank228 15636
    · exact Checkpoint.EarlyJoinRanks.rank228 17590
    · exact Checkpoint.EarlyJoinRanks.rank222 19788
    · exact Checkpoint.EarlyJoinRanks.rank237 19788
    · exact Checkpoint.EarlyJoinRanks.rank246 28173
    · exact Checkpoint.EarlyJoinRanks.rank253 35655
    · exact Checkpoint.EarlyJoinRanks.rank333 72277
    · exact Checkpoint.EarlyJoinRanks.rank383 264035
    · exact Checkpoint.EarlyJoinRanks.rank385 130242
    · exact Checkpoint.EarlyJoinRanks.rank372 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover349⟩
    · exact ⟨_, cover351⟩
    · exact ⟨_, cover352⟩
    · exact ⟨_, cover350⟩
    · exact ⟨_, cover353⟩
    · exact ⟨_, cover354⟩
    · exact ⟨_, cover355⟩
    · exact ⟨_, cover356⟩
    · exact ⟨_, cover359⟩
    · exact ⟨_, cover358⟩
    · exact ⟨_, cover357⟩

def price : EarlyPrice := ⟨2, 26, 10, 70/100, 70/100, ![2672460880560, 212942372428, 31073361120, 1195151000], 2981615035320855⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons7


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons8
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,27⟩
  bank i := ![bank222 12355, bank228 13899, bank228 15636, bank228 17590, bank228 19788, bank237 22261, bank246 28173, bank271 40111, bank316 50764, bank360 91474, bank383 164837] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 32, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306263
  seedFloor := 27

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 15636
    · exact Checkpoint.EarlyJoinRanks.rank228 17590
    · exact Checkpoint.EarlyJoinRanks.rank228 19788
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank246 28173
    · exact Checkpoint.EarlyJoinRanks.rank271 40111
    · exact Checkpoint.EarlyJoinRanks.rank316 50764
    · exact Checkpoint.EarlyJoinRanks.rank360 91474
    · exact Checkpoint.EarlyJoinRanks.rank383 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover336⟩
    · exact ⟨_, cover337⟩
    · exact ⟨_, cover338⟩
    · exact ⟨_, cover339⟩
    · exact ⟨_, cover340⟩
    · exact ⟨_, cover341⟩
    · exact ⟨_, cover342⟩
    · exact ⟨_, cover343⟩
    · exact ⟨_, cover344⟩
    · exact ⟨_, cover345⟩
    · exact ⟨_, cover346⟩

def price : EarlyPrice := ⟨2, 27, 10, 75/100, 70/100, ![1732586541996, 178561255864, 32268487560, 1195151000], 2334111065895828⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons8


namespace Lower6960.EarlyJoinRescueData.QuadraticSingletons9
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,28⟩
  bank i := ![bank204 12355, bank222 12355, bank222 13899, bank228 13899, bank228 15636, bank237 17590, bank246 22261, bank253 31694, bank313 57109, bank346 102908, bank383 130242] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306100
  seedFloor := 28

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank204 12355
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 15636
    · exact Checkpoint.EarlyJoinRanks.rank237 17590
    · exact Checkpoint.EarlyJoinRanks.rank246 22261
    · exact Checkpoint.EarlyJoinRanks.rank253 31694
    · exact Checkpoint.EarlyJoinRanks.rank313 57109
    · exact Checkpoint.EarlyJoinRanks.rank346 102908
    · exact Checkpoint.EarlyJoinRanks.rank383 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover325⟩
    · exact ⟨_, cover326⟩
    · exact ⟨_, cover327⟩
    · exact ⟨_, cover328⟩
    · exact ⟨_, cover329⟩
    · exact ⟨_, cover330⟩
    · exact ⟨_, cover331⟩
    · exact ⟨_, cover332⟩
    · exact ⟨_, cover333⟩
    · exact ⟨_, cover334⟩
    · exact ⟨_, cover335⟩

def price : EarlyPrice := ⟨2, 28, 10, 70/100, 70/100, ![1419663978642, 169330098083, 33463617070, 1195151000], 1992148710519319⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuadraticSingletons9


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,29⟩
  bank i := ![bank142 7715, bank156 7715, bank156 8679, bank193 12355, bank227 19788, bank267 45124, bank297 208621, bank378 130242, bank362 1085143, bank378 130242, bank365 164837] i
  reserve i := ![0, 1, 2, 6, 16, 50, 85, 190, 245, 190, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 26

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank142 7715
    · exact Checkpoint.EarlyJoinRanks.rank156 7715
    · exact Checkpoint.EarlyJoinRanks.rank156 8679
    · exact Checkpoint.EarlyJoinRanks.rank193 12355
    · exact Checkpoint.EarlyJoinRanks.rank227 19788
    · exact Checkpoint.EarlyJoinRanks.rank267 45124
    · exact Checkpoint.EarlyJoinRanks.rank297 208621
    · exact Checkpoint.EarlyJoinRanks.rank378 130242
    · exact Checkpoint.EarlyJoinRanks.rank362 1085143
    · exact Checkpoint.EarlyJoinRanks.rank378 130242
    · exact Checkpoint.EarlyJoinRanks.rank365 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1274⟩
    · exact ⟨_, cover1275⟩
    · exact ⟨_, cover1276⟩
    · exact ⟨_, cover1277⟩
    · exact ⟨_, cover1278⟩
    · exact ⟨_, cover1279⟩
    · exact ⟨_, cover1280⟩
    · exact ⟨_, cover1282⟩
    · exact ⟨_, cover1283⟩
    · exact ⟨_, cover1282⟩
    · exact ⟨_, cover1281⟩

def price : EarlyPrice := ⟨4, 29, 10, 75/100, 70/100, ![12250715387642, 1369232494893, 35561906100, 3678837750], 3776049027964174⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals0


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,33⟩
  bank i := ![bank134 6858, bank142 6858, bank156 7715, bank192 9763, bank205 9763, bank229 13899, bank249 28173, bank324 72277, bank308 164837, bank365 115771, bank362 422931] i
  reserve i := ![0, 1, 3, 6, 8, 16, 40, 110, 110, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 30

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 6858
    · exact Checkpoint.EarlyJoinRanks.rank142 6858
    · exact Checkpoint.EarlyJoinRanks.rank156 7715
    · exact Checkpoint.EarlyJoinRanks.rank192 9763
    · exact Checkpoint.EarlyJoinRanks.rank205 9763
    · exact Checkpoint.EarlyJoinRanks.rank229 13899
    · exact Checkpoint.EarlyJoinRanks.rank249 28173
    · exact Checkpoint.EarlyJoinRanks.rank324 72277
    · exact Checkpoint.EarlyJoinRanks.rank308 164837
    · exact Checkpoint.EarlyJoinRanks.rank365 115771
    · exact Checkpoint.EarlyJoinRanks.rank362 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1286⟩
    · exact ⟨_, cover1287⟩
    · exact ⟨_, cover1288⟩
    · exact ⟨_, cover1289⟩
    · exact ⟨_, cover1290⟩
    · exact ⟨_, cover1291⟩
    · exact ⟨_, cover1292⟩
    · exact ⟨_, cover1294⟩
    · exact ⟨_, cover1293⟩
    · exact ⟨_, cover1295⟩
    · exact ⟨_, cover1296⟩

def price : EarlyPrice := ⟨4, 33, 10, 70/100, 70/100, ![5433252875115, 609901615890, 32733302420, 2975770980], 1983407030366433⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals1


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals2
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,37⟩
  bank i := ![bank134 4817, bank141 5419, bank142 6096, bank142 6858, bank155 6858, bank193 8679, bank224 19788, bank264 40111, bank375 115771, bank363 164837, bank352 102908] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 245, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 34

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank134 4817
    · exact Checkpoint.EarlyJoinRanks.rank141 5419
    · exact Checkpoint.EarlyJoinRanks.rank142 6096
    · exact Checkpoint.EarlyJoinRanks.rank142 6858
    · exact Checkpoint.EarlyJoinRanks.rank155 6858
    · exact Checkpoint.EarlyJoinRanks.rank193 8679
    · exact Checkpoint.EarlyJoinRanks.rank224 19788
    · exact Checkpoint.EarlyJoinRanks.rank264 40111
    · exact Checkpoint.EarlyJoinRanks.rank375 115771
    · exact Checkpoint.EarlyJoinRanks.rank363 164837
    · exact Checkpoint.EarlyJoinRanks.rank352 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1299⟩
    · exact ⟨_, cover1300⟩
    · exact ⟨_, cover1301⟩
    · exact ⟨_, cover1302⟩
    · exact ⟨_, cover1303⟩
    · exact ⟨_, cover1304⟩
    · exact ⟨_, cover1305⟩
    · exact ⟨_, cover1306⟩
    · exact ⟨_, cover1309⟩
    · exact ⟨_, cover1308⟩
    · exact ⟨_, cover1307⟩

def price : EarlyPrice := ⟨4, 37, 10, 70/100, 70/100, ![2374285114732, 321569030305, 44219776520, 3585406950], 1331450038272974⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals2

end Merged_CP_EarlyJoinRescuePlans14

-- merge9 module CP_EarlyJoinRescuePlans15
section Merged_CP_EarlyJoinRescuePlans15

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.QuarticIntervals3
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,40⟩
  bank i := ![bank101 4817, bank133 4817, bank134 5419, bank142 6096, bank155 6858, bank192 8679, bank222 12355, bank242 19788, bank265 28173, bank323 72277, bank363 102908] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 40, 65, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 38

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 4817
    · exact Checkpoint.EarlyJoinRanks.rank133 4817
    · exact Checkpoint.EarlyJoinRanks.rank134 5419
    · exact Checkpoint.EarlyJoinRanks.rank142 6096
    · exact Checkpoint.EarlyJoinRanks.rank155 6858
    · exact Checkpoint.EarlyJoinRanks.rank192 8679
    · exact Checkpoint.EarlyJoinRanks.rank222 12355
    · exact Checkpoint.EarlyJoinRanks.rank242 19788
    · exact Checkpoint.EarlyJoinRanks.rank265 28173
    · exact Checkpoint.EarlyJoinRanks.rank323 72277
    · exact Checkpoint.EarlyJoinRanks.rank363 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1310⟩
    · exact ⟨_, cover1311⟩
    · exact ⟨_, cover1312⟩
    · exact ⟨_, cover1313⟩
    · exact ⟨_, cover1314⟩
    · exact ⟨_, cover1315⟩
    · exact ⟨_, cover1316⟩
    · exact ⟨_, cover1317⟩
    · exact ⟨_, cover1318⟩
    · exact ⟨_, cover1319⟩
    · exact ⟨_, cover1320⟩

def price : EarlyPrice := ⟨4, 40, 10, 65/100, 60/100, ![1602453944312, 259707267020, 40720032110, 3054019275], 1010916235897370⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals3


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals4
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,44⟩
  bank i := ![bank101 3807, bank135 3807, bank135 4282, bank134 5419, bank141 5419, bank157 6858, bank201 9763, bank298 31694, bank362 91474, bank337 91474, bank322 57109] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 85, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 41

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank101 3807
    · exact Checkpoint.EarlyJoinRanks.rank135 3807
    · exact Checkpoint.EarlyJoinRanks.rank135 4282
    · exact Checkpoint.EarlyJoinRanks.rank134 5419
    · exact Checkpoint.EarlyJoinRanks.rank141 5419
    · exact Checkpoint.EarlyJoinRanks.rank157 6858
    · exact Checkpoint.EarlyJoinRanks.rank201 9763
    · exact Checkpoint.EarlyJoinRanks.rank298 31694
    · exact Checkpoint.EarlyJoinRanks.rank362 91474
    · exact Checkpoint.EarlyJoinRanks.rank337 91474
    · exact Checkpoint.EarlyJoinRanks.rank322 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1321⟩
    · exact ⟨_, cover1322⟩
    · exact ⟨_, cover1323⟩
    · exact ⟨_, cover1324⟩
    · exact ⟨_, cover1325⟩
    · exact ⟨_, cover1326⟩
    · exact ⟨_, cover1327⟩
    · exact ⟨_, cover1330⟩
    · exact ⟨_, cover1333⟩
    · exact ⟨_, cover1332⟩
    · exact ⟨_, cover1331⟩

def price : EarlyPrice := ⟨4, 44, 10, 65/100, 60/100, ![1566847626490, 261453557385, 43644398980, 2975770980], 1003763162610986⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals4


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals5
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,48⟩
  bank i := ![bank100 3384, bank101 3807, bank134 3807, bank134 4282, bank134 5419, bank142 5419, bank193 7715, bank224 13899, bank248 25043, bank337 64247, bank350 91474] i
  reserve i := ![0, 1, 2, 3, 4, 6, 13, 32, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 45

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank100 3384
    · exact Checkpoint.EarlyJoinRanks.rank101 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 4282
    · exact Checkpoint.EarlyJoinRanks.rank134 5419
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank193 7715
    · exact Checkpoint.EarlyJoinRanks.rank224 13899
    · exact Checkpoint.EarlyJoinRanks.rank248 25043
    · exact Checkpoint.EarlyJoinRanks.rank337 64247
    · exact Checkpoint.EarlyJoinRanks.rank350 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1334⟩
    · exact ⟨_, cover1335⟩
    · exact ⟨_, cover1336⟩
    · exact ⟨_, cover1337⟩
    · exact ⟨_, cover1338⟩
    · exact ⟨_, cover1339⟩
    · exact ⟨_, cover1340⟩
    · exact ⟨_, cover1341⟩
    · exact ⟨_, cover1342⟩
    · exact ⟨_, cover1343⟩
    · exact ⟨_, cover1344⟩

def price : EarlyPrice := ⟨4, 48, 10, 65/100, 70/100, ![1709288286544, 245986171522, 40623485744, 2538981990], 903309453531729⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals5


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals6
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,52⟩
  bank i := ![bank78 3384, bank100 3384, bank101 3807, bank134 4282, bank142 6096, bank194 7715, bank233 13899, bank296 35655, bank350 72277, bank336 57109, bank306 50764] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 49

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank78 3384
    · exact Checkpoint.EarlyJoinRanks.rank100 3384
    · exact Checkpoint.EarlyJoinRanks.rank101 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 6096
    · exact Checkpoint.EarlyJoinRanks.rank194 7715
    · exact Checkpoint.EarlyJoinRanks.rank233 13899
    · exact Checkpoint.EarlyJoinRanks.rank296 35655
    · exact Checkpoint.EarlyJoinRanks.rank350 72277
    · exact Checkpoint.EarlyJoinRanks.rank336 57109
    · exact Checkpoint.EarlyJoinRanks.rank306 50764
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1345⟩
    · exact ⟨_, cover1346⟩
    · exact ⟨_, cover1347⟩
    · exact ⟨_, cover1348⟩
    · exact ⟨_, cover1349⟩
    · exact ⟨_, cover1350⟩
    · exact ⟨_, cover1351⟩
    · exact ⟨_, cover1354⟩
    · exact ⟨_, cover1357⟩
    · exact ⟨_, cover1356⟩
    · exact ⟨_, cover1355⟩

def price : EarlyPrice := ⟨4, 52, 10, 65/100, 60/100, ![1463119717879, 235162535614, 44008775498, 2538981990], 841991758402186⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals6


namespace Lower6960.EarlyJoinRescueData.QuarticIntervals7
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,56⟩
  bank i := ![bank80 2674, bank100 3008, bank100 3384, bank102 3807, bank134 3807, bank134 4817, bank143 4817, bank193 6858, bank218 13899, bank234 17590, bank320 57109] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 32, 50, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514639
  seedFloor := 53

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank80 2674
    · exact Checkpoint.EarlyJoinRanks.rank100 3008
    · exact Checkpoint.EarlyJoinRanks.rank100 3384
    · exact Checkpoint.EarlyJoinRanks.rank102 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 3807
    · exact Checkpoint.EarlyJoinRanks.rank134 4817
    · exact Checkpoint.EarlyJoinRanks.rank143 4817
    · exact Checkpoint.EarlyJoinRanks.rank193 6858
    · exact Checkpoint.EarlyJoinRanks.rank218 13899
    · exact Checkpoint.EarlyJoinRanks.rank234 17590
    · exact Checkpoint.EarlyJoinRanks.rank320 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1358⟩
    · exact ⟨_, cover1359⟩
    · exact ⟨_, cover1360⟩
    · exact ⟨_, cover1361⟩
    · exact ⟨_, cover1362⟩
    · exact ⟨_, cover1363⟩
    · exact ⟨_, cover1364⟩
    · exact ⟨_, cover1365⟩
    · exact ⟨_, cover1366⟩
    · exact ⟨_, cover1367⟩
    · exact ⟨_, cover1368⟩

def price : EarlyPrice := ⟨4, 56, 10, 60/100, 50/100, ![1244998929382, 179622806105, 32962201776, 1765842120], 708123009639309⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.QuarticIntervals7


namespace Lower6960.EarlyJoinRescueData.RepricedHelperCases0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,56⟩
  bank i := ![bank135 3807, bank142 4282, bank142 4817, bank142 5419, bank156 5419, bank157 6858, bank194 8679, bank222 9763, bank234 17590, bank264 31694, bank352 81311] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 41

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank135 3807
    · exact Checkpoint.EarlyJoinRanks.rank142 4282
    · exact Checkpoint.EarlyJoinRanks.rank142 4817
    · exact Checkpoint.EarlyJoinRanks.rank142 5419
    · exact Checkpoint.EarlyJoinRanks.rank156 5419
    · exact Checkpoint.EarlyJoinRanks.rank157 6858
    · exact Checkpoint.EarlyJoinRanks.rank194 8679
    · exact Checkpoint.EarlyJoinRanks.rank222 9763
    · exact Checkpoint.EarlyJoinRanks.rank234 17590
    · exact Checkpoint.EarlyJoinRanks.rank264 31694
    · exact Checkpoint.EarlyJoinRanks.rank352 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1123⟩
    · exact ⟨_, cover1124⟩
    · exact ⟨_, cover1125⟩
    · exact ⟨_, cover1126⟩
    · exact ⟨_, cover1127⟩
    · exact ⟨_, cover1128⟩
    · exact ⟨_, cover1129⟩
    · exact ⟨_, cover1130⟩
    · exact ⟨_, cover1131⟩
    · exact ⟨_, cover1134⟩
    · exact ⟨_, cover1135⟩

def price : EarlyPrice := ⟨3, 56, 10, 60/100, 60/100, ![1772612161778, 225699340125, 47394065252, 1692661182], 1218793348815109⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.RepricedHelperCases0

end Merged_CP_EarlyJoinRescuePlans15

-- merge9 module CP_EarlyJoinCases12
section Merged_CP_EarlyJoinCases12

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4620,153,2442,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons7.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons7.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons7.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 26 26 306420 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons7.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons7.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons7.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons7.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons7.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons7.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons7.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons7.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons7.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 210734532356162406 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons7

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4589,153,2231,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons8.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons8.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 27 27 306263 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons8.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons8.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons8.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons8.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons8.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons8.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons8.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons8.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons8.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209518323793552414 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons8

namespace Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4558,147,1947,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuadraticSingletons9.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons9.plan Lower6960.EarlyJoinRescueData.QuadraticSingletons9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 28 28 306100 :=
  ⟨Lower6960.EarlyJoinMainCases.QuadraticSingletons9.plan, Lower6960.EarlyJoinMainCases.QuadraticSingletons9.price, Lower6960.EarlyJoinMainCases.QuadraticSingletons9.valid, Lower6960.EarlyJoinMainCases.QuadraticSingletons9.priced, Lower6960.EarlyJoinMainCases.QuadraticSingletons9.sources,
   Lower6960.EarlyJoinRescueData.QuadraticSingletons9.plan, Lower6960.EarlyJoinRescueData.QuadraticSingletons9.price, Lower6960.EarlyJoinRescueData.QuadraticSingletons9.sources, Lower6960.EarlyJoinRescueData.QuadraticSingletons9.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207188460613167094 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuadraticSingletons9

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4418,78,1160,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals0.plan Lower6960.EarlyJoinRescueData.QuarticIntervals0.plan Lower6960.EarlyJoinRescueData.QuarticIntervals0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 26 29 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals0.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals0.price, Lower6960.EarlyJoinMainCases.QuarticIntervals0.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals0.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals0.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals0.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals0.price, Lower6960.EarlyJoinRescueData.QuarticIntervals0.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209719249741167049 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals0

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4325,78,1046,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals1.plan Lower6960.EarlyJoinRescueData.QuarticIntervals1.plan Lower6960.EarlyJoinRescueData.QuarticIntervals1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 30 33 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals1.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals1.price, Lower6960.EarlyJoinMainCases.QuarticIntervals1.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals1.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals1.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals1.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals1.price, Lower6960.EarlyJoinRescueData.QuarticIntervals1.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209875415157983549 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals1

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4231,78,932,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals2.plan Lower6960.EarlyJoinRescueData.QuarticIntervals2.plan Lower6960.EarlyJoinRescueData.QuarticIntervals2.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 34 37 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals2.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals2.price, Lower6960.EarlyJoinMainCases.QuarticIntervals2.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals2.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals2.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals2.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals2.price, Lower6960.EarlyJoinRescueData.QuarticIntervals2.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals2.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209782927190842496 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals2

namespace Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4149,76,843,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.QuarticIntervals3.plan Lower6960.EarlyJoinRescueData.QuarticIntervals3.plan Lower6960.EarlyJoinRescueData.QuarticIntervals3.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 4 38 40 514639 :=
  ⟨Lower6960.EarlyJoinMainCases.QuarticIntervals3.plan, Lower6960.EarlyJoinMainCases.QuarticIntervals3.price, Lower6960.EarlyJoinMainCases.QuarticIntervals3.valid, Lower6960.EarlyJoinMainCases.QuarticIntervals3.priced, Lower6960.EarlyJoinMainCases.QuarticIntervals3.sources,
   Lower6960.EarlyJoinRescueData.QuarticIntervals3.plan, Lower6960.EarlyJoinRescueData.QuarticIntervals3.price, Lower6960.EarlyJoinRescueData.QuarticIntervals3.sources, Lower6960.EarlyJoinRescueData.QuarticIntervals3.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 209251423307159746 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedQuarticIntervals3

end Merged_CP_EarlyJoinCases12

-- merge9 module CP_EarlyJoinChoose2
section Merged_CP_EarlyJoinChoose2

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix
theorem choose2 (j : Fin 56)
    (allowed : UniformAllowed 2 (seed j)) :
    ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
      w≤(if 0=0 then threshold j else 2*128660-1) ∧
      ∃ c : NearCase 2 l u w, c.uniform := by
  fin_cases j
  · exact False.elim ((by decide : ¬ UniformAllowed 2 1) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 2) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 3) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 4) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 5) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 6) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 7) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 8) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 9) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 10) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 11) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 12) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 13) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 14) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 15) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 16) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 17) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 18) allowed)
  · exact False.elim ((by decide : ¬ UniformAllowed 2 19) allowed)
  · exact ⟨20,20,307237,by decide,by decide,by decide,NearSavedQuadraticSingletons1.data,NearSavedQuadraticSingletons1.uniform_checked⟩
  · exact ⟨21,21,307116,by decide,by decide,by decide,NearSavedQuadraticSingletons2.data,NearSavedQuadraticSingletons2.uniform_checked⟩
  · exact ⟨22,22,306989,by decide,by decide,by decide,NearSavedQuadraticSingletons3.data,NearSavedQuadraticSingletons3.uniform_checked⟩
  · exact ⟨23,23,306855,by decide,by decide,by decide,NearSavedQuadraticSingletons4.data,NearSavedQuadraticSingletons4.uniform_checked⟩
  · exact ⟨24,24,306716,by decide,by decide,by decide,NearSavedQuadraticSingletons5.data,NearSavedQuadraticSingletons5.uniform_checked⟩
  · exact ⟨25,25,306571,by decide,by decide,by decide,NearSavedQuadraticSingletons6.data,NearSavedQuadraticSingletons6.uniform_checked⟩
  · exact ⟨26,26,306420,by decide,by decide,by decide,NearSavedQuadraticSingletons7.data,NearSavedQuadraticSingletons7.uniform_checked⟩
  · exact ⟨27,27,306263,by decide,by decide,by decide,NearSavedQuadraticSingletons8.data,NearSavedQuadraticSingletons8.uniform_checked⟩
  · exact ⟨28,28,306100,by decide,by decide,by decide,NearSavedQuadraticSingletons9.data,NearSavedQuadraticSingletons9.uniform_checked⟩
  · exact ⟨29,29,305932,by decide,by decide,by decide,NearSavedQuadraticSingletons10.data,NearSavedQuadraticSingletons10.uniform_checked⟩
  · exact ⟨30,30,305757,by decide,by decide,by decide,NearSavedQuadraticSingletons11.data,NearSavedQuadraticSingletons11.uniform_checked⟩
  · exact ⟨31,31,305576,by decide,by decide,by decide,NearSavedQuadraticSingletons12.data,NearSavedQuadraticSingletons12.uniform_checked⟩
  · exact ⟨32,32,305390,by decide,by decide,by decide,NearSavedQuadraticSingletons13.data,NearSavedQuadraticSingletons13.uniform_checked⟩
  · exact ⟨33,33,305197,by decide,by decide,by decide,NearSavedQuadraticSingletons14.data,NearSavedQuadraticSingletons14.uniform_checked⟩
  · exact ⟨34,34,304999,by decide,by decide,by decide,NearSavedQuadraticSingletons15.data,NearSavedQuadraticSingletons15.uniform_checked⟩
  · exact ⟨35,35,304795,by decide,by decide,by decide,NearSavedQuadraticSingletons16.data,NearSavedQuadraticSingletons16.uniform_checked⟩
  · exact ⟨36,36,304585,by decide,by decide,by decide,NearSavedQuadraticSingletons17.data,NearSavedQuadraticSingletons17.uniform_checked⟩
  · exact ⟨37,37,304368,by decide,by decide,by decide,NearSavedQuadraticSingletons18.data,NearSavedQuadraticSingletons18.uniform_checked⟩
  · exact ⟨38,38,304146,by decide,by decide,by decide,NearSavedQuadraticSingletons19.data,NearSavedQuadraticSingletons19.uniform_checked⟩
  · exact ⟨39,39,303918,by decide,by decide,by decide,NearSavedQuadraticSingletons20.data,NearSavedQuadraticSingletons20.uniform_checked⟩
  · exact ⟨40,40,303684,by decide,by decide,by decide,NearSavedQuadraticSingletons21.data,NearSavedQuadraticSingletons21.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨41,50,296085,by decide,by decide,by decide,NearSavedHighQuadraticUpper0.data,NearSavedHighQuadraticUpper0.uniform_checked⟩
  · exact ⟨51,56,292947,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292947,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292947,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292947,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292947,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
  · exact ⟨51,56,292947,by decide,by decide,by decide,NearSavedHighQuadraticUpper1.data,NearSavedHighQuadraticUpper1.uniform_checked⟩
end Lower6960.EarlyJoinPrefix
end Merged_CP_EarlyJoinChoose2

-- merge9 module CP_EarlyJoinMainPlans1
section Merged_CP_EarlyJoinMainPlans1

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.CubicSingletons10
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 13, 21, 18, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank73 5660, bank74 2818, bank74 6544, bank104 3359, bank137 3540, bank150 6517, bank121 32187, bank199 9241, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1399
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14513, 167638, 778881, 4050354],
    ![12303, 131696, 595474, 2827384],
    ![53398/9, 570796/9, 595474, 2827384],
    ![29433/8, 76489/2, 2769952/9, 12799832/9],
    ![16211/9, 118103/6, 403607/2, 3905063/4],
    ![24292/27, 877222/81, 996458/9, 5203849/9],
    ![73478/121, 104536/11, 5192468/49, 5203849/9],
    ![73478/121, 104536/11, 314044/3, 4321162/9],
    ![73478/121, 922170/121, 84628, 17806948/49],
    ![77324/147, 1060768/147, 3483546/49, 17806948/49],
    ![77324/147, 1060768/147, 3483546/49, 17806948/49],
    ![61324/121, 1060768/147, 3483546/49, 17806948/49],
    ![61324/121, 2590572/361, 11593176/169, 46784152/169],
    ![61324/121, 760756/121, 252225/4, 3287008/15],
    ![61324/121, 9139224/1681, 100415/2, 866761/4],
    ![671521/1681, 9139224/1681, 100415/2, 866761/4],
    ![671521/1681, 6693580/1323, 10044032/225, 128708648/675],
    ![671521/1681, 6701744/1369, 219708/5, 525015960/2809],
    ![954471/2738, 6701744/1369, 219708/5, 525015960/2809],
    ![462882/1369, 6701744/1369, 219708/5, 525015960/2809],
    ![459151/1369, 6701744/1369, 219708/5, 525015960/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 14 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6964, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1399⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_73_5660
    · exact Checkpoint.EarlyJoinFreeRows.free_13_74_2818
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_18_104_3359
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_121_32187
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [334396378, 332446591, 332653851, 333049493, 332388965, 333022292, 332623312, 332462737, 166874970, 167096211, 166965312, 166883337, 167120801, 72135621, 71417432, 89225427, 102844604, 102884774, 124777155, 171807567, 233656324], [1030310, 1035655, 1035087, 1034002, 1035813, 1034076, 1035170, 1035610, 2286941, 2283262, 2285439, 2286802, 2282853, 5557911, 5615006, 4455620, 3835654, 3833958, 3130829, 2211081, 1583009],
  ![124029449905680, 1607388237056, 210290691600, 4563168050], 183377233778370863⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 15, 15, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons10


namespace Lower6960.EarlyJoinMainCases.CubicSingletons11
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank184 51224, bank212 10770, bank174 148759, bank169 292467] i
  head := src1400
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15027, 165859, 768562, 3717913],
    ![12303, 130904, 591910, 2791656],
    ![53398/9, 567364/9, 591910, 2791656],
    ![29433/8, 38008, 2752880/9, 1404232],
    ![63824/25, 655182/25, 408177/2, 3814209/4],
    ![72196/49, 741488/49, 3341908/25, 15250968/25],
    ![40539/50, 442117/50, 188605/2, 7924225/16],
    ![95180/121, 916010/121, 4119316/49, 17581932/49],
    ![95180/121, 916010/121, 1336459/18, 12837889/36],
    ![63754/121, 3088184/441, 543881/8, 12837889/36],
    ![63754/121, 3088184/441, 543881/8, 10582009/36],
    ![63754/121, 755124/121, 252225/4, 1081824/5],
    ![1355575/3362, 755124/121, 252225/4, 1081824/5],
    ![1355575/3362, 9115936/1681, 2448496/49, 175145472/841],
    ![1355575/3362, 6648700/1323, 29931632/675, 14120248/75],
    ![958363/2738, 6648700/1323, 29931632/675, 14120248/75],
    ![958363/2738, 6657546/1369, 219708/5, 4639716/25],
    ![462882/1369, 6657546/1369, 219708/5, 4639716/25],
    ![459151/1369, 6657546/1369, 219708/5, 4639716/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 15 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6876, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1400⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_184_51224
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [333828310, 333675728, 332228889, 333035189, 332635148, 332718572, 332883017, 146544048, 146408087, 146428099, 146383192, 73141485, 73161145, 87190919, 101257817, 101843591, 124852564, 171671519, 233550300], [1031867, 1032285, 1036251, 1034041, 1035138, 1034909, 1034458, 2627189, 2630170, 2629731, 2630716, 5477945, 5476382, 4558242, 3902643, 3877914, 3128720, 2212722, 1583881],
  ![123973170246000, 1607502929280, 210195270000, 4648123680], 181777785838123310⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 15, 15, 12, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons11


namespace Lower6960.EarlyJoinMainCases.CubicSingletons12
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank5 1462, bank12 1569, bank18 1703, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank184 51224, bank212 10770, bank175 125592, bank169 292467] i
  head := src1401
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15228, 164935, 765634, 3636052],
    ![25247/2, 517923/4, 1169121/2, 10651941/4],
    ![54680/9, 561070/9, 1169121/2, 10651941/4],
    ![29433/8, 604387/16, 2736002/9, 4159394/3],
    ![63824/25, 651093/25, 408177/2, 3814209/4],
    ![72196/49, 736877/49, 3321289/25, 15058002/25],
    ![40539/50, 879101/100, 188605/2, 7924225/16],
    ![95180/121, 7520, 584596/7, 17359473/49],
    ![95180/121, 7520, 1336459/18, 17359473/49],
    ![63754/121, 3073046/441, 543881/8, 17359473/49],
    ![63754/121, 3073046/441, 543881/8, 10582009/36],
    ![63754/121, 749556/121, 252225/4, 1068136/5],
    ![1355575/3362, 749556/121, 252225/4, 1068136/5],
    ![1355575/3362, 9055384/1681, 2448496/49, 10137856/49],
    ![1355575/3362, 6604330/1323, 29733446/675, 41824766/225],
    ![958363/2738, 6604330/1323, 29733446/675, 41824766/225],
    ![958363/2738, 26455401/5476, 118792905/2704, 4639716/25],
    ![929061/2738, 26455401/5476, 118792905/2704, 4639716/25],
    ![459151/1369, 26455401/5476, 118792905/2704, 4639716/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 16 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6789, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1401⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_12_1569
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_184_51224
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [332831542, 332610194, 332008756, 332562295, 332078333, 332283951, 330699034, 157628592, 157797761, 157612009, 157635269, 72844296, 72894861, 86850336, 100803763, 100978260, 116597997, 171878113, 233437100], [1034599, 1035206, 1036855, 1035338, 1036664, 1036101, 1040445, 2440717, 2437903, 2440992, 2440605, 5501572, 5497552, 4576472, 3921812, 3914445, 3359533, 2210230, 1584812],
  ![123913081422000, 1607625373900, 210093390000, 4666712160], 180802411812733096⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 15, 13, 11, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons12


namespace Lower6960.EarlyJoinMainCases.CubicSingletons13
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 15, 21, 14, 18, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank9 1624, bank17 1760, bank24 1838, bank34 2131, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank85 2903, bank105 3304, bank137 3540, bank168 4492, bank126 26574, bank153 6368, bank199 9241, bank180 62680, bank212 10770, bank170 227095] i
  head := src1402
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15035, 164812, 766019, 3729041],
    ![12303, 129347, 1169807/2, 2721418],
    ![53398/9, 560617/9, 1169807/2, 2721418],
    ![29433/8, 600689/16, 2719318/9, 12320114/9],
    ![33449/18, 230239/12, 194987, 14284093/16],
    ![18775/16, 778195/64, 396682/3, 644809],
    ![89110/121, 904045/121, 4097542/49, 18466765/49],
    ![89110/121, 904045/121, 4097542/49, 18466765/49],
    ![63754/121, 3058082/441, 543881/8, 18466765/49],
    ![63754/121, 3058082/441, 543881/8, 8427409/25],
    ![63754/121, 3058082/441, 11455820/169, 44293424/169],
    ![63754/121, 744052/121, 252225/4, 3163816/15],
    ![63754/121, 744052/121, 7402816/121, 5044516/25],
    ![1355575/3362, 744052/121, 7402816/121, 5044516/25],
    ![1355575/3362, 8995528/1681, 2448496/49, 5044516/25],
    ![1355575/3362, 937210/189, 9845846/225, 123884846/675],
    ![25627/74, 937210/189, 9845846/225, 123884846/675],
    ![25627/74, 26282627/5476, 118025355/2704, 123884846/675],
    ![920087/2738, 26282627/5476, 118025355/2704, 123884846/675]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 10, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 17 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6703, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1402⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_34_2131
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_18_105_3304
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [330219659, 329510753, 330177715, 330044972, 329088680, 329922430, 147280700, 147083292, 147301387, 147092033, 147361799, 109904066, 70536896, 69311542, 86513669, 100261959, 100579580, 150812614, 233424075], [1041760, 1043703, 1041874, 1042238, 1044860, 1042574, 2612811, 2616094, 2612467, 2615949, 2611462, 3582338, 5685008, 5788529, 4596468, 3944685, 3931276, 2554072, 1584920],
  ![123906167491500, 1607639397540, 210081667500, 4692879240], 179765795046121174⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 10, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons13


namespace Lower6960.EarlyJoinMainCases.CubicSingletons14
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank161 6246, bank199 9241, bank186 46700, bank176 98699, bank170 227095] i
  head := src1403
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15063, 164794, 764487, 3663481],
    ![12303, 128573, 1162841/2, 2686502],
    ![53398/9, 557263/9, 1162841/2, 2686502],
    ![29433/8, 596991/16, 900878/3, 12162046/9],
    ![63824/25, 643009/25, 408177/2, 3814209/4],
    ![72196/49, 727761/49, 131221, 14676506/25],
    ![40539/50, 868953/100, 188605/2, 7924225/16],
    ![95180/121, 897880/121, 4038508/49, 16919669/49],
    ![95180/121, 897880/121, 1336459/18, 16919669/49],
    ![63754/121, 3043118/441, 543881/8, 16919669/49],
    ![63754/121, 3043118/441, 543881/8, 10582009/36],
    ![63754/121, 738548/121, 252225/4, 3123224/15],
    ![1355575/3362, 738548/121, 252225/4, 3123224/15],
    ![1355575/3362, 8932116/1681, 2457801/49, 9753129/49],
    ![1355575/3362, 6516610/1323, 10525499/242, 122295394/675],
    ![481425/1369, 6516610/1323, 10525499/242, 122295394/675],
    ![466774/1369, 6516610/1323, 10525499/242, 122295394/675],
    ![920087/2738, 6516610/1323, 10525499/242, 122295394/675]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 18 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6617, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1403⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_176_98699
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [328840649, 327198304, 327479572, 327960966, 326499211, 327792460, 328251894, 150153735, 150135747, 150150360, 150032611, 73968193, 74253286, 86363056, 100202807, 107222897, 149944501, 233698782], [1045540, 1051474, 1050034, 1047951, 1055051, 1048433, 1047154, 2565030, 2565329, 2565086, 2567044, 5412223, 5389558, 4605414, 3947182, 3675438, 2568510, 1582660],
  ![124051987461240, 1607342412948, 210328903800, 4696225860], 179003916183243735⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 4, 4, 3, 4, 4, 3, 7, 7, 7, 7, 15, 15, 13, 11, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons14


namespace Lower6960.EarlyJoinMainCases.CubicSingletons15
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 18, 21, 16, 21, 25, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank12 1569, bank18 1703, bank24 1838, bank34 2131, bank44 2409, bank54 2755, bank64 3514, bank86 3897, bank84 5564, bank95 3103, bank116 3644, bank140 3997, bank126 26574, bank161 6246, bank199 9241, bank212 10770, bank180 62680, bank170 227095] i
  head := src1404
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![15199, 163759, 759052, 3605575],
    ![25247/2, 508451/4, 1147873/2, 10250277/4],
    ![54680/9, 183610/3, 1147873/2, 10250277/4],
    ![29433/8, 593379/16, 298482, 12007654/9],
    ![33449/18, 682387/36, 385299/2, 13921823/16],
    ![18775/16, 768845/64, 396682/3, 15737997/25],
    ![89110/121, 892995/121, 4047562/49, 17998415/49],
    ![89110/121, 892995/121, 4047562/49, 17998415/49],
    ![242476/361, 2487854/361, 11217236/169, 15186609/49],
    ![63754/121, 3028502/441, 11217236/169, 15186609/49],
    ![63754/121, 3028502/441, 11217236/169, 20271899/72],
    ![63754/121, 718873/121, 119341/2, 47612504/225],
    ![63754/121, 718873/121, 119341/2, 47612504/225],
    ![1355575/3362, 718873/121, 119341/2, 47612504/225],
    ![1355575/3362, 8872644/1681, 2457801/49, 9753129/49],
    ![1355575/3362, 6473770/1323, 10525499/242, 120742906/675],
    ![1355575/3362, 25941097/5476, 116508105/2704, 120742906/675],
    ![25627/74, 25941097/5476, 116508105/2704, 120742906/675],
    ![920087/2738, 25941097/5476, 116508105/2704, 120742906/675]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 19 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6533, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1404⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_12_1569
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_34_2131
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_14_64_3514
    · exact Checkpoint.EarlyJoinFreeRows.free_18_86_3897
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [326916825, 326233437, 326540914, 326487526, 325578012, 326933527, 146710840, 146815846, 142461402, 141154749, 140927453, 54346243, 70653453, 70838856, 86032052, 96474719, 96509500, 149882068, 232714255], [1052914, 1056411, 1054838, 1055111, 1059765, 1052828, 2623531, 2621228, 2716724, 2745380, 2750365, 7439574, 5675742, 5661003, 4625075, 4104570, 4103102, 2569548, 1590757],
  ![123529380839100, 1608406214180, 209442829500, 4883090030], 177304567446057727⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 20, 15, 15, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons15

end Merged_CP_EarlyJoinMainPlans1
