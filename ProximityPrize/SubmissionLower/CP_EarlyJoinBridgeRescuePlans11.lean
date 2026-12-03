import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 307195
  seedFloor := 20

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank361 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 475797
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 1085143
    · exact Checkpoint.EarlyJoinBridgeRanks.rank386 297039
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

def price : EarlyPrice := ⟨2, 20, 10, 85/100, 80/100, ![8448770392837, 481237191209, 23435435590, 1171793000], 9993010768094307⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons1


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 305890
  seedFloor := 29

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank271 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank346 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank370 146522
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

def price : EarlyPrice := ⟨2, 29, 10, 70/100, 70/100, ![1654159239868, 167933213502, 34658746580, 1195151000], 1798027449563483⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons10


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 305715
  seedFloor := 30

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank304 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank357 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank380 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank370 115771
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

def price : EarlyPrice := ⟨2, 30, 10, 70/100, 70/100, ![2165725940067, 199280741434, 35853876090, 1195151000], 1798593021214204⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons11


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 305534
  seedFloor := 31

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank243 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank301 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank380 130242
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

def price : EarlyPrice := ⟨2, 31, 10, 70/100, 70/100, ![1571770745118, 182028046278, 37049002530, 1195151000], 1518520107292349⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons12


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 305348
  seedFloor := 32

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank205 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank330 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank381 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank356 102908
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

def price : EarlyPrice := ⟨2, 32, 10, 70/100, 70/100, ![1281963237776, 174626616744, 39240721800, 1226295000], 1380212941746961⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons13


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 305155
  seedFloor := 33

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank329 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank356 81311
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

def price : EarlyPrice := ⟨2, 33, 10, 70/100, 70/100, ![1044575177815, 128107133120, 27209236470, 824537400], 1153697747851607⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons14
