import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,29⟩
  bank i := ![bank196 7715, bank196 8679, bank204 9763, bank204 10983, bank222 12355, bank237 22261, bank267 31694, bank343 72277, bank326 130242, bank380 115771, bank356 102908] i
  reserve i := ![0, 1, 2, 3, 6, 16, 32, 85, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 29

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank267 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank343 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank326 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank380 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank356 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover970⟩
    · exact ⟨_, cover971⟩
    · exact ⟨_, cover972⟩
    · exact ⟨_, cover973⟩
    · exact ⟨_, cover974⟩
    · exact ⟨_, cover975⟩
    · exact ⟨_, cover976⟩
    · exact ⟨_, cover980⟩
    · exact ⟨_, cover979⟩
    · exact ⟨_, cover982⟩
    · exact ⟨_, cover981⟩

def price : EarlyPrice := ⟨3, 29, 10, 70/100, 70/100, ![1470366277548, 212990763911, 34658746580, 2390280510], 1592397140344514⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons25


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,30⟩
  bank i := ![bank155 8679, bank195 8679, bank192 9763, bank204 10983, bank223 10983, bank229 13899, bank253 25043, bank310 64247, bank344 64247, bank377 185441, bank368 115771] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 85, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 30

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank223 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank229 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank310 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank344 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank377 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover983⟩
    · exact ⟨_, cover984⟩
    · exact ⟨_, cover985⟩
    · exact ⟨_, cover986⟩
    · exact ⟨_, cover987⟩
    · exact ⟨_, cover988⟩
    · exact ⟨_, cover989⟩
    · exact ⟨_, cover992⟩
    · exact ⟨_, cover993⟩
    · exact ⟨_, cover995⟩
    · exact ⟨_, cover994⟩

def price : EarlyPrice := ⟨3, 30, 10, 70/100, 70/100, ![2165725940067, 271448267073, 35853876090, 2390280510], 1678729664904800⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons26


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,31⟩
  bank i := ![bank156 6858, bank195 7715, bank192 8679, bank193 9763, bank204 12355, bank222 12355, bank237 17590, bank249 31694, bank310 50764, bank368 102908, bank340 115771] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 32, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 31

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank310 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank340 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover996⟩
    · exact ⟨_, cover997⟩
    · exact ⟨_, cover998⟩
    · exact ⟨_, cover999⟩
    · exact ⟨_, cover1000⟩
    · exact ⟨_, cover1001⟩
    · exact ⟨_, cover1002⟩
    · exact ⟨_, cover1003⟩
    · exact ⟨_, cover1006⟩
    · exact ⟨_, cover1008⟩
    · exact ⟨_, cover1007⟩

def price : EarlyPrice := ⟨3, 31, 10, 70/100, 70/100, ![1397133573909, 189110269893, 30749465292, 1983854964], 1279967432707840⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons27


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,32⟩
  bank i := ![bank157 6096, bank196 6858, bank192 7715, bank193 9763, bank204 10983, bank222 13899, bank242 22261, bank310 45124, bank368 91474, bank340 91474, bank327 57109] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 32

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank310 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank340 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank327 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1009⟩
    · exact ⟨_, cover1010⟩
    · exact ⟨_, cover1011⟩
    · exact ⟨_, cover1012⟩
    · exact ⟨_, cover1013⟩
    · exact ⟨_, cover1014⟩
    · exact ⟨_, cover1015⟩
    · exact ⟨_, cover1016⟩
    · exact ⟨_, cover1019⟩
    · exact ⟨_, cover1018⟩
    · exact ⟨_, cover1017⟩

def price : EarlyPrice := ⟨3, 32, 10, 70/100, 70/100, ![1139525646328, 183723542614, 31741383856, 1983854964], 1185711091110555⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons28


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,33⟩
  bank i := ![bank155 6096, bank156 6858, bank193 6858, bank193 7715, bank193 8679, bank204 9763, bank222 12355, bank242 19788, bank311 40111, bank353 115771, bank377 115771] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 33

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank311 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank353 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank377 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1020⟩
    · exact ⟨_, cover1021⟩
    · exact ⟨_, cover1022⟩
    · exact ⟨_, cover1023⟩
    · exact ⟨_, cover1024⟩
    · exact ⟨_, cover1025⟩
    · exact ⟨_, cover1026⟩
    · exact ⟨_, cover1027⟩
    · exact ⟨_, cover1030⟩
    · exact ⟨_, cover1031⟩
    · exact ⟨_, cover1032⟩

def price : EarlyPrice := ⟨3, 33, 10, 70/100, 70/100, ![1487271253715, 229910205403, 39439261550, 2390280510], 1304424100494274⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons29


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,7⟩
  bank i := ![bank221 50764, bank227 57109, bank227 72277, bank245 102908, bank269 130242, bank303 164837, bank299 422931, bank358 375939, bank382 602179] i
  reserve i := ![0, 2, 4, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 7

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank269 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank299 422931
    · exact Checkpoint.EarlyJoinBridgeRanks.rank358 375939
    · exact Checkpoint.EarlyJoinBridgeRanks.rank382 602179
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover698⟩
    · exact ⟨_, cover699⟩
    · exact ⟨_, cover700⟩
    · exact ⟨_, cover701⟩
    · exact ⟨_, cover702⟩
    · exact ⟨_, cover703⟩
    · exact ⟨_, cover704⟩
    · exact ⟨_, cover705⟩
    · exact ⟨_, cover706⟩

def price : EarlyPrice := ⟨3, 7, 8, 95/100, 80/100, ![1640970292666, 498672620069, 8202412540, 2343564930], 9698969632583844⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons3
