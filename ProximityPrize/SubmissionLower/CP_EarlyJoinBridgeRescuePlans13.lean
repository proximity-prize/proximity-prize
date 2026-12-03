import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 303876
  seedFloor := 39

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank205 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank250 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank310 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank365 91474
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

def price : EarlyPrice := ⟨2, 39, 10, 65/100, 70/100, ![1388796778554, 172692907409, 38684808708, 991936400], 884213693973194⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons20


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 303642
  seedFloor := 40

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank205 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank267 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank325 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank375 115771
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

def price : EarlyPrice := ⟨2, 40, 10, 65/100, 70/100, ![1802752901494, 214458755192, 47805161980, 1195151000], 961736581802938⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons21


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 306947
  seedFloor := 22

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank316 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank386 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 602179
    · exact Checkpoint.EarlyJoinBridgeRanks.rank374 234698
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

def price : EarlyPrice := ⟨2, 22, 10, 80/100, 80/100, ![5157328925655, 299098408895, 25778979450, 1171793000], 6367205938971911⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons3


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 306813
  seedFloor := 23

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank271 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank333 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank387 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 422931
    · exact Checkpoint.EarlyJoinBridgeRanks.rank371 3000000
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

def price : EarlyPrice := ⟨2, 23, 10, 80/100, 70/100, ![26861211000000, 1249226793171, 27487972590, 1195151000], 12631600404892803⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons4


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 306674
  seedFloor := 24

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank271 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank333 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank374 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank371 857398
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 264035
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

def price : EarlyPrice := ⟨2, 24, 10, 75/100, 70/100, ![8010695235940, 418647782890, 23806040440, 991936400], 5439604914017388⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons5


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 306529
  seedFloor := 25

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank304 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank333 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank371 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank385 164837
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

def price : EarlyPrice := ⟨2, 25, 10, 75/100, 70/100, ![2890879491597, 204035972509, 29878231610, 1195151000], 3443356908371216⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons6
