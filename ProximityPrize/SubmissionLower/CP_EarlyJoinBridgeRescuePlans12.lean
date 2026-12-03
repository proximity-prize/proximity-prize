import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 304957
  seedFloor := 34

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank254 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank300 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank369 91474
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

def price : EarlyPrice := ⟨2, 34, 10, 65/100, 60/100, ![1210746022092, 154257955712, 34612030170, 1018019500], 1099145345955056⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons15


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 304753
  seedFloor := 35

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank197 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank223 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank238 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank311 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank377 115771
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

def price : EarlyPrice := ⟨2, 35, 10, 65/100, 70/100, ![1577408817750, 193312370300, 41829517500, 1195151000], 1142536814777202⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons16


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 304543
  seedFloor := 36

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank194 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank243 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank268 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank341 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank377 102908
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

def price : EarlyPrice := ⟨2, 36, 10, 65/100, 70/100, ![1442208591044, 192540312240, 43024647010, 1195151000], 1083629682999585⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons17


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 304326
  seedFloor := 37

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank250 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank341 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank378 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank354 81311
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

def price : EarlyPrice := ⟨2, 37, 10, 65/100, 60/100, ![1317576494264, 191172257000, 45372083400, 1226295000], 1000483299677992⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons18


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 304104
  seedFloor := 38

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank243 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank268 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank353 72277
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

def price : EarlyPrice := ⟨2, 38, 10, 65/100, 60/100, ![1069202912456, 139189447996, 31331845104, 824537400], 813865393012702⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons19


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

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
  physicalFloor := 307074
  seedFloor := 21

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank271 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank348 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 375939
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 857398
    · exact Checkpoint.EarlyJoinBridgeRanks.rank387 234698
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

def price : EarlyPrice := ⟨2, 21, 10, 80/100, 80/100, ![7009358974496, 395515614152, 25097716640, 1195151000], 8444251286295741⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons2
