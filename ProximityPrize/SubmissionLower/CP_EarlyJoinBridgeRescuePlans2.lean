import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,6⟩
  bank i := ![bank221 50764, bank227 57109, bank226 64247, bank226 72277, bank226 81311, bank245 102908, bank303 146522, bank315 208621, bank345 297039, bank299 422931, bank371 475797] i
  reserve i := ![0, 1, 2, 3, 4, 10, 20, 32, 50, 40, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 6

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank226 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank226 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank226 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank345 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank299 422931
    · exact Checkpoint.EarlyJoinBridgeRanks.rank371 475797
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover687⟩
    · exact ⟨_, cover688⟩
    · exact ⟨_, cover689⟩
    · exact ⟨_, cover690⟩
    · exact ⟨_, cover691⟩
    · exact ⟨_, cover692⟩
    · exact ⟨_, cover693⟩
    · exact ⟨_, cover694⟩
    · exact ⟨_, cover696⟩
    · exact ⟨_, cover695⟩
    · exact ⟨_, cover697⟩

def price : EarlyPrice := ⟨3, 6, 10, 95/100, 80/100, ![1111348076517, 391667930784, 5834730978, 1944925314], 8746894696592411⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons2


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,24⟩
  bank i := ![bank203 13899, bank222 13899, bank221 15636, bank228 17590, bank237 22261, bank253 40111, bank346 91474, bank356 297039, bank383 146522, bank367 1545055, bank370 164837] i
  reserve i := ![0, 1, 2, 4, 8, 20, 65, 110, 110, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 24

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank346 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank356 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank367 1545055
    · exact Checkpoint.EarlyJoinBridgeRanks.rank370 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover904⟩
    · exact ⟨_, cover905⟩
    · exact ⟨_, cover906⟩
    · exact ⟨_, cover907⟩
    · exact ⟨_, cover908⟩
    · exact ⟨_, cover909⟩
    · exact ⟨_, cover914⟩
    · exact ⟨_, cover915⟩
    · exact ⟨_, cover917⟩
    · exact ⟨_, cover918⟩
    · exact ⟨_, cover916⟩

def price : EarlyPrice := ⟨3, 24, 10, 75/100, 70/100, ![14435495216650, 1287813063045, 28683102100, 2390280510], 6265225283663645⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons20


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,25⟩
  bank i := ![bank195 13899, bank203 13899, bank221 17590, bank228 22261, bank253 35655, bank313 72277, bank356 234698, bank383 130242, bank367 964572, bank383 130242, bank343 146522] i
  reserve i := ![0, 1, 4, 8, 20, 50, 110, 110, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 25

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank313 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank356 234698
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank367 964572
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank343 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover919⟩
    · exact ⟨_, cover920⟩
    · exact ⟨_, cover921⟩
    · exact ⟨_, cover922⟩
    · exact ⟨_, cover923⟩
    · exact ⟨_, cover926⟩
    · exact ⟨_, cover928⟩
    · exact ⟨_, cover929⟩
    · exact ⟨_, cover930⟩
    · exact ⟨_, cover929⟩
    · exact ⟨_, cover927⟩

def price : EarlyPrice := ⟨3, 25, 10, 80/100, 80/100, ![9387526260756, 839388232359, 29878231610, 2390280510], 4435272490605984⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons21


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,26⟩
  bank i := ![bank196 10983, bank203 12355, bank204 13899, bank221 13899, bank221 15636, bank222 19788, bank228 19788, bank253 31694, bank329 81311, bank368 475797, bank380 164837] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 20, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 26

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank329 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 475797
    · exact Checkpoint.EarlyJoinBridgeRanks.rank380 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover931⟩
    · exact ⟨_, cover932⟩
    · exact ⟨_, cover933⟩
    · exact ⟨_, cover934⟩
    · exact ⟨_, cover935⟩
    · exact ⟨_, cover936⟩
    · exact ⟨_, cover937⟩
    · exact ⟨_, cover938⟩
    · exact ⟨_, cover941⟩
    · exact ⟨_, cover942⟩
    · exact ⟨_, cover943⟩

def price : EarlyPrice := ⟨3, 26, 10, 75/100, 70/100, ![4815834527952, 461860527717, 31073361120, 2390280510], 2916412217880008⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons22


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,27⟩
  bank i := ![bank196 9763, bank203 10983, bank203 12355, bank221 13899, bank222 17590, bank228 17590, bank237 22261, bank266 45124, bank329 72277, bank368 264035, bank380 146522] i
  reserve i := ![0, 1, 2, 4, 6, 8, 13, 32, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 27

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank266 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank329 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank380 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover944⟩
    · exact ⟨_, cover945⟩
    · exact ⟨_, cover946⟩
    · exact ⟨_, cover947⟩
    · exact ⟨_, cover948⟩
    · exact ⟨_, cover949⟩
    · exact ⟨_, cover950⟩
    · exact ⟨_, cover951⟩
    · exact ⟨_, cover954⟩
    · exact ⟨_, cover955⟩
    · exact ⟨_, cover956⟩

def price : EarlyPrice := ⟨3, 27, 10, 75/100, 70/100, ![2775247593780, 300499812903, 32268487560, 2390280510], 2158932704602202⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons23


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,28⟩
  bank i := ![bank196 8679, bank204 9763, bank203 10983, bank204 12355, bank204 13899, bank222 13899, bank228 15636, bank237 19788, bank267 35655, bank368 185441, bank380 130242] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 32, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 28

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank267 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank380 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover957⟩
    · exact ⟨_, cover958⟩
    · exact ⟨_, cover959⟩
    · exact ⟨_, cover960⟩
    · exact ⟨_, cover961⟩
    · exact ⟨_, cover962⟩
    · exact ⟨_, cover963⟩
    · exact ⟨_, cover964⟩
    · exact ⟨_, cover965⟩
    · exact ⟨_, cover968⟩
    · exact ⟨_, cover969⟩

def price : EarlyPrice := ⟨3, 28, 10, 75/100, 70/100, ![2021344173641, 242822779744, 33463617070, 2390280510], 1871419097687025⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons24
