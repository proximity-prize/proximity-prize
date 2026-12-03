import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,40⟩
  bank i := ![bank101 6096, bank134 6096, bank141 7715, bank156 8679, bank204 12355, bank233 22261, bank297 50764, bank296 102908, bank352 102908, bank319 422931, bank307 164837] i
  reserve i := ![0, 1, 3, 6, 13, 32, 85, 110, 190, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 26

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank297 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank296 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank352 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank319 422931
    · exact Checkpoint.EarlyJoinBridgeRanks.rank307 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1495⟩
    · exact ⟨_, cover1496⟩
    · exact ⟨_, cover1497⟩
    · exact ⟨_, cover1498⟩
    · exact ⟨_, cover1499⟩
    · exact ⟨_, cover1500⟩
    · exact ⟨_, cover1501⟩
    · exact ⟨_, cover1502⟩
    · exact ⟨_, cover1505⟩
    · exact ⟨_, cover1504⟩
    · exact ⟨_, cover1503⟩

def price : EarlyPrice := ⟨5, 40, 10, 70/100, 70/100, ![6585760573734, 739832052370, 33852906236, 3385304972], 2185177610877961⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases1


namespace Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,56⟩
  bank i := ![bank79 3807, bank101 3807, bank134 4282, bank142 5419, bank156 6858, bank224 13899, bank247 25043, bank307 57109, bank334 334168, bank336 64247, bank307 57109] i
  reserve i := ![0, 1, 3, 6, 10, 32, 65, 145, 237, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 41

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank79 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank247 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank307 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank334 334168
    · exact Checkpoint.EarlyJoinBridgeRanks.rank336 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank307 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1510⟩
    · exact ⟨_, cover1511⟩
    · exact ⟨_, cover1512⟩
    · exact ⟨_, cover1513⟩
    · exact ⟨_, cover1514⟩
    · exact ⟨_, cover1515⟩
    · exact ⟨_, cover1516⟩
    · exact ⟨_, cover1519⟩
    · exact ⟨_, cover1521⟩
    · exact ⟨_, cover1520⟩
    · exact ⟨_, cover1519⟩

def price : EarlyPrice := ⟨5, 56, 10, 60/100, 50/100, ![7284995398864, 653668491674, 38150696500, 2725061500], 1815983620581758⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases2
