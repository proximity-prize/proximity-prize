import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,3⟩
  bank i := ![bank133 12355, bank134 13899, bank155 13899, bank155 15636, bank155 17590, bank192 22261, bank222 22261, bank233 40111, bank249 57109, bank247 146522, bank340 130242] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 2

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank133 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank247 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank340 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1439⟩
    · exact ⟨_, cover1440⟩
    · exact ⟨_, cover1441⟩
    · exact ⟨_, cover1442⟩
    · exact ⟨_, cover1443⟩
    · exact ⟨_, cover1444⟩
    · exact ⟨_, cover1445⟩
    · exact ⟨_, cover1446⟩
    · exact ⟨_, cover1447⟩
    · exact ⟨_, cover1449⟩
    · exact ⟨_, cover1451⟩

def price : EarlyPrice := ⟨5, 3, 10, 95/100, 80/100, ![171120552926, 230827111805, 2043795250, 2725061500], 1073786792836064⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases8


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,8⟩
  bank i := ![bank142 10983, bank142 12355, bank142 13899, bank142 15636, bank142 17590, bank193 19788, bank228 28173, bank242 45124, bank309 102908, bank296 264035, bank365 208621] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 85, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 4

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank309 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank296 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank365 208621
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1452⟩
    · exact ⟨_, cover1453⟩
    · exact ⟨_, cover1454⟩
    · exact ⟨_, cover1455⟩
    · exact ⟨_, cover1456⟩
    · exact ⟨_, cover1457⟩
    · exact ⟨_, cover1458⟩
    · exact ⟨_, cover1459⟩
    · exact ⟨_, cover1462⟩
    · exact ⟨_, cover1463⟩
    · exact ⟨_, cover1464⟩

def price : EarlyPrice := ⟨5, 8, 10, 90/100, 80/100, ![822296346110, 421987417310, 7935353608, 3967689544], 1464056278941759⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases9


namespace Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,40⟩
  bank i := ![bank78 4817, bank101 4817, bank133 6858, bank142 8679, bank193 12355, bank218 22261, bank240 25043, bank231 115771, bank263 40111, bank349 115771, bank318 535271] i
  reserve i := ![0, 1, 4, 8, 16, 32, 50, 65, 85, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 26

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank78 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank133 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank218 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank240 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank231 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank263 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank349 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank318 535271
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1628⟩
    · exact ⟨_, cover1629⟩
    · exact ⟨_, cover1630⟩
    · exact ⟨_, cover1631⟩
    · exact ⟨_, cover1632⟩
    · exact ⟨_, cover1633⟩
    · exact ⟨_, cover1634⟩
    · exact ⟨_, cover1635⟩
    · exact ⟨_, cover1636⟩
    · exact ⟨_, cover1638⟩
    · exact ⟨_, cover1637⟩

def price : EarlyPrice := ⟨6, 40, 10, 70/100, 60/100, ![8335086924494, 1122519813733, 32980890252, 4122625578], 2240819230026670⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates0


namespace Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,56⟩
  bank i := ![bank78 3384, bank100 3384, bank100 3807, bank101 4282, bank134 5419, bank156 7715, bank225 15636, bank231 57109, bank240 25043, bank319 64247, bank318 234698] i
  reserve i := ![0, 1, 2, 3, 6, 13, 40, 65, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 41

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank78 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank225 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank231 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank240 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank319 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank318 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1643⟩
    · exact ⟨_, cover1644⟩
    · exact ⟨_, cover1645⟩
    · exact ⟨_, cover1646⟩
    · exact ⟨_, cover1647⟩
    · exact ⟨_, cover1648⟩
    · exact ⟨_, cover1649⟩
    · exact ⟨_, cover1650⟩
    · exact ⟨_, cover1651⟩
    · exact ⟨_, cover1654⟩
    · exact ⟨_, cover1655⟩

def price : EarlyPrice := ⟨6, 56, 10, 65/100, 70/100, ![5116509809804, 569715311602, 32962201776, 2943064152], 1483476448607015⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates1


namespace Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,56⟩
  bank i := ![bank59 3384, bank78 3384, bank78 3807, bank100 4282, bank134 5419, bank193 8679, bank225 19788, bank295 50764, bank294 264035, bank335 72277, bank305 1085143] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 145, 190, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 41

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank59 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank78 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank78 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank225 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank295 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank294 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank335 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank305 1085143
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1749⟩
    · exact ⟨_, cover1750⟩
    · exact ⟨_, cover1751⟩
    · exact ⟨_, cover1752⟩
    · exact ⟨_, cover1753⟩
    · exact ⟨_, cover1754⟩
    · exact ⟨_, cover1755⟩
    · exact ⟨_, cover1756⟩
    · exact ⟨_, cover1757⟩
    · exact ⟨_, cover1759⟩
    · exact ⟨_, cover1758⟩

def price : EarlyPrice := ⟨7, 56, 10, 65/100, 60/100, ![23656549286914, 2627507649732, 39153514808, 4195032144], 3959057298552028⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.MarkedExitCandidates2


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,19⟩
  bank i := ![bank236 45124, bank245 50764, bank252 57109, bank252 64247, bank270 81311, bank303 102908, bank347 185441, bank373 422931, bank386 334168, bank359 1220785, bank386 334168] i
  reserve i := ![0, 1, 3, 4, 8, 13, 32, 65, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307311
  seedFloor := 19

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank373 422931
    · exact Checkpoint.EarlyJoinBridgeRanks.rank386 334168
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 1220785
    · exact Checkpoint.EarlyJoinBridgeRanks.rank386 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover433⟩
    · exact ⟨_, cover434⟩
    · exact ⟨_, cover435⟩
    · exact ⟨_, cover436⟩
    · exact ⟨_, cover437⟩
    · exact ⟨_, cover438⟩
    · exact ⟨_, cover439⟩
    · exact ⟨_, cover441⟩
    · exact ⟨_, cover442⟩
    · exact ⟨_, cover440⟩
    · exact ⟨_, cover442⟩

def price : EarlyPrice := ⟨2, 19, 10, 85/100, 80/100, ![9029616824310, 531103070366, 22263663660, 1171793000], 11521563708852624⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons0
