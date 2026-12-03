import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,1⟩
  bank i := ![bank101 5419, bank101 6096, bank100 6858, bank134 7715, bank156 9763, bank193 12355, bank223 15636, bank224 22261, bank240 31694, bank296 64247, bank363 130242] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 32, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 1

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank223 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank240 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank296 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank363 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1685⟩
    · exact ⟨_, cover1686⟩
    · exact ⟨_, cover1687⟩
    · exact ⟨_, cover1688⟩
    · exact ⟨_, cover1689⟩
    · exact ⟨_, cover1690⟩
    · exact ⟨_, cover1691⟩
    · exact ⟨_, cover1692⟩
    · exact ⟨_, cover1693⟩
    · exact ⟨_, cover1694⟩
    · exact ⟨_, cover1695⟩

def price : EarlyPrice := ⟨7, 1, 10, 95/100, 80/100, ![50702819874, 307702676008, 1018011655, 6108022860], 431016853461736⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases17


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,3⟩
  bank i := ![bank101 5419, bank100 6096, bank100 7715, bank143 9763, bank192 12355, bank202 15636, bank240 31694, bank239 91474, bank307 81311, bank350 130242] i
  reserve i := ![0, 1, 3, 8, 13, 20, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 2

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank202 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank240 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank239 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank307 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank350 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1696⟩
    · exact ⟨_, cover1697⟩
    · exact ⟨_, cover1698⟩
    · exact ⟨_, cover1699⟩
    · exact ⟨_, cover1700⟩
    · exact ⟨_, cover1701⟩
    · exact ⟨_, cover1702⟩
    · exact ⟨_, cover1703⟩
    · exact ⟨_, cover1704⟩
    · exact ⟨_, cover1705⟩

def price : EarlyPrice := ⟨7, 3, 9, 95/100, 80/100, ![152107417686, 312911799589, 2538977642, 5077950936], 483816133800093⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases18


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,8⟩
  bank i := ![bank79 5419, bank100 6096, bank100 6858, bank100 8679, bank142 9763, bank201 15636, bank201 31694, bank233 25043, bank306 81311, bank258 264035, bank349 130242] i
  reserve i := ![0, 1, 2, 4, 8, 20, 32, 40, 145, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 4

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank79 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank201 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank201 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank306 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank258 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank349 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1706⟩
    · exact ⟨_, cover1707⟩
    · exact ⟨_, cover1708⟩
    · exact ⟨_, cover1709⟩
    · exact ⟨_, cover1710⟩
    · exact ⟨_, cover1711⟩
    · exact ⟨_, cover1712⟩
    · exact ⟨_, cover1713⟩
    · exact ⟨_, cover1715⟩
    · exact ⟨_, cover1714⟩
    · exact ⟨_, cover1716⟩

def price : EarlyPrice := ⟨7, 8, 10, 90/100, 80/100, ![822296346110, 625521475190, 6596184828, 4947148152], 821043746049494⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases19


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,1⟩
  bank i := ![bank155 25043, bank155 28173, bank192 28173, bank192 31694, bank203 40111, bank155 45124, bank228 45124, bank237 50764, bank252 81311, bank329 164837, bank356 264035] i
  reserve i := ![0, 1, 2, 3, 6, 3, 10, 13, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 1

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank329 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank356 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1206⟩
    · exact ⟨_, cover1207⟩
    · exact ⟨_, cover1208⟩
    · exact ⟨_, cover1210⟩
    · exact ⟨_, cover1211⟩
    · exact ⟨_, cover1209⟩
    · exact ⟨_, cover1212⟩
    · exact ⟨_, cover1213⟩
    · exact ⟨_, cover1214⟩
    · exact ⟨_, cover1217⟩
    · exact ⟨_, cover1218⟩

def price : EarlyPrice := ⟨4, 1, 10, 95/100, 80/100, ![102788033395, 311285357851, 981624731, 2473580430], 2746550504721329⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases2


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,15⟩
  bank i := ![bank101 4817, bank100 5419, bank100 6858, bank143 8679, bank202 13899, bank247 35655, bank217 102908, bank336 91474, bank294 602179, bank305 2474877] i
  reserve i := ![0, 1, 3, 8, 20, 65, 50, 190, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 9

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank202 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank247 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank217 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank336 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank294 602179
    · exact Checkpoint.EarlyJoinBridgeRanks.rank305 2474877
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1717⟩
    · exact ⟨_, cover1718⟩
    · exact ⟨_, cover1719⟩
    · exact ⟨_, cover1720⟩
    · exact ⟨_, cover1721⟩
    · exact ⟨_, cover1723⟩
    · exact ⟨_, cover1722⟩
    · exact ⟨_, cover1725⟩
    · exact ⟨_, cover1724⟩
    · exact ⟨_, cover1726⟩

def price : EarlyPrice := ⟨7, 15, 9, 85/100, 70/100, ![14451786854292, 5805604427988, 10218943000, 4087587000], 4860924518719527⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases20


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,25⟩
  bank i := ![bank101 4282, bank100 4817, bank100 5419, bank134 6096, bank143 7715, bank193 10983, bank224 22261, bank239 72277, bank307 64247, bank294 475797, bank350 102908] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 16

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank239 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank307 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank294 475797
    · exact Checkpoint.EarlyJoinBridgeRanks.rank350 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1727⟩
    · exact ⟨_, cover1728⟩
    · exact ⟨_, cover1729⟩
    · exact ⟨_, cover1730⟩
    · exact ⟨_, cover1731⟩
    · exact ⟨_, cover1732⟩
    · exact ⟨_, cover1733⟩
    · exact ⟨_, cover1734⟩
    · exact ⟨_, cover1735⟩
    · exact ⟨_, cover1736⟩
    · exact ⟨_, cover1737⟩

def price : EarlyPrice := ⟨7, 25, 10, 75/100, 70/100, ![4630610086431, 1144935750581, 21158070202, 5077950936], 1624577145710160⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases21
