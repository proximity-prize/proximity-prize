import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeCases5
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,25⟩
  bank i := ![bank134 7715, bank141 8679, bank141 9763, bank155 10983, bank193 13899, bank222 19788, bank242 40111, bank262 130242, bank338 115771, bank319 677451, bank375 185441] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 16

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank262 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank338 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank319 677451
    · exact Checkpoint.EarlyJoinBridgeRanks.rank375 185441
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1478⟩
    · exact ⟨_, cover1479⟩
    · exact ⟨_, cover1480⟩
    · exact ⟨_, cover1481⟩
    · exact ⟨_, cover1482⟩
    · exact ⟨_, cover1483⟩
    · exact ⟨_, cover1484⟩
    · exact ⟨_, cover1485⟩
    · exact ⟨_, cover1486⟩
    · exact ⟨_, cover1487⟩
    · exact ⟨_, cover1488⟩

def price : EarlyPrice := ⟨5, 25, 10, 80/100, 70/100, ![6593171948673, 1105695054692, 29878231610, 4780536460], 2764123010705653⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases11


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,1⟩
  bank i := ![bank101 7715, bank101 8679, bank133 9763, bank141 10983, bank156 13899, bank193 17590, bank222 22261, bank224 25043, bank242 35655, bank322 115771, bank362 185441] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 25, 40, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 1

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank133 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank322 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank362 185441
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1557⟩
    · exact ⟨_, cover1558⟩
    · exact ⟨_, cover1559⟩
    · exact ⟨_, cover1560⟩
    · exact ⟨_, cover1561⟩
    · exact ⟨_, cover1562⟩
    · exact ⟨_, cover1563⟩
    · exact ⟨_, cover1564⟩
    · exact ⟨_, cover1565⟩
    · exact ⟨_, cover1568⟩
    · exact ⟨_, cover1569⟩

def price : EarlyPrice := ⟨6, 1, 10, 95/100, 80/100, ![72191624977, 364469712730, 991928756, 4959608108], 677061422081012⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases12


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,3⟩
  bank i := ![bank100 7715, bank101 8679, bank134 9763, bank142 12355, bank157 15636, bank200 19788, bank224 25043, bank247 57109, bank224 130242, bank321 115771, bank362 185441] i
  reserve i := ![0, 1, 3, 6, 10, 16, 25, 65, 50, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 2

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank200 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank247 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank321 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank362 185441
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1570⟩
    · exact ⟨_, cover1571⟩
    · exact ⟨_, cover1572⟩
    · exact ⟨_, cover1573⟩
    · exact ⟨_, cover1574⟩
    · exact ⟨_, cover1575⟩
    · exact ⟨_, cover1576⟩
    · exact ⟨_, cover1579⟩
    · exact ⟨_, cover1577⟩
    · exact ⟨_, cover1581⟩
    · exact ⟨_, cover1582⟩

def price : EarlyPrice := ⟨6, 3, 10, 95/100, 80/100, ![216573391403, 371498008552, 2975765884, 4959608108], 750818686790523⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases13


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,8⟩
  bank i := ![bank100 7715, bank100 8679, bank101 9763, bank134 10983, bank142 12355, bank193 13899, bank222 17590, bank233 35655, bank297 64247, bank231 208621, bank338 102908] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 40, 85, 65, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 4

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank297 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank231 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank338 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1583⟩
    · exact ⟨_, cover1584⟩
    · exact ⟨_, cover1585⟩
    · exact ⟨_, cover1586⟩
    · exact ⟨_, cover1587⟩
    · exact ⟨_, cover1588⟩
    · exact ⟨_, cover1589⟩
    · exact ⟨_, cover1590⟩
    · exact ⟨_, cover1593⟩
    · exact ⟨_, cover1592⟩
    · exact ⟨_, cover1595⟩

def price : EarlyPrice := ⟨6, 8, 10, 90/100, 80/100, ![649717976866, 410982935787, 5450105500, 3406324250], 914593110669245⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases14


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,15⟩
  bank i := ![bank100 6858, bank100 7715, bank134 8679, bank142 10983, bank156 13899, bank221 19788, bank234 31694, bank225 102908, bank297 57109, bank339 91474, bank318 857398] i
  reserve i := ![0, 1, 3, 6, 10, 20, 40, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 9

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank234 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank225 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank297 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank339 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank318 857398
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1596⟩
    · exact ⟨_, cover1597⟩
    · exact ⟨_, cover1598⟩
    · exact ⟨_, cover1599⟩
    · exact ⟨_, cover1600⟩
    · exact ⟨_, cover1601⟩
    · exact ⟨_, cover1602⟩
    · exact ⟨_, cover1603⟩
    · exact ⟨_, cover1605⟩
    · exact ⟨_, cover1607⟩
    · exact ⟨_, cover1608⟩

def price : EarlyPrice := ⟨6, 15, 10, 85/100, 80/100, ![5006686451608, 1699136734946, 10487555216, 3495861916], 2318463496762252⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases15


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,25⟩
  bank i := ![bank101 5419, bank133 6858, bank142 7715, bank156 9763, bank201 17590, bank233 28173, bank261 57109, bank231 164837, bank363 130242, bank317 762132, bank349 146522] i
  reserve i := ![0, 2, 4, 8, 20, 40, 85, 65, 245, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771833
  seedFloor := 16

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank133 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank201 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank261 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank231 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank363 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank317 762132
    · exact Checkpoint.EarlyJoinBridgeRanks.rank349 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1611⟩
    · exact ⟨_, cover1612⟩
    · exact ⟨_, cover1613⟩
    · exact ⟨_, cover1614⟩
    · exact ⟨_, cover1615⟩
    · exact ⟨_, cover1616⟩
    · exact ⟨_, cover1618⟩
    · exact ⟨_, cover1617⟩
    · exact ⟨_, cover1621⟩
    · exact ⟨_, cover1619⟩
    · exact ⟨_, cover1620⟩

def price : EarlyPrice := ⟨6, 25, 10, 75/100, 70/100, ![7417314792636, 1534231632940, 25450024645, 5090021665], 2445508451020151⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases16
