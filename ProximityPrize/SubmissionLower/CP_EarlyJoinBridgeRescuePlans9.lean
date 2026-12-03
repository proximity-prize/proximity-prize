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

namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,40⟩
  bank i := ![bank60 4282, bank78 4282, bank101 4817, bank134 6096, bank156 8679, bank218 15636, bank260 50764, bank259 164837, bank320 72277, bank305 1738186, bank294 422931] i
  reserve i := ![0, 1, 3, 6, 13, 32, 110, 145, 190, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900472
  seedFloor := 26

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank60 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank78 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank218 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank260 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank259 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank320 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank305 1738186
    · exact Checkpoint.EarlyJoinBridgeRanks.rank294 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1738⟩
    · exact ⟨_, cover1739⟩
    · exact ⟨_, cover1740⟩
    · exact ⟨_, cover1741⟩
    · exact ⟨_, cover1742⟩
    · exact ⟨_, cover1743⟩
    · exact ⟨_, cover1744⟩
    · exact ⟨_, cover1745⟩
    · exact ⟨_, cover1747⟩
    · exact ⟨_, cover1748⟩
    · exact ⟨_, cover1746⟩

def price : EarlyPrice := ⟨7, 40, 10, 70/100, 70/100, ![27066535270804, 4126327785744, 23544431568, 3531675168], 5129857704338327⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases22


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,3⟩
  bank i := ![bank196 22261, bank195 25043, bank192 31694, bank222 40111, bank236 50764, bank242 64247, bank242 130242, bank312 130242, bank342 208621, bank379 334168] i
  reserve i := ![0, 1, 3, 8, 13, 20, 32, 50, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 2

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank312 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank342 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank379 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1219⟩
    · exact ⟨_, cover1220⟩
    · exact ⟨_, cover1221⟩
    · exact ⟨_, cover1222⟩
    · exact ⟨_, cover1223⟩
    · exact ⟨_, cover1224⟩
    · exact ⟨_, cover1225⟩
    · exact ⟨_, cover1227⟩
    · exact ⟨_, cover1229⟩
    · exact ⟨_, cover1230⟩

def price : EarlyPrice := ⟨4, 3, 9, 95/100, 80/100, ![390269126344, 403048770466, 3515327830, 3515333850], 2789271409339681⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases3


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,8⟩
  bank i := ![bank155 22261, bank156 25043, bank193 28173, bank222 45124, bank241 64247, bank249 91474, bank329 146522, bank249 375939, bank297 964572, bank377 422931] i
  reserve i := ![0, 1, 3, 10, 20, 32, 65, 50, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 4

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank241 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank329 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 375939
    · exact Checkpoint.EarlyJoinBridgeRanks.rank297 964572
    · exact Checkpoint.EarlyJoinBridgeRanks.rank377 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1231⟩
    · exact ⟨_, cover1232⟩
    · exact ⟨_, cover1233⟩
    · exact ⟨_, cover1234⟩
    · exact ⟨_, cover1235⟩
    · exact ⟨_, cover1236⟩
    · exact ⟨_, cover1240⟩
    · exact ⟨_, cover1238⟩
    · exact ⟨_, cover1241⟩
    · exact ⟨_, cover1242⟩

def price : EarlyPrice := ⟨4, 8, 9, 95/100, 80/100, ![3004010949912, 1137350208646, 9561042220, 3585406950], 5131912042633159⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases4


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,15⟩
  bank i := ![bank156 17590, bank195 19788, bank192 22261, bank203 25043, bank192 28173, bank221 31694, bank228 50764, bank253 57109, bank326 164837, bank297 762132, bank368 264035] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 25, 85, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 9

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank326 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank297 762132
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1243⟩
    · exact ⟨_, cover1244⟩
    · exact ⟨_, cover1245⟩
    · exact ⟨_, cover1247⟩
    · exact ⟨_, cover1246⟩
    · exact ⟨_, cover1248⟩
    · exact ⟨_, cover1249⟩
    · exact ⟨_, cover1250⟩
    · exact ⟨_, cover1254⟩
    · exact ⟨_, cover1253⟩
    · exact ⟨_, cover1255⟩

def price : EarlyPrice := ⟨4, 15, 10, 90/100, 80/100, ![4450390552272, 910409468296, 14878781008, 2975770980], 4378004540298008⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases5


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,25⟩
  bank i := ![bank196 12355, bank195 13899, bank203 17590, bank222 22261, bank237 40111, bank300 72277, bank249 208621, bank368 185441, bank351 762132, bank362 2784236] i
  reserve i := ![0, 1, 4, 8, 20, 50, 50, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 16

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank196 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank195 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank203 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank300 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank368 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank351 762132
    · exact Checkpoint.EarlyJoinBridgeRanks.rank362 2784236
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1258⟩
    · exact ⟨_, cover1259⟩
    · exact ⟨_, cover1260⟩
    · exact ⟨_, cover1261⟩
    · exact ⟨_, cover1262⟩
    · exact ⟨_, cover1264⟩
    · exact ⟨_, cover1263⟩
    · exact ⟨_, cover1265⟩
    · exact ⟨_, cover1266⟩
    · exact ⟨_, cover1267⟩

def price : EarlyPrice := ⟨4, 25, 9, 80/100, 70/100, ![27097084060228, 3339521140581, 24797959004, 2975770980], 9917002953896599⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases6


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,1⟩
  bank i := ![bank134 12355, bank141 13899, bank141 15636, bank155 17590, bank193 22261, bank221 28173, bank233 40111, bank232 57109, bank249 57109, bank364 234698] i
  reserve i := ![0, 1, 2, 4, 8, 13, 25, 32, 40, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 1

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank232 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank364 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1427⟩
    · exact ⟨_, cover1428⟩
    · exact ⟨_, cover1429⟩
    · exact ⟨_, cover1430⟩
    · exact ⟨_, cover1431⟩
    · exact ⟨_, cover1432⟩
    · exact ⟨_, cover1433⟩
    · exact ⟨_, cover1434⟩
    · exact ⟨_, cover1435⟩
    · exact ⟨_, cover1438⟩

def price : EarlyPrice := ⟨5, 1, 9, 95/100, 80/100, ![91367227306, 369000989707, 972463906, 3889830644], 1197831060151010⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases7
