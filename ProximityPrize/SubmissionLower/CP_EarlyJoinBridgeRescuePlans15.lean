import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescuePlans2
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical5_edc31b66ca5c0e55

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,40⟩
  bank i := ![bank101 4817, bank133 4817, bank134 5419, bank142 6096, bank155 6858, bank192 8679, bank222 12355, bank242 19788, bank265 28173, bank323 72277, bank363 102908] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 40, 65, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 38

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank133 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank242 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank265 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank323 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank363 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1310⟩
    · exact ⟨_, cover1311⟩
    · exact ⟨_, cover1312⟩
    · exact ⟨_, cover1313⟩
    · exact ⟨_, cover1314⟩
    · exact ⟨_, cover1315⟩
    · exact ⟨_, cover1316⟩
    · exact ⟨_, cover1317⟩
    · exact ⟨_, cover1318⟩
    · exact ⟨_, cover1319⟩
    · exact ⟨_, cover1320⟩

def price : EarlyPrice := ⟨4, 40, 10, 65/100, 60/100, ![1602453944312, 259707267020, 40720032110, 3054019275], 1011062708392087⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals3


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,44⟩
  bank i := ![bank101 3807, bank135 3807, bank135 4282, bank134 5419, bank141 5419, bank157 6858, bank201 9763, bank298 31694, bank362 91474, bank337 91474, bank322 57109] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 85, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 41

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank135 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank135 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank201 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank298 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank362 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank337 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank322 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1321⟩
    · exact ⟨_, cover1322⟩
    · exact ⟨_, cover1323⟩
    · exact ⟨_, cover1324⟩
    · exact ⟨_, cover1325⟩
    · exact ⟨_, cover1326⟩
    · exact ⟨_, cover1327⟩
    · exact ⟨_, cover1330⟩
    · exact ⟨_, cover1333⟩
    · exact ⟨_, cover1332⟩
    · exact ⟨_, cover1331⟩

def price : EarlyPrice := ⟨4, 44, 10, 65/100, 60/100, ![1566847626490, 261453557385, 43644398980, 2975770980], 1003909241444283⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals4


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,48⟩
  bank i := ![bank100 3384, bank101 3807, bank134 3807, bank134 4282, bank134 5419, bank142 5419, bank193 7715, bank224 13899, bank248 25043, bank337 64247, bank350 91474] i
  reserve i := ![0, 1, 2, 3, 4, 6, 13, 32, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 45

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank248 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank337 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank350 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1334⟩
    · exact ⟨_, cover1335⟩
    · exact ⟨_, cover1336⟩
    · exact ⟨_, cover1337⟩
    · exact ⟨_, cover1338⟩
    · exact ⟨_, cover1339⟩
    · exact ⟨_, cover1340⟩
    · exact ⟨_, cover1341⟩
    · exact ⟨_, cover1342⟩
    · exact ⟨_, cover1343⟩
    · exact ⟨_, cover1344⟩

def price : EarlyPrice := ⟨4, 48, 10, 65/100, 70/100, ![1709288286544, 245986171522, 40623485744, 2538981990], 903439670077711⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals5


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,52⟩
  bank i := ![bank78 3384, bank100 3384, bank101 3807, bank134 4282, bank142 6096, bank194 7715, bank233 13899, bank296 35655, bank350 72277, bank336 57109, bank306 50764] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 49

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank78 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank194 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank296 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank350 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank336 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank306 50764
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1345⟩
    · exact ⟨_, cover1346⟩
    · exact ⟨_, cover1347⟩
    · exact ⟨_, cover1348⟩
    · exact ⟨_, cover1349⟩
    · exact ⟨_, cover1350⟩
    · exact ⟨_, cover1351⟩
    · exact ⟨_, cover1354⟩
    · exact ⟨_, cover1357⟩
    · exact ⟨_, cover1356⟩
    · exact ⟨_, cover1355⟩

def price : EarlyPrice := ⟨4, 52, 10, 65/100, 60/100, ![1463119717879, 235162535614, 44008775498, 2538981990], 842112925020196⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals6


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,56⟩
  bank i := ![bank80 2674, bank100 3008, bank100 3384, bank102 3807, bank134 3807, bank134 4817, bank143 4817, bank193 6858, bank218 13899, bank234 17590, bank320 57109] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 32, 50, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 53

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank80 2674
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 3008
    · exact Checkpoint.EarlyJoinBridgeRanks.rank100 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank102 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank218 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank234 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank320 57109
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1358⟩
    · exact ⟨_, cover1359⟩
    · exact ⟨_, cover1360⟩
    · exact ⟨_, cover1361⟩
    · exact ⟨_, cover1362⟩
    · exact ⟨_, cover1363⟩
    · exact ⟨_, cover1364⟩
    · exact ⟨_, cover1365⟩
    · exact ⟨_, cover1366⟩
    · exact ⟨_, cover1367⟩
    · exact ⟨_, cover1368⟩

def price : EarlyPrice := ⟨4, 56, 10, 60/100, 50/100, ![1244998929382, 179622806105, 32962201776, 1765842120], 708223536035633⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals7


namespace Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,56⟩
  bank i := ![bank135 3807, bank142 4282, bank142 4817, bank142 5419, bank156 5419, bank157 6858, bank194 8679, bank222 9763, bank234 17590, bank264 31694, bank352 81311] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 41

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank135 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank194 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank234 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank264 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank352 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1123⟩
    · exact ⟨_, cover1124⟩
    · exact ⟨_, cover1125⟩
    · exact ⟨_, cover1126⟩
    · exact ⟨_, cover1127⟩
    · exact ⟨_, cover1128⟩
    · exact ⟨_, cover1129⟩
    · exact ⟨_, cover1130⟩
    · exact ⟨_, cover1131⟩
    · exact ⟨_, cover1134⟩
    · exact ⟨_, cover1135⟩

def price : EarlyPrice := ⟨3, 56, 10, 60/100, 60/100, ![1772612161778, 225699340125, 47394065252, 1692661182], 1218970590899005⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.RepricedHelperCases0
