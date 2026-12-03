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

namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,26⟩
  bank i := ![bank222 15636, bank228 15636, bank228 17590, bank222 19788, bank237 19788, bank246 28173, bank253 35655, bank333 72277, bank383 264035, bank385 130242, bank372 164837] i
  reserve i := ![0, 1, 2, 1, 4, 8, 13, 40, 110, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306378
  seedFloor := 26

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank333 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank385 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank372 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover349⟩
    · exact ⟨_, cover351⟩
    · exact ⟨_, cover352⟩
    · exact ⟨_, cover350⟩
    · exact ⟨_, cover353⟩
    · exact ⟨_, cover354⟩
    · exact ⟨_, cover355⟩
    · exact ⟨_, cover356⟩
    · exact ⟨_, cover359⟩
    · exact ⟨_, cover358⟩
    · exact ⟨_, cover357⟩

def price : EarlyPrice := ⟨2, 26, 10, 70/100, 70/100, ![2672460880560, 212942372428, 31073361120, 1195151000], 2982061163970754⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons7


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,27⟩
  bank i := ![bank222 12355, bank228 13899, bank228 15636, bank228 17590, bank228 19788, bank237 22261, bank246 28173, bank271 40111, bank316 50764, bank360 91474, bank383 164837] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 32, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306221
  seedFloor := 27

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank271 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank316 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank360 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover336⟩
    · exact ⟨_, cover337⟩
    · exact ⟨_, cover338⟩
    · exact ⟨_, cover339⟩
    · exact ⟨_, cover340⟩
    · exact ⟨_, cover341⟩
    · exact ⟨_, cover342⟩
    · exact ⟨_, cover343⟩
    · exact ⟨_, cover344⟩
    · exact ⟨_, cover345⟩
    · exact ⟨_, cover346⟩

def price : EarlyPrice := ⟨2, 27, 10, 75/100, 70/100, ![1732586541996, 178561255864, 32268487560, 1195151000], 2334457130426426⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons8


namespace Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,28⟩
  bank i := ![bank204 12355, bank222 12355, bank222 13899, bank228 13899, bank228 15636, bank237 17590, bank246 22261, bank253 31694, bank313 57109, bank346 102908, bank383 130242] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306058
  seedFloor := 28

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank237 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank246 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank253 31694
    · exact Checkpoint.EarlyJoinBridgeRanks.rank313 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank346 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank383 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover325⟩
    · exact ⟨_, cover326⟩
    · exact ⟨_, cover327⟩
    · exact ⟨_, cover328⟩
    · exact ⟨_, cover329⟩
    · exact ⟨_, cover330⟩
    · exact ⟨_, cover331⟩
    · exact ⟨_, cover332⟩
    · exact ⟨_, cover333⟩
    · exact ⟨_, cover334⟩
    · exact ⟨_, cover335⟩

def price : EarlyPrice := ⟨2, 28, 10, 70/100, 70/100, ![1419663978642, 169330098083, 33463617070, 1195151000], 1992442910539868⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuadraticSingletons9


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,29⟩
  bank i := ![bank142 7715, bank156 7715, bank156 8679, bank193 12355, bank227 19788, bank267 45124, bank297 208621, bank378 130242, bank362 1085143, bank378 130242, bank365 164837] i
  reserve i := ![0, 1, 2, 6, 16, 50, 85, 190, 245, 190, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 26

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank267 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank297 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank378 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank362 1085143
    · exact Checkpoint.EarlyJoinBridgeRanks.rank378 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank365 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1274⟩
    · exact ⟨_, cover1275⟩
    · exact ⟨_, cover1276⟩
    · exact ⟨_, cover1277⟩
    · exact ⟨_, cover1278⟩
    · exact ⟨_, cover1279⟩
    · exact ⟨_, cover1280⟩
    · exact ⟨_, cover1282⟩
    · exact ⟨_, cover1283⟩
    · exact ⟨_, cover1282⟩
    · exact ⟨_, cover1281⟩

def price : EarlyPrice := ⟨4, 29, 10, 75/100, 70/100, ![12250715387642, 1369232494893, 35561906100, 3678837750], 3776626676783173⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals0


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,33⟩
  bank i := ![bank134 6858, bank142 6858, bank156 7715, bank192 9763, bank205 9763, bank229 13899, bank249 28173, bank324 72277, bank308 164837, bank365 115771, bank362 422931] i
  reserve i := ![0, 1, 3, 6, 8, 16, 40, 110, 110, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 30

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank205 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank229 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 28173
    · exact Checkpoint.EarlyJoinBridgeRanks.rank324 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank308 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank365 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank362 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1286⟩
    · exact ⟨_, cover1287⟩
    · exact ⟨_, cover1288⟩
    · exact ⟨_, cover1289⟩
    · exact ⟨_, cover1290⟩
    · exact ⟨_, cover1291⟩
    · exact ⟨_, cover1292⟩
    · exact ⟨_, cover1294⟩
    · exact ⟨_, cover1293⟩
    · exact ⟨_, cover1295⟩
    · exact ⟨_, cover1296⟩

def price : EarlyPrice := ⟨4, 33, 10, 70/100, 70/100, ![5433252875115, 609901615890, 32733302420, 2975770980], 1983703768459269⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals1


namespace Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,37⟩
  bank i := ![bank134 4817, bank141 5419, bank142 6096, bank142 6858, bank155 6858, bank193 8679, bank224 19788, bank264 40111, bank375 115771, bank363 164837, bank352 102908] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 245, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514555
  seedFloor := 34

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank264 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank375 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank363 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank352 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1299⟩
    · exact ⟨_, cover1300⟩
    · exact ⟨_, cover1301⟩
    · exact ⟨_, cover1302⟩
    · exact ⟨_, cover1303⟩
    · exact ⟨_, cover1304⟩
    · exact ⟨_, cover1305⟩
    · exact ⟨_, cover1306⟩
    · exact ⟨_, cover1309⟩
    · exact ⟨_, cover1308⟩
    · exact ⟨_, cover1307⟩

def price : EarlyPrice := ⟨4, 37, 10, 70/100, 70/100, ![2374285114732, 321569030305, 44219776520, 3585406950], 1331646117555661⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.QuarticIntervals2
