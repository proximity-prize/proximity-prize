import ProximityPrize.SubmissionLower.R6970Height2313Rescue
import ProximityPrize.SubmissionLower.Band2327_PhysSrc0
import ProximityPrize.SubmissionLower.Band2327_PhysSrc1
import ProximityPrize.SubmissionLower.Band2327_PhysSrc2

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Koala6971.Band2327.RescueData.QuadraticSingletons0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,19⟩
  bank i := ![Koala6971.Band2327.Physical.src433.bank, Koala6971.Band2327.Physical.src434.bank, Koala6971.Band2327.Physical.src435.bank, Koala6971.Band2327.Physical.src436.bank, Koala6971.Band2327.Physical.src437.bank, Koala6971.Band2327.Physical.src438.bank, Koala6971.Band2327.Physical.src439.bank, Koala6971.Band2327.Physical.src441.bank, Koala6971.Band2327.Physical.src442.bank, Koala6971.Band2327.Physical.src440.bank, Koala6971.Band2327.Physical.src442.bank] i
  reserve i := ![0, 1, 3, 4, 8, 13, 32, 65, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307309
  seedFloor := 19

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank433
    · exact Koala6971.Band2327.Physical.rank434
    · exact Koala6971.Band2327.Physical.rank435
    · exact Koala6971.Band2327.Physical.rank436
    · exact Koala6971.Band2327.Physical.rank437
    · exact Koala6971.Band2327.Physical.rank438
    · exact Koala6971.Band2327.Physical.rank439
    · exact Koala6971.Band2327.Physical.rank441
    · exact Koala6971.Band2327.Physical.rank442
    · exact Koala6971.Band2327.Physical.rank440
    · exact Koala6971.Band2327.Physical.rank442
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover433⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover434⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover435⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover436⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover437⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover438⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover439⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover441⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover442⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover440⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover442⟩

def price : EarlyPrice := ⟨2, 19, 10, 12948618096103994374637355/15275167234430842565558272, 331765/411909, ![20572269852771, 1140861488430, 22257134970, 1171449860], 19867112343231776⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons0

namespace Koala6971.Band2327.RescueData.RepricedHelperCases0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,56⟩
  bank i := ![Koala6971.Band2327.Physical.src1123.bank, Koala6971.Band2327.Physical.src1124.bank, Koala6971.Band2327.Physical.src1125.bank, Koala6971.Band2327.Physical.src1126.bank, Koala6971.Band2327.Physical.src1127.bank, Koala6971.Band2327.Physical.src1128.bank, Koala6971.Band2327.Physical.src1129.bank, Koala6971.Band2327.Physical.src1130.bank, Koala6971.Band2327.Physical.src1131.bank, Koala6971.Band2327.Physical.src1134.bank, Koala6971.Band2327.Physical.src1135.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 41

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1123
    · exact Koala6971.Band2327.Physical.rank1124
    · exact Koala6971.Band2327.Physical.rank1125
    · exact Koala6971.Band2327.Physical.rank1126
    · exact Koala6971.Band2327.Physical.rank1127
    · exact Koala6971.Band2327.Physical.rank1128
    · exact Koala6971.Band2327.Physical.rank1129
    · exact Koala6971.Band2327.Physical.rank1130
    · exact Koala6971.Band2327.Physical.rank1131
    · exact Koala6971.Band2327.Physical.rank1134
    · exact Koala6971.Band2327.Physical.rank1135
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1123⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1124⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1125⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1126⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1127⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1128⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1129⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1130⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1131⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1134⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1135⟩

def price : EarlyPrice := ⟨3, 56, 10, 477776671191143/759737234751488, 125130242636332799247229/191264967181896658190336, ![1831458958070, 227775133640, 47380160348, 1692163336], 1232381909556257⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.RepricedHelperCases0

namespace Koala6971.Band2327.RescueData.RepricedHelperCases1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,40⟩
  bank i := ![Koala6971.Band2327.Physical.src1495.bank, Koala6971.Band2327.Physical.src1496.bank, Koala6971.Band2327.Physical.src1497.bank, Koala6971.Band2327.Physical.src1498.bank, Koala6971.Band2327.Physical.src1499.bank, Koala6971.Band2327.Physical.src1500.bank, Koala6971.Band2327.Physical.src1501.bank, Koala6971.Band2327.Physical.src1502.bank, Koala6971.Band2327.Physical.src1505.bank, Koala6971.Band2327.Physical.src1504.bank, Koala6971.Band2327.Physical.src1503.bank] i
  reserve i := ![0, 1, 3, 6, 13, 32, 85, 110, 190, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643189
  seedFloor := 26

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1495
    · exact Koala6971.Band2327.Physical.rank1496
    · exact Koala6971.Band2327.Physical.rank1497
    · exact Koala6971.Band2327.Physical.rank1498
    · exact Koala6971.Band2327.Physical.rank1499
    · exact Koala6971.Band2327.Physical.rank1500
    · exact Koala6971.Band2327.Physical.rank1501
    · exact Koala6971.Band2327.Physical.rank1502
    · exact Koala6971.Band2327.Physical.rank1505
    · exact Koala6971.Band2327.Physical.rank1504
    · exact Koala6971.Band2327.Physical.rank1503
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1495⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1496⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1497⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1498⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1499⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1500⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1501⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1502⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1505⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1504⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1503⟩

def price : EarlyPrice := ⟨5, 40, 10, 638806005110186125179081/956982965417427668566016, 129633/194408, ![7521266589900, 833110044642, 33842975404, 3384311454], 2356696572669846⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.RepricedHelperCases1

namespace Koala6971.Band2327.RescueData.HighQuadraticUpper0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,50⟩
  bank i := ![Koala6971.Band2327.Physical.src145.bank, Koala6971.Band2327.Physical.src146.bank, Koala6971.Band2327.Physical.src147.bank, Koala6971.Band2327.Physical.src148.bank, Koala6971.Band2327.Physical.src149.bank, Koala6971.Band2327.Physical.src150.bank, Koala6971.Band2327.Physical.src151.bank, Koala6971.Band2327.Physical.src152.bank, Koala6971.Band2327.Physical.src153.bank, Koala6971.Band2327.Physical.src154.bank, Koala6971.Band2327.Physical.src155.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 25, 40, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 296041
  seedFloor := 41

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank145
    · exact Koala6971.Band2327.Physical.rank146
    · exact Koala6971.Band2327.Physical.rank147
    · exact Koala6971.Band2327.Physical.rank148
    · exact Koala6971.Band2327.Physical.rank149
    · exact Koala6971.Band2327.Physical.rank150
    · exact Koala6971.Band2327.Physical.rank151
    · exact Koala6971.Band2327.Physical.rank152
    · exact Koala6971.Band2327.Physical.rank153
    · exact Koala6971.Band2327.Physical.rank154
    · exact Koala6971.Band2327.Physical.rank155
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover145⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover146⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover147⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover148⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover149⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover150⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover151⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover152⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover153⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover154⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover155⟩

def price : EarlyPrice := ⟨2, 50, 10, 2757063905367609392135/4197135571673986105344, 1015/1656, ![2002479671348, 250167889826, 61295632650, 1225935900], 1203319634644237⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HighQuadraticUpper0

namespace Koala6971.Band2327.RescueData.HighQuadraticUpper1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,56⟩
  bank i := ![Koala6971.Band2327.Physical.src128.bank, Koala6971.Band2327.Physical.src129.bank, Koala6971.Band2327.Physical.src130.bank, Koala6971.Band2327.Physical.src131.bank, Koala6971.Band2327.Physical.src132.bank, Koala6971.Band2327.Physical.src133.bank, Koala6971.Band2327.Physical.src134.bank, Koala6971.Band2327.Physical.src135.bank, Koala6971.Band2327.Physical.src136.bank, Koala6971.Band2327.Physical.src137.bank, Koala6971.Band2327.Physical.src138.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 25, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 292903
  seedFloor := 51

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank128
    · exact Koala6971.Band2327.Physical.rank129
    · exact Koala6971.Band2327.Physical.rank130
    · exact Koala6971.Band2327.Physical.rank131
    · exact Koala6971.Band2327.Physical.rank132
    · exact Koala6971.Band2327.Physical.rank133
    · exact Koala6971.Band2327.Physical.rank134
    · exact Koala6971.Band2327.Physical.rank135
    · exact Koala6971.Band2327.Physical.rank136
    · exact Koala6971.Band2327.Physical.rank137
    · exact Koala6971.Band2327.Physical.rank138
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover128⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover129⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover130⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover131⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover132⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover133⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover134⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover135⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover136⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover137⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover138⟩

def price : EarlyPrice := ⟨2, 56, 10, 180599819074499/301020703883264, 8197578280062499103673/15013133451571730317312, ![1466474806576, 159893749838, 38139503500, 681075500], 699703883311953⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HighQuadraticUpper1

namespace Koala6971.Band2327.RescueData.QuadraticSingletons1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,20⟩
  bank i := ![Koala6971.Band2327.Physical.src414.bank, Koala6971.Band2327.Physical.src415.bank, Koala6971.Band2327.Physical.src416.bank, Koala6971.Band2327.Physical.src417.bank, Koala6971.Band2327.Physical.src418.bank, Koala6971.Band2327.Physical.src419.bank, Koala6971.Band2327.Physical.src420.bank, Koala6971.Band2327.Physical.src422.bank, Koala6971.Band2327.Physical.src421.bank, Koala6971.Band2327.Physical.src423.bank, Koala6971.Band2327.Physical.src424.bank] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 40, 40, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307193
  seedFloor := 20

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank414
    · exact Koala6971.Band2327.Physical.rank415
    · exact Koala6971.Band2327.Physical.rank416
    · exact Koala6971.Band2327.Physical.rank417
    · exact Koala6971.Band2327.Physical.rank418
    · exact Koala6971.Band2327.Physical.rank419
    · exact Koala6971.Band2327.Physical.rank420
    · exact Koala6971.Band2327.Physical.rank422
    · exact Koala6971.Band2327.Physical.rank421
    · exact Koala6971.Band2327.Physical.rank423
    · exact Koala6971.Band2327.Physical.rank424
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover414⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover415⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover416⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover417⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover418⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover419⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover420⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover422⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover421⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover423⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover424⟩

def price : EarlyPrice := ⟨2, 20, 10, 174297432205027/198850591588352, 274334/358281, ![17985973767000, 960463206560, 23428560750, 1171449860], 16683150767215834⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons1

namespace Koala6971.Band2327.RescueData.QuadraticSingletons10
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,29⟩
  bank i := ![Koala6971.Band2327.Physical.src314.bank, Koala6971.Band2327.Physical.src315.bank, Koala6971.Band2327.Physical.src316.bank, Koala6971.Band2327.Physical.src317.bank, Koala6971.Band2327.Physical.src318.bank, Koala6971.Band2327.Physical.src319.bank, Koala6971.Band2327.Physical.src320.bank, Koala6971.Band2327.Physical.src321.bank, Koala6971.Band2327.Physical.src322.bank, Koala6971.Band2327.Physical.src324.bank, Koala6971.Band2327.Physical.src323.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305888
  seedFloor := 29

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank314
    · exact Koala6971.Band2327.Physical.rank315
    · exact Koala6971.Band2327.Physical.rank316
    · exact Koala6971.Band2327.Physical.rank317
    · exact Koala6971.Band2327.Physical.rank318
    · exact Koala6971.Band2327.Physical.rank319
    · exact Koala6971.Band2327.Physical.rank320
    · exact Koala6971.Band2327.Physical.rank321
    · exact Koala6971.Band2327.Physical.rank322
    · exact Koala6971.Band2327.Physical.rank324
    · exact Koala6971.Band2327.Physical.rank323
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover314⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover315⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover316⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover317⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover318⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover319⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover320⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover321⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover322⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover324⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover323⟩

def price : EarlyPrice := ⟨2, 29, 10, 179464334752055703812147/253073385932532568031232, 144031/212076, ![1653673959004, 169109517826, 34648578740, 1194801020], 1878294304422770⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons10

namespace Koala6971.Band2327.RescueData.QuadraticSingletons11
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,30⟩
  bank i := ![Koala6971.Band2327.Physical.src301.bank, Koala6971.Band2327.Physical.src302.bank, Koala6971.Band2327.Physical.src303.bank, Koala6971.Band2327.Physical.src304.bank, Koala6971.Band2327.Physical.src305.bank, Koala6971.Band2327.Physical.src306.bank, Koala6971.Band2327.Physical.src307.bank, Koala6971.Band2327.Physical.src308.bank, Koala6971.Band2327.Physical.src309.bank, Koala6971.Band2327.Physical.src311.bank, Koala6971.Band2327.Physical.src310.bank] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305713
  seedFloor := 30

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank301
    · exact Koala6971.Band2327.Physical.rank302
    · exact Koala6971.Band2327.Physical.rank303
    · exact Koala6971.Band2327.Physical.rank304
    · exact Koala6971.Band2327.Physical.rank305
    · exact Koala6971.Band2327.Physical.rank306
    · exact Koala6971.Band2327.Physical.rank307
    · exact Koala6971.Band2327.Physical.rank308
    · exact Koala6971.Band2327.Physical.rank309
    · exact Koala6971.Band2327.Physical.rank311
    · exact Koala6971.Band2327.Physical.rank310
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover301⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover302⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover303⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover304⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover305⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover306⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover307⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover308⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover309⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover311⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover310⟩

def price : EarlyPrice := ⟨2, 30, 10, 468834005442233987220619/669692157154952436776960, 46873/64285, ![2165090433760, 208247361826, 38376908320, 1279254382], 1897300456226189⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons11

namespace Koala6971.Band2327.RescueData.QuadraticSingletons12
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,31⟩
  bank i := ![Koala6971.Band2327.Physical.src289.bank, Koala6971.Band2327.Physical.src290.bank, Koala6971.Band2327.Physical.src291.bank, Koala6971.Band2327.Physical.src290.bank, Koala6971.Band2327.Physical.src292.bank, Koala6971.Band2327.Physical.src293.bank, Koala6971.Band2327.Physical.src294.bank, Koala6971.Band2327.Physical.src295.bank, Koala6971.Band2327.Physical.src296.bank, Koala6971.Band2327.Physical.src297.bank, Koala6971.Band2327.Physical.src298.bank] i
  reserve i := ![0, 1, 2, 1, 4, 6, 8, 10, 16, 40, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305532
  seedFloor := 31

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank289
    · exact Koala6971.Band2327.Physical.rank290
    · exact Koala6971.Band2327.Physical.rank291
    · exact Koala6971.Band2327.Physical.rank290
    · exact Koala6971.Band2327.Physical.rank292
    · exact Koala6971.Band2327.Physical.rank293
    · exact Koala6971.Band2327.Physical.rank294
    · exact Koala6971.Band2327.Physical.rank295
    · exact Koala6971.Band2327.Physical.rank296
    · exact Koala6971.Band2327.Physical.rank297
    · exact Koala6971.Band2327.Physical.rank298
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover289⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover290⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover291⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover290⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover292⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover293⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover294⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover295⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover296⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover297⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover298⟩

def price : EarlyPrice := ⟨2, 31, 10, 244610562659713/355532409929728, 2710815717835095054767/4053466247368380776448, ![1651189001157, 184177476207, 37038134730, 1194801020], 1567940469547186⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons12

namespace Koala6971.Band2327.RescueData.QuadraticSingletons13
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,32⟩
  bank i := ![Koala6971.Band2327.Physical.src278.bank, Koala6971.Band2327.Physical.src279.bank, Koala6971.Band2327.Physical.src280.bank, Koala6971.Band2327.Physical.src281.bank, Koala6971.Band2327.Physical.src282.bank, Koala6971.Band2327.Physical.src283.bank, Koala6971.Band2327.Physical.src284.bank, Koala6971.Band2327.Physical.src285.bank, Koala6971.Band2327.Physical.src286.bank, Koala6971.Band2327.Physical.src288.bank, Koala6971.Band2327.Physical.src287.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305346
  seedFloor := 32

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank278
    · exact Koala6971.Band2327.Physical.rank279
    · exact Koala6971.Band2327.Physical.rank280
    · exact Koala6971.Band2327.Physical.rank281
    · exact Koala6971.Band2327.Physical.rank282
    · exact Koala6971.Band2327.Physical.rank283
    · exact Koala6971.Band2327.Physical.rank284
    · exact Koala6971.Band2327.Physical.rank285
    · exact Koala6971.Band2327.Physical.rank286
    · exact Koala6971.Band2327.Physical.rank288
    · exact Koala6971.Band2327.Physical.rank287
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover278⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover279⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover280⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover281⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover282⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover283⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover284⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover285⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover286⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover288⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover287⟩

def price : EarlyPrice := ⟨2, 32, 10, 3102938333580265568075/4435040565641271508992, 5300/7641, ![1325511368895, 175948062944, 39229208550, 1225935900], 1409842188678301⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons13

namespace Koala6971.Band2327.RescueData.QuadraticSingletons14
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,33⟩
  bank i := ![Koala6971.Band2327.Physical.src265.bank, Koala6971.Band2327.Physical.src266.bank, Koala6971.Band2327.Physical.src267.bank, Koala6971.Band2327.Physical.src268.bank, Koala6971.Band2327.Physical.src269.bank, Koala6971.Band2327.Physical.src270.bank, Koala6971.Band2327.Physical.src271.bank, Koala6971.Band2327.Physical.src272.bank, Koala6971.Band2327.Physical.src273.bank, Koala6971.Band2327.Physical.src274.bank, Koala6971.Band2327.Physical.src275.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 16, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 305153
  seedFloor := 33

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank265
    · exact Koala6971.Band2327.Physical.rank266
    · exact Koala6971.Band2327.Physical.rank267
    · exact Koala6971.Band2327.Physical.rank268
    · exact Koala6971.Band2327.Physical.rank269
    · exact Koala6971.Band2327.Physical.rank270
    · exact Koala6971.Band2327.Physical.rank271
    · exact Koala6971.Band2327.Physical.rank272
    · exact Koala6971.Band2327.Physical.rank273
    · exact Koala6971.Band2327.Physical.rank274
    · exact Koala6971.Band2327.Physical.rank275
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover265⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover266⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover267⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover268⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover269⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover270⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover271⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover272⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover273⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover274⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover275⟩

def price : EarlyPrice := ⟨2, 33, 10, 135395425109197/193780548370432, 51217/69275, ![1089912369040, 129260089618, 27201253728, 824295948], 1166272064579372⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons14

namespace Koala6971.Band2327.RescueData.QuadraticSingletons15
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,34⟩
  bank i := ![Koala6971.Band2327.Physical.src254.bank, Koala6971.Band2327.Physical.src255.bank, Koala6971.Band2327.Physical.src256.bank, Koala6971.Band2327.Physical.src257.bank, Koala6971.Band2327.Physical.src258.bank, Koala6971.Band2327.Physical.src259.bank, Koala6971.Band2327.Physical.src260.bank, Koala6971.Band2327.Physical.src261.bank, Koala6971.Band2327.Physical.src262.bank, Koala6971.Band2327.Physical.src263.bank, Koala6971.Band2327.Physical.src264.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 25, 50, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304955
  seedFloor := 34

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank254
    · exact Koala6971.Band2327.Physical.rank255
    · exact Koala6971.Band2327.Physical.rank256
    · exact Koala6971.Band2327.Physical.rank257
    · exact Koala6971.Band2327.Physical.rank258
    · exact Koala6971.Band2327.Physical.rank259
    · exact Koala6971.Band2327.Physical.rank260
    · exact Koala6971.Band2327.Physical.rank261
    · exact Koala6971.Band2327.Physical.rank262
    · exact Koala6971.Band2327.Physical.rank263
    · exact Koala6971.Band2327.Physical.rank264
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover254⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover255⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover256⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover257⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover258⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover259⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover260⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover261⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover262⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover263⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover264⟩

def price : EarlyPrice := ⟨2, 34, 10, 146962202169751/222155307483136, 23198/38121, ![1272396235840, 156049669170, 34601873510, 1017721390], 1118217877399940⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons15

namespace Koala6971.Band2327.RescueData.QuadraticSingletons16
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,35⟩
  bank i := ![Koala6971.Band2327.Physical.src243.bank, Koala6971.Band2327.Physical.src244.bank, Koala6971.Band2327.Physical.src245.bank, Koala6971.Band2327.Physical.src246.bank, Koala6971.Band2327.Physical.src247.bank, Koala6971.Band2327.Physical.src248.bank, Koala6971.Band2327.Physical.src249.bank, Koala6971.Band2327.Physical.src250.bank, Koala6971.Band2327.Physical.src251.bank, Koala6971.Band2327.Physical.src252.bank, Koala6971.Band2327.Physical.src253.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304751
  seedFloor := 35

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank243
    · exact Koala6971.Band2327.Physical.rank244
    · exact Koala6971.Band2327.Physical.rank245
    · exact Koala6971.Band2327.Physical.rank246
    · exact Koala6971.Band2327.Physical.rank247
    · exact Koala6971.Band2327.Physical.rank248
    · exact Koala6971.Band2327.Physical.rank249
    · exact Koala6971.Band2327.Physical.rank250
    · exact Koala6971.Band2327.Physical.rank251
    · exact Koala6971.Band2327.Physical.rank252
    · exact Koala6971.Band2327.Physical.rank253
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover243⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover244⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover245⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover246⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover247⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover248⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover249⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover250⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover251⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover252⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover253⟩

def price : EarlyPrice := ⟨2, 35, 10, 6838771785691/10000223174656, 10971/16016, ![1711551303209, 197115242351, 42035186758, 1201027996], 1177979733834041⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons16

namespace Koala6971.Band2327.RescueData.QuadraticSingletons17
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,36⟩
  bank i := ![Koala6971.Band2327.Physical.src232.bank, Koala6971.Band2327.Physical.src233.bank, Koala6971.Band2327.Physical.src234.bank, Koala6971.Band2327.Physical.src235.bank, Koala6971.Band2327.Physical.src236.bank, Koala6971.Band2327.Physical.src237.bank, Koala6971.Band2327.Physical.src238.bank, Koala6971.Band2327.Physical.src239.bank, Koala6971.Band2327.Physical.src240.bank, Koala6971.Band2327.Physical.src241.bank, Koala6971.Band2327.Physical.src242.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 40, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304541
  seedFloor := 36

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank232
    · exact Koala6971.Band2327.Physical.rank233
    · exact Koala6971.Band2327.Physical.rank234
    · exact Koala6971.Band2327.Physical.rank235
    · exact Koala6971.Band2327.Physical.rank236
    · exact Koala6971.Band2327.Physical.rank237
    · exact Koala6971.Band2327.Physical.rank238
    · exact Koala6971.Band2327.Physical.rank239
    · exact Koala6971.Band2327.Physical.rank240
    · exact Koala6971.Band2327.Physical.rank241
    · exact Koala6971.Band2327.Physical.rank242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover232⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover233⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover234⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover235⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover236⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover237⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover238⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover239⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover240⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover241⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover242⟩

def price : EarlyPrice := ⟨2, 36, 10, 269448275519567/406023047217152, 2493241063571265070273/3414208166049046593536, ![1493217725549, 193814470957, 43124106618, 1197914508], 1095463970755208⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons17

namespace Koala6971.Band2327.RescueData.QuadraticSingletons18
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,37⟩
  bank i := ![Koala6971.Band2327.Physical.src219.bank, Koala6971.Band2327.Physical.src220.bank, Koala6971.Band2327.Physical.src221.bank, Koala6971.Band2327.Physical.src222.bank, Koala6971.Band2327.Physical.src223.bank, Koala6971.Band2327.Physical.src224.bank, Koala6971.Band2327.Physical.src225.bank, Koala6971.Band2327.Physical.src226.bank, Koala6971.Band2327.Physical.src227.bank, Koala6971.Band2327.Physical.src229.bank, Koala6971.Band2327.Physical.src228.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304324
  seedFloor := 37

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank219
    · exact Koala6971.Band2327.Physical.rank220
    · exact Koala6971.Band2327.Physical.rank221
    · exact Koala6971.Band2327.Physical.rank222
    · exact Koala6971.Band2327.Physical.rank223
    · exact Koala6971.Band2327.Physical.rank224
    · exact Koala6971.Band2327.Physical.rank225
    · exact Koala6971.Band2327.Physical.rank226
    · exact Koala6971.Band2327.Physical.rank227
    · exact Koala6971.Band2327.Physical.rank229
    · exact Koala6971.Band2327.Physical.rank228
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover219⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover220⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover221⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover222⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover223⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover224⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover225⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover226⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover227⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover229⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover228⟩

def price : EarlyPrice := ⟨2, 37, 10, 2027639264605141188930359/2992878995829525477064704, 62654/105267, ![1342562037960, 191801933896, 45358771500, 1225935900], 1016228335756454⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons18

namespace Koala6971.Band2327.RescueData.QuadraticSingletons19
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,38⟩
  bank i := ![Koala6971.Band2327.Physical.src204.bank, Koala6971.Band2327.Physical.src205.bank, Koala6971.Band2327.Physical.src206.bank, Koala6971.Band2327.Physical.src207.bank, Koala6971.Band2327.Physical.src208.bank, Koala6971.Band2327.Physical.src209.bank, Koala6971.Band2327.Physical.src210.bank, Koala6971.Band2327.Physical.src211.bank, Koala6971.Band2327.Physical.src212.bank, Koala6971.Band2327.Physical.src213.bank, Koala6971.Band2327.Physical.src214.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 25, 50, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 304102
  seedFloor := 38

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank204
    · exact Koala6971.Band2327.Physical.rank205
    · exact Koala6971.Band2327.Physical.rank206
    · exact Koala6971.Band2327.Physical.rank207
    · exact Koala6971.Band2327.Physical.rank208
    · exact Koala6971.Band2327.Physical.rank209
    · exact Koala6971.Band2327.Physical.rank210
    · exact Koala6971.Band2327.Physical.rank211
    · exact Koala6971.Band2327.Physical.rank212
    · exact Koala6971.Band2327.Physical.rank213
    · exact Koala6971.Band2327.Physical.rank214
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover204⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover205⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover206⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover207⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover208⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover209⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover210⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover211⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover212⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover213⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover214⟩

def price : EarlyPrice := ⟨2, 38, 10, 61017529668342826949437/89556393873009354473472, 30569/51504, ![1103997887639, 139140869402, 31322655102, 824295948], 821681547769878⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons19

namespace Koala6971.Band2327.RescueData.QuadraticSingletons2
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,21⟩
  bank i := ![Koala6971.Band2327.Physical.src403.bank, Koala6971.Band2327.Physical.src404.bank, Koala6971.Band2327.Physical.src405.bank, Koala6971.Band2327.Physical.src407.bank, Koala6971.Band2327.Physical.src406.bank, Koala6971.Band2327.Physical.src408.bank, Koala6971.Band2327.Physical.src409.bank, Koala6971.Band2327.Physical.src410.bank, Koala6971.Band2327.Physical.src411.bank, Koala6971.Band2327.Physical.src412.bank, Koala6971.Band2327.Physical.src413.bank] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 32, 40, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307072
  seedFloor := 21

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank403
    · exact Koala6971.Band2327.Physical.rank404
    · exact Koala6971.Band2327.Physical.rank405
    · exact Koala6971.Band2327.Physical.rank407
    · exact Koala6971.Band2327.Physical.rank406
    · exact Koala6971.Band2327.Physical.rank408
    · exact Koala6971.Band2327.Physical.rank409
    · exact Koala6971.Band2327.Physical.rank410
    · exact Koala6971.Band2327.Physical.rank411
    · exact Koala6971.Band2327.Physical.rank412
    · exact Koala6971.Band2327.Physical.rank413
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover403⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover404⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover405⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover407⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover406⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover408⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover409⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover410⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover411⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover412⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover413⟩

def price : EarlyPrice := ⟨2, 21, 10, 1275383277281203/1567622397165568, 108755/134499, ![14859194612052, 771799011092, 25090354780, 1194801020], 13623880172646783⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons2

namespace Koala6971.Band2327.RescueData.QuadraticSingletons20
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,39⟩
  bank i := ![Koala6971.Band2327.Physical.src193.bank, Koala6971.Band2327.Physical.src194.bank, Koala6971.Band2327.Physical.src195.bank, Koala6971.Band2327.Physical.src196.bank, Koala6971.Band2327.Physical.src197.bank, Koala6971.Band2327.Physical.src198.bank, Koala6971.Band2327.Physical.src199.bank, Koala6971.Band2327.Physical.src200.bank, Koala6971.Band2327.Physical.src201.bank, Koala6971.Band2327.Physical.src202.bank, Koala6971.Band2327.Physical.src203.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 40, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 303874
  seedFloor := 39

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank193
    · exact Koala6971.Band2327.Physical.rank194
    · exact Koala6971.Band2327.Physical.rank195
    · exact Koala6971.Band2327.Physical.rank196
    · exact Koala6971.Band2327.Physical.rank197
    · exact Koala6971.Band2327.Physical.rank198
    · exact Koala6971.Band2327.Physical.rank199
    · exact Koala6971.Band2327.Physical.rank200
    · exact Koala6971.Band2327.Physical.rank201
    · exact Koala6971.Band2327.Physical.rank202
    · exact Koala6971.Band2327.Physical.rank203
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover193⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover194⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover195⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover196⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover197⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover198⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover199⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover200⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover201⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover202⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover203⟩

def price : EarlyPrice := ⟨2, 39, 10, 163221454436231/243222211198976, 1206/1739, ![1448554814546, 173957328006, 38916307388, 997872904], 896056680352966⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons20

namespace Koala6971.Band2327.RescueData.QuadraticSingletons21
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,40⟩
  bank i := ![Koala6971.Band2327.Physical.src176.bank, Koala6971.Band2327.Physical.src177.bank, Koala6971.Band2327.Physical.src178.bank, Koala6971.Band2327.Physical.src179.bank, Koala6971.Band2327.Physical.src180.bank, Koala6971.Band2327.Physical.src181.bank, Koala6971.Band2327.Physical.src182.bank, Koala6971.Band2327.Physical.src183.bank, Koala6971.Band2327.Physical.src184.bank, Koala6971.Band2327.Physical.src185.bank, Koala6971.Band2327.Physical.src186.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 303640
  seedFloor := 40

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank176
    · exact Koala6971.Band2327.Physical.rank177
    · exact Koala6971.Band2327.Physical.rank178
    · exact Koala6971.Band2327.Physical.rank179
    · exact Koala6971.Band2327.Physical.rank180
    · exact Koala6971.Band2327.Physical.rank181
    · exact Koala6971.Band2327.Physical.rank182
    · exact Koala6971.Band2327.Physical.rank183
    · exact Koala6971.Band2327.Physical.rank184
    · exact Koala6971.Band2327.Physical.rank185
    · exact Koala6971.Band2327.Physical.rank186
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover176⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover177⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover178⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover179⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover180⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover181⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover182⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover183⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover184⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover185⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover186⟩

def price : EarlyPrice := ⟨2, 40, 10, 228083542999583/351161683017728, 3555997163054874105079/5107788000122663206912, ![2001841572724, 219152891482, 48040212556, 1201027996], 985509255983981⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons21

namespace Koala6971.Band2327.RescueData.QuadraticSingletons3
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,22⟩
  bank i := ![Koala6971.Band2327.Physical.src392.bank, Koala6971.Band2327.Physical.src393.bank, Koala6971.Band2327.Physical.src394.bank, Koala6971.Band2327.Physical.src395.bank, Koala6971.Band2327.Physical.src396.bank, Koala6971.Band2327.Physical.src397.bank, Koala6971.Band2327.Physical.src398.bank, Koala6971.Band2327.Physical.src399.bank, Koala6971.Band2327.Physical.src402.bank, Koala6971.Band2327.Physical.src400.bank, Koala6971.Band2327.Physical.src401.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 50, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306945
  seedFloor := 22

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank392
    · exact Koala6971.Band2327.Physical.rank393
    · exact Koala6971.Band2327.Physical.rank394
    · exact Koala6971.Band2327.Physical.rank395
    · exact Koala6971.Band2327.Physical.rank396
    · exact Koala6971.Band2327.Physical.rank397
    · exact Koala6971.Band2327.Physical.rank398
    · exact Koala6971.Band2327.Physical.rank399
    · exact Koala6971.Band2327.Physical.rank402
    · exact Koala6971.Band2327.Physical.rank400
    · exact Koala6971.Band2327.Physical.rank401
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover392⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover393⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover394⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover395⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover396⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover397⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover398⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover399⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover402⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover400⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover401⟩

def price : EarlyPrice := ⟨2, 22, 10, 16174315993433/20210241241088, 80561/101150, ![11097762210100, 571715701342, 26045397144, 1183903812], 9904722009641118⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons3

namespace Koala6971.Band2327.RescueData.QuadraticSingletons4
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,23⟩
  bank i := ![Koala6971.Band2327.Physical.src381.bank, Koala6971.Band2327.Physical.src382.bank, Koala6971.Band2327.Physical.src383.bank, Koala6971.Band2327.Physical.src384.bank, Koala6971.Band2327.Physical.src385.bank, Koala6971.Band2327.Physical.src386.bank, Koala6971.Band2327.Physical.src387.bank, Koala6971.Band2327.Physical.src388.bank, Koala6971.Band2327.Physical.src390.bank, Koala6971.Band2327.Physical.src389.bank, Koala6971.Band2327.Physical.src391.bank] i
  reserve i := ![0, 1, 3, 4, 6, 8, 13, 32, 65, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306811
  seedFloor := 23

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank381
    · exact Koala6971.Band2327.Physical.rank382
    · exact Koala6971.Band2327.Physical.rank383
    · exact Koala6971.Band2327.Physical.rank384
    · exact Koala6971.Band2327.Physical.rank385
    · exact Koala6971.Band2327.Physical.rank386
    · exact Koala6971.Band2327.Physical.rank387
    · exact Koala6971.Band2327.Physical.rank388
    · exact Koala6971.Band2327.Physical.rank390
    · exact Koala6971.Band2327.Physical.rank389
    · exact Koala6971.Band2327.Physical.rank391
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover381⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover382⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover383⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover384⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover385⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover386⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover387⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover388⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover390⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover389⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover391⟩

def price : EarlyPrice := ⟨2, 23, 10, 1070485255351580414906783/1348279848075788648710144, 83523/107926, ![47023426385182, 2134180319997, 27479910770, 1194801020], 20921486505485086⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons4

namespace Koala6971.Band2327.RescueData.QuadraticSingletons5
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,24⟩
  bank i := ![Koala6971.Band2327.Physical.src371.bank, Koala6971.Band2327.Physical.src372.bank, Koala6971.Band2327.Physical.src373.bank, Koala6971.Band2327.Physical.src374.bank, Koala6971.Band2327.Physical.src375.bank, Koala6971.Band2327.Physical.src376.bank, Koala6971.Band2327.Physical.src377.bank, Koala6971.Band2327.Physical.src378.bank, Koala6971.Band2327.Physical.src379.bank, Koala6971.Band2327.Physical.src380.bank, Koala6971.Band2327.Physical.src378.bank] i
  reserve i := ![0, 1, 2, 4, 8, 13, 32, 65, 65, 85, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306672
  seedFloor := 24

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank371
    · exact Koala6971.Band2327.Physical.rank372
    · exact Koala6971.Band2327.Physical.rank373
    · exact Koala6971.Band2327.Physical.rank374
    · exact Koala6971.Band2327.Physical.rank375
    · exact Koala6971.Band2327.Physical.rank376
    · exact Koala6971.Band2327.Physical.rank377
    · exact Koala6971.Band2327.Physical.rank378
    · exact Koala6971.Band2327.Physical.rank379
    · exact Koala6971.Band2327.Physical.rank380
    · exact Koala6971.Band2327.Physical.rank378
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover371⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover372⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover373⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover374⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover375⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover376⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover377⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover378⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover379⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover380⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover378⟩

def price : EarlyPrice := ⟨2, 24, 10, 1561440628642951/2102704268640256, 54523/75170, ![10666600697711, 537993017149, 25713815617, 1071429058], 7093453949683382⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons5

namespace Koala6971.Band2327.RescueData.QuadraticSingletons6
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,25⟩
  bank i := ![Koala6971.Band2327.Physical.src360.bank, Koala6971.Band2327.Physical.src361.bank, Koala6971.Band2327.Physical.src362.bank, Koala6971.Band2327.Physical.src363.bank, Koala6971.Band2327.Physical.src364.bank, Koala6971.Band2327.Physical.src365.bank, Koala6971.Band2327.Physical.src366.bank, Koala6971.Band2327.Physical.src367.bank, Koala6971.Band2327.Physical.src368.bank, Koala6971.Band2327.Physical.src369.bank, Koala6971.Band2327.Physical.src370.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 40, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306527
  seedFloor := 25

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank360
    · exact Koala6971.Band2327.Physical.rank361
    · exact Koala6971.Band2327.Physical.rank362
    · exact Koala6971.Band2327.Physical.rank363
    · exact Koala6971.Band2327.Physical.rank364
    · exact Koala6971.Band2327.Physical.rank365
    · exact Koala6971.Band2327.Physical.rank366
    · exact Koala6971.Band2327.Physical.rank367
    · exact Koala6971.Band2327.Physical.rank368
    · exact Koala6971.Band2327.Physical.rank369
    · exact Koala6971.Band2327.Physical.rank370
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover360⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover361⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover362⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover363⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover364⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover365⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover366⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover367⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover368⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover369⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover370⟩

def price : EarlyPrice := ⟨2, 25, 10, 145992439583713/188745470967808, 101114715243351319587207/129853712535703231922176, ![3207280208328, 222825119244, 29869466760, 1194801020], 4139849620590636⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons6

namespace Koala6971.Band2327.RescueData.QuadraticSingletons7
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,26⟩
  bank i := ![Koala6971.Band2327.Physical.src349.bank, Koala6971.Band2327.Physical.src351.bank, Koala6971.Band2327.Physical.src352.bank, Koala6971.Band2327.Physical.src350.bank, Koala6971.Band2327.Physical.src353.bank, Koala6971.Band2327.Physical.src354.bank, Koala6971.Band2327.Physical.src355.bank, Koala6971.Band2327.Physical.src356.bank, Koala6971.Band2327.Physical.src359.bank, Koala6971.Band2327.Physical.src358.bank, Koala6971.Band2327.Physical.src357.bank] i
  reserve i := ![0, 1, 2, 1, 4, 8, 13, 40, 110, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306376
  seedFloor := 26

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank349
    · exact Koala6971.Band2327.Physical.rank351
    · exact Koala6971.Band2327.Physical.rank352
    · exact Koala6971.Band2327.Physical.rank350
    · exact Koala6971.Band2327.Physical.rank353
    · exact Koala6971.Band2327.Physical.rank354
    · exact Koala6971.Band2327.Physical.rank355
    · exact Koala6971.Band2327.Physical.rank356
    · exact Koala6971.Band2327.Physical.rank359
    · exact Koala6971.Band2327.Physical.rank358
    · exact Koala6971.Band2327.Physical.rank357
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover349⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover351⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover352⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover350⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover353⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover354⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover355⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover356⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover359⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover358⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover357⟩

def price : EarlyPrice := ⟨2, 26, 10, 3310112020726777395510531/4662955174793410814935040, 122361/169630, ![2792867719752, 225362944008, 33259989402, 1279254382], 3273097272247899⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons7

namespace Koala6971.Band2327.RescueData.QuadraticSingletons8
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,27⟩
  bank i := ![Koala6971.Band2327.Physical.src336.bank, Koala6971.Band2327.Physical.src337.bank, Koala6971.Band2327.Physical.src338.bank, Koala6971.Band2327.Physical.src339.bank, Koala6971.Band2327.Physical.src340.bank, Koala6971.Band2327.Physical.src341.bank, Koala6971.Band2327.Physical.src342.bank, Koala6971.Band2327.Physical.src343.bank, Koala6971.Band2327.Physical.src344.bank, Koala6971.Band2327.Physical.src345.bank, Koala6971.Band2327.Physical.src346.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 32, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306219
  seedFloor := 27

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank336
    · exact Koala6971.Band2327.Physical.rank337
    · exact Koala6971.Band2327.Physical.rank338
    · exact Koala6971.Band2327.Physical.rank339
    · exact Koala6971.Band2327.Physical.rank340
    · exact Koala6971.Band2327.Physical.rank341
    · exact Koala6971.Band2327.Physical.rank342
    · exact Koala6971.Band2327.Physical.rank343
    · exact Koala6971.Band2327.Physical.rank344
    · exact Koala6971.Band2327.Physical.rank345
    · exact Koala6971.Band2327.Physical.rank346
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover336⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover337⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover338⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover339⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover340⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover341⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover342⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover343⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover344⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover345⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover346⟩

def price : EarlyPrice := ⟨2, 27, 10, 12099161710964701026762303/16039364520028609068400640, 225192/314605, ![1973747816700, 189403748596, 32900000075, 1218541366], 2509203925310719⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons8

namespace Koala6971.Band2327.RescueData.QuadraticSingletons9
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,28⟩
  bank i := ![Koala6971.Band2327.Physical.src325.bank, Koala6971.Band2327.Physical.src326.bank, Koala6971.Band2327.Physical.src327.bank, Koala6971.Band2327.Physical.src328.bank, Koala6971.Band2327.Physical.src329.bank, Koala6971.Band2327.Physical.src330.bank, Koala6971.Band2327.Physical.src331.bank, Koala6971.Band2327.Physical.src332.bank, Koala6971.Band2327.Physical.src333.bank, Koala6971.Band2327.Physical.src334.bank, Koala6971.Band2327.Physical.src335.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 306056
  seedFloor := 28

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank325
    · exact Koala6971.Band2327.Physical.rank326
    · exact Koala6971.Band2327.Physical.rank327
    · exact Koala6971.Band2327.Physical.rank328
    · exact Koala6971.Band2327.Physical.rank329
    · exact Koala6971.Band2327.Physical.rank330
    · exact Koala6971.Band2327.Physical.rank331
    · exact Koala6971.Band2327.Physical.rank332
    · exact Koala6971.Band2327.Physical.rank333
    · exact Koala6971.Band2327.Physical.rank334
    · exact Koala6971.Band2327.Physical.rank335
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover325⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover326⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover327⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover328⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover329⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover330⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover331⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover332⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover333⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover334⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover335⟩

def price : EarlyPrice := ⟨2, 28, 10, 67685978241651963799735/95949204800848646897664, 104501/143955, ![1524654174745, 172696338743, 33628151258, 1201027996], 2145236267392736⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuadraticSingletons9

namespace Koala6971.Band2327.RescueData.CubicSingletons0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,4⟩
  bank i := ![Koala6971.Band2327.Physical.src665.bank, Koala6971.Band2327.Physical.src666.bank, Koala6971.Band2327.Physical.src667.bank, Koala6971.Band2327.Physical.src668.bank, Koala6971.Band2327.Physical.src669.bank, Koala6971.Band2327.Physical.src672.bank, Koala6971.Band2327.Physical.src670.bank, Koala6971.Band2327.Physical.src674.bank, Koala6971.Band2327.Physical.src675.bank] i
  reserve i := ![0, 1, 6, 10, 16, 25, 20, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 4

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank665
    · exact Koala6971.Band2327.Physical.rank666
    · exact Koala6971.Band2327.Physical.rank667
    · exact Koala6971.Band2327.Physical.rank668
    · exact Koala6971.Band2327.Physical.rank669
    · exact Koala6971.Band2327.Physical.rank672
    · exact Koala6971.Band2327.Physical.rank670
    · exact Koala6971.Band2327.Physical.rank674
    · exact Koala6971.Band2327.Physical.rank675
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover665⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover666⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover667⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover668⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover672⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover670⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover674⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover675⟩

def price : EarlyPrice := ⟨3, 4, 8, 4099618046273429/4173309918838784, 533784/656447, ![1168119906187, 600998875773, 4685724190, 2342875640], 12207347573120617⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons0

namespace Koala6971.Band2327.RescueData.CubicSingletons1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,5⟩
  bank i := ![Koala6971.Band2327.Physical.src676.bank, Koala6971.Band2327.Physical.src677.bank, Koala6971.Band2327.Physical.src678.bank, Koala6971.Band2327.Physical.src679.bank, Koala6971.Band2327.Physical.src680.bank, Koala6971.Band2327.Physical.src681.bank, Koala6971.Band2327.Physical.src683.bank, Koala6971.Band2327.Physical.src682.bank, Koala6971.Band2327.Physical.src684.bank, Koala6971.Band2327.Physical.src685.bank, Koala6971.Band2327.Physical.src686.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 8, 10, 25, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 5

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank676
    · exact Koala6971.Band2327.Physical.rank677
    · exact Koala6971.Band2327.Physical.rank678
    · exact Koala6971.Band2327.Physical.rank679
    · exact Koala6971.Band2327.Physical.rank680
    · exact Koala6971.Band2327.Physical.rank681
    · exact Koala6971.Band2327.Physical.rank683
    · exact Koala6971.Band2327.Physical.rank682
    · exact Koala6971.Band2327.Physical.rank684
    · exact Koala6971.Band2327.Physical.rank685
    · exact Koala6971.Band2327.Physical.rank686
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover678⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover679⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover681⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover684⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover685⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover686⟩

def price : EarlyPrice := ⟨3, 5, 10, 545585345161012401419983967/566081058828121304815632384, 1622639/1960233, ![994495417481, 418972183932, 5857149970, 2342875640], 10973250560702713⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons1

namespace Koala6971.Band2327.RescueData.CubicSingletons10
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,14⟩
  bank i := ![Koala6971.Band2327.Physical.src777.bank, Koala6971.Band2327.Physical.src778.bank, Koala6971.Band2327.Physical.src779.bank, Koala6971.Band2327.Physical.src780.bank, Koala6971.Band2327.Physical.src781.bank, Koala6971.Band2327.Physical.src782.bank, Koala6971.Band2327.Physical.src784.bank, Koala6971.Band2327.Physical.src783.bank, Koala6971.Band2327.Physical.src787.bank, Koala6971.Band2327.Physical.src788.bank, Koala6971.Band2327.Physical.src789.bank] i
  reserve i := ![0, 1, 3, 6, 10, 13, 20, 20, 50, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 14

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank777
    · exact Koala6971.Band2327.Physical.rank778
    · exact Koala6971.Band2327.Physical.rank779
    · exact Koala6971.Band2327.Physical.rank780
    · exact Koala6971.Band2327.Physical.rank781
    · exact Koala6971.Band2327.Physical.rank782
    · exact Koala6971.Band2327.Physical.rank784
    · exact Koala6971.Band2327.Physical.rank783
    · exact Koala6971.Band2327.Physical.rank787
    · exact Koala6971.Band2327.Physical.rank788
    · exact Koala6971.Band2327.Physical.rank789
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover778⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover779⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover780⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover781⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover782⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover788⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover789⟩

def price : EarlyPrice := ⟨3, 14, 10, 16306768187029/17819453620224, 197963/256851, ![5178519729792, 773738686992, 13610362992, 1944353272], 8381716340966504⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons10

namespace Koala6971.Band2327.RescueData.CubicSingletons11
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,15⟩
  bank i := ![Koala6971.Band2327.Physical.src790.bank, Koala6971.Band2327.Physical.src791.bank, Koala6971.Band2327.Physical.src792.bank, Koala6971.Band2327.Physical.src793.bank, Koala6971.Band2327.Physical.src794.bank, Koala6971.Band2327.Physical.src795.bank, Koala6971.Band2327.Physical.src796.bank, Koala6971.Band2327.Physical.src798.bank, Koala6971.Band2327.Physical.src800.bank, Koala6971.Band2327.Physical.src801.bank, Koala6971.Band2327.Physical.src802.bank] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 25, 50, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 15

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank790
    · exact Koala6971.Band2327.Physical.rank791
    · exact Koala6971.Band2327.Physical.rank792
    · exact Koala6971.Band2327.Physical.rank793
    · exact Koala6971.Band2327.Physical.rank794
    · exact Koala6971.Band2327.Physical.rank795
    · exact Koala6971.Band2327.Physical.rank796
    · exact Koala6971.Band2327.Physical.rank798
    · exact Koala6971.Band2327.Physical.rank800
    · exact Koala6971.Band2327.Physical.rank801
    · exact Koala6971.Band2327.Physical.rank802
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover791⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover794⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover801⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover802⟩

def price : EarlyPrice := ⟨3, 15, 10, 29298068851997124155762885/32401502052857173071888384, 138166/173181, ![4950605356326, 696419874420, 17921683740, 2389577480], 7947819382753306⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons11

namespace Koala6971.Band2327.RescueData.CubicSingletons12
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,16⟩
  bank i := ![Koala6971.Band2327.Physical.src803.bank, Koala6971.Band2327.Physical.src804.bank, Koala6971.Band2327.Physical.src805.bank, Koala6971.Band2327.Physical.src806.bank, Koala6971.Band2327.Physical.src808.bank, Koala6971.Band2327.Physical.src810.bank, Koala6971.Band2327.Physical.src811.bank, Koala6971.Band2327.Physical.src812.bank, Koala6971.Band2327.Physical.src813.bank] i
  reserve i := ![0, 1, 4, 10, 25, 40, 85, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 16

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank803
    · exact Koala6971.Band2327.Physical.rank804
    · exact Koala6971.Band2327.Physical.rank805
    · exact Koala6971.Band2327.Physical.rank806
    · exact Koala6971.Band2327.Physical.rank808
    · exact Koala6971.Band2327.Physical.rank810
    · exact Koala6971.Band2327.Physical.rank811
    · exact Koala6971.Band2327.Physical.rank812
    · exact Koala6971.Band2327.Physical.rank813
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover808⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover812⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 16, 8, 285885074281429921976263/317739451003392428605440, 42407/59040, ![10504633557807, 1359996893181, 18942111162, 2367783288], 10389604017236693⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons12

namespace Koala6971.Band2327.RescueData.CubicSingletons13
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,17⟩
  bank i := ![Koala6971.Band2327.Physical.src814.bank, Koala6971.Band2327.Physical.src815.bank, Koala6971.Band2327.Physical.src815.bank, Koala6971.Band2327.Physical.src816.bank, Koala6971.Band2327.Physical.src817.bank, Koala6971.Band2327.Physical.src818.bank, Koala6971.Band2327.Physical.src819.bank, Koala6971.Band2327.Physical.src820.bank, Koala6971.Band2327.Physical.src823.bank, Koala6971.Band2327.Physical.src824.bank, Koala6971.Band2327.Physical.src825.bank] i
  reserve i := ![0, 1, 1, 2, 4, 6, 10, 20, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 17

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank814
    · exact Koala6971.Band2327.Physical.rank815
    · exact Koala6971.Band2327.Physical.rank815
    · exact Koala6971.Band2327.Physical.rank816
    · exact Koala6971.Band2327.Physical.rank817
    · exact Koala6971.Band2327.Physical.rank818
    · exact Koala6971.Band2327.Physical.rank819
    · exact Koala6971.Band2327.Physical.rank820
    · exact Koala6971.Band2327.Physical.rank823
    · exact Koala6971.Band2327.Physical.rank824
    · exact Koala6971.Band2327.Physical.rank825
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover817⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover818⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover823⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover825⟩

def price : EarlyPrice := ⟨3, 17, 10, 78762326030429/89783472226304, 55789/71897, ![4525688245872, 573695956676, 20311239730, 2389577480], 6351453945169575⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons13

namespace Koala6971.Band2327.RescueData.CubicSingletons14
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,18⟩
  bank i := ![Koala6971.Band2327.Physical.src826.bank, Koala6971.Band2327.Physical.src827.bank, Koala6971.Band2327.Physical.src828.bank, Koala6971.Band2327.Physical.src829.bank, Koala6971.Band2327.Physical.src830.bank, Koala6971.Band2327.Physical.src833.bank, Koala6971.Band2327.Physical.src835.bank, Koala6971.Band2327.Physical.src834.bank, Koala6971.Band2327.Physical.src836.bank, Koala6971.Band2327.Physical.src835.bank] i
  reserve i := ![0, 1, 2, 4, 10, 32, 85, 65, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 18

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank826
    · exact Koala6971.Band2327.Physical.rank827
    · exact Koala6971.Band2327.Physical.rank828
    · exact Koala6971.Band2327.Physical.rank829
    · exact Koala6971.Band2327.Physical.rank830
    · exact Koala6971.Band2327.Physical.rank833
    · exact Koala6971.Band2327.Physical.rank835
    · exact Koala6971.Band2327.Physical.rank834
    · exact Koala6971.Band2327.Physical.rank836
    · exact Koala6971.Band2327.Physical.rank835
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover826⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover830⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover833⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover835⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover836⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover835⟩

def price : EarlyPrice := ⟨3, 18, 9, 442546978054753/527039733956608, 108577/150730, ![10382720811738, 1206527588006, 17849295464, 1983271472], 8553815296399941⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons14

namespace Koala6971.Band2327.RescueData.CubicSingletons15
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,19⟩
  bank i := ![Koala6971.Band2327.Physical.src837.bank, Koala6971.Band2327.Physical.src838.bank, Koala6971.Band2327.Physical.src839.bank, Koala6971.Band2327.Physical.src840.bank, Koala6971.Band2327.Physical.src841.bank, Koala6971.Band2327.Physical.src842.bank, Koala6971.Band2327.Physical.src844.bank, Koala6971.Band2327.Physical.src846.bank, Koala6971.Band2327.Physical.src847.bank, Koala6971.Band2327.Physical.src849.bank, Koala6971.Band2327.Physical.src848.bank] i
  reserve i := ![0, 1, 2, 4, 8, 16, 25, 40, 65, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 19

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank837
    · exact Koala6971.Band2327.Physical.rank838
    · exact Koala6971.Band2327.Physical.rank839
    · exact Koala6971.Band2327.Physical.rank840
    · exact Koala6971.Band2327.Physical.rank841
    · exact Koala6971.Band2327.Physical.rank842
    · exact Koala6971.Band2327.Physical.rank844
    · exact Koala6971.Band2327.Physical.rank846
    · exact Koala6971.Band2327.Physical.rank847
    · exact Koala6971.Band2327.Physical.rank849
    · exact Koala6971.Band2327.Physical.rank848
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover837⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover838⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover841⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover847⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover849⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 19, 10, 183101320148801/215948875268096, 107368193502725913947219/139076261900842262593536, ![9693085800993, 1076153541269, 15661332846, 1648574952], 7473100784833574⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons15

namespace Koala6971.Band2327.RescueData.CubicSingletons16
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,20⟩
  bank i := ![Koala6971.Band2327.Physical.src850.bank, Koala6971.Band2327.Physical.src851.bank, Koala6971.Band2327.Physical.src852.bank, Koala6971.Band2327.Physical.src853.bank, Koala6971.Band2327.Physical.src854.bank, Koala6971.Band2327.Physical.src855.bank, Koala6971.Band2327.Physical.src857.bank, Koala6971.Band2327.Physical.src859.bank, Koala6971.Band2327.Physical.src860.bank, Koala6971.Band2327.Physical.src861.bank, Koala6971.Band2327.Physical.src862.bank] i
  reserve i := ![0, 1, 2, 4, 8, 16, 25, 40, 65, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 20

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank850
    · exact Koala6971.Band2327.Physical.rank851
    · exact Koala6971.Band2327.Physical.rank852
    · exact Koala6971.Band2327.Physical.rank853
    · exact Koala6971.Band2327.Physical.rank854
    · exact Koala6971.Band2327.Physical.rank855
    · exact Koala6971.Band2327.Physical.rank857
    · exact Koala6971.Band2327.Physical.rank859
    · exact Koala6971.Band2327.Physical.rank860
    · exact Koala6971.Band2327.Physical.rank861
    · exact Koala6971.Band2327.Physical.rank862
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover854⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover855⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover857⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover860⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover861⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 20, 10, 5468835896771/6612909817856, 6097641457285596190617/7883021423638487760896, ![8882055372600, 946971162267, 23553097950, 2355329464], 6810580203353315⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons16

namespace Koala6971.Band2327.RescueData.CubicSingletons17
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,21⟩
  bank i := ![Koala6971.Band2327.Physical.src863.bank, Koala6971.Band2327.Physical.src864.bank, Koala6971.Band2327.Physical.src865.bank, Koala6971.Band2327.Physical.src866.bank, Koala6971.Band2327.Physical.src867.bank, Koala6971.Band2327.Physical.src868.bank, Koala6971.Band2327.Physical.src870.bank, Koala6971.Band2327.Physical.src872.bank, Koala6971.Band2327.Physical.src873.bank, Koala6971.Band2327.Physical.src874.bank, Koala6971.Band2327.Physical.src875.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 21

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank863
    · exact Koala6971.Band2327.Physical.rank864
    · exact Koala6971.Band2327.Physical.rank865
    · exact Koala6971.Band2327.Physical.rank866
    · exact Koala6971.Band2327.Physical.rank867
    · exact Koala6971.Band2327.Physical.rank868
    · exact Koala6971.Band2327.Physical.rank870
    · exact Koala6971.Band2327.Physical.rank872
    · exact Koala6971.Band2327.Physical.rank873
    · exact Koala6971.Band2327.Physical.rank874
    · exact Koala6971.Band2327.Physical.rank875
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover868⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover870⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover872⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover873⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover875⟩

def price : EarlyPrice := ⟨3, 21, 10, 4327341933858941117562919/5302229749823072358105088, 59231/80894, ![50733089657352, 4908979205824, 24730753604, 2355329464], 21570677241528864⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons17

namespace Koala6971.Band2327.RescueData.CubicSingletons18
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,22⟩
  bank i := ![Koala6971.Band2327.Physical.src876.bank, Koala6971.Band2327.Physical.src877.bank, Koala6971.Band2327.Physical.src878.bank, Koala6971.Band2327.Physical.src879.bank, Koala6971.Band2327.Physical.src880.bank, Koala6971.Band2327.Physical.src881.bank, Koala6971.Band2327.Physical.src883.bank, Koala6971.Band2327.Physical.src885.bank, Koala6971.Band2327.Physical.src886.bank, Koala6971.Band2327.Physical.src887.bank, Koala6971.Band2327.Physical.src888.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 22

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank876
    · exact Koala6971.Band2327.Physical.rank877
    · exact Koala6971.Band2327.Physical.rank878
    · exact Koala6971.Band2327.Physical.rank879
    · exact Koala6971.Band2327.Physical.rank880
    · exact Koala6971.Band2327.Physical.rank881
    · exact Koala6971.Band2327.Physical.rank883
    · exact Koala6971.Band2327.Physical.rank885
    · exact Koala6971.Band2327.Physical.rank886
    · exact Koala6971.Band2327.Physical.rank887
    · exact Koala6971.Band2327.Physical.rank888
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover881⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover883⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover885⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover886⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover888⟩

def price : EarlyPrice := ⟨3, 22, 10, 634702895307217/805857145126912, 84878/115235, ![43438679458244, 4029897201524, 25908406232, 2355329464], 17499433527717704⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons18

namespace Koala6971.Band2327.RescueData.CubicSingletons19
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,23⟩
  bank i := ![Koala6971.Band2327.Physical.src889.bank, Koala6971.Band2327.Physical.src890.bank, Koala6971.Band2327.Physical.src891.bank, Koala6971.Band2327.Physical.src892.bank, Koala6971.Band2327.Physical.src893.bank, Koala6971.Band2327.Physical.src894.bank, Koala6971.Band2327.Physical.src899.bank, Koala6971.Band2327.Physical.src900.bank, Koala6971.Band2327.Physical.src902.bank, Koala6971.Band2327.Physical.src901.bank, Koala6971.Band2327.Physical.src903.bank] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 23

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank889
    · exact Koala6971.Band2327.Physical.rank890
    · exact Koala6971.Band2327.Physical.rank891
    · exact Koala6971.Band2327.Physical.rank892
    · exact Koala6971.Band2327.Physical.rank893
    · exact Koala6971.Band2327.Physical.rank894
    · exact Koala6971.Band2327.Physical.rank899
    · exact Koala6971.Band2327.Physical.rank900
    · exact Koala6971.Band2327.Physical.rank902
    · exact Koala6971.Band2327.Physical.rank901
    · exact Koala6971.Band2327.Physical.rank903
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover894⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover900⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover901⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover903⟩

def price : EarlyPrice := ⟨3, 23, 10, 4371346805871225472074963/5513918276640103265730560, 135527/184460, ![35346496210129, 3158204216124, 27479910770, 2389577480], 13373199180426074⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons19

namespace Koala6971.Band2327.RescueData.CubicSingletons2
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,6⟩
  bank i := ![Koala6971.Band2327.Physical.src687.bank, Koala6971.Band2327.Physical.src688.bank, Koala6971.Band2327.Physical.src689.bank, Koala6971.Band2327.Physical.src690.bank, Koala6971.Band2327.Physical.src691.bank, Koala6971.Band2327.Physical.src692.bank, Koala6971.Band2327.Physical.src693.bank, Koala6971.Band2327.Physical.src694.bank, Koala6971.Band2327.Physical.src696.bank, Koala6971.Band2327.Physical.src695.bank, Koala6971.Band2327.Physical.src697.bank] i
  reserve i := ![0, 1, 2, 3, 4, 10, 20, 32, 50, 40, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 6

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank687
    · exact Koala6971.Band2327.Physical.rank688
    · exact Koala6971.Band2327.Physical.rank689
    · exact Koala6971.Band2327.Physical.rank690
    · exact Koala6971.Band2327.Physical.rank691
    · exact Koala6971.Band2327.Physical.rank692
    · exact Koala6971.Band2327.Physical.rank693
    · exact Koala6971.Band2327.Physical.rank694
    · exact Koala6971.Band2327.Physical.rank696
    · exact Koala6971.Band2327.Physical.rank695
    · exact Koala6971.Band2327.Physical.rank697
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover687⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover692⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover693⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover694⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover696⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover695⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover697⟩

def price : EarlyPrice := ⟨3, 6, 10, 415768508745067/428051510853632, 54843/67331, ![1249440790700, 426698222132, 5833019848, 1944353272], 9974378183355806⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons2

namespace Koala6971.Band2327.RescueData.CubicSingletons20
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,24⟩
  bank i := ![Koala6971.Band2327.Physical.src904.bank, Koala6971.Band2327.Physical.src905.bank, Koala6971.Band2327.Physical.src906.bank, Koala6971.Band2327.Physical.src907.bank, Koala6971.Band2327.Physical.src908.bank, Koala6971.Band2327.Physical.src909.bank, Koala6971.Band2327.Physical.src914.bank, Koala6971.Band2327.Physical.src915.bank, Koala6971.Band2327.Physical.src917.bank, Koala6971.Band2327.Physical.src918.bank, Koala6971.Band2327.Physical.src916.bank] i
  reserve i := ![0, 1, 2, 4, 8, 20, 65, 110, 110, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 24

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank904
    · exact Koala6971.Band2327.Physical.rank905
    · exact Koala6971.Band2327.Physical.rank906
    · exact Koala6971.Band2327.Physical.rank907
    · exact Koala6971.Band2327.Physical.rank908
    · exact Koala6971.Band2327.Physical.rank909
    · exact Koala6971.Band2327.Physical.rank914
    · exact Koala6971.Band2327.Physical.rank915
    · exact Koala6971.Band2327.Physical.rank917
    · exact Koala6971.Band2327.Physical.rank918
    · exact Koala6971.Band2327.Physical.rank916
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover918⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 24, 10, 507426941440477/694141365256192, 36419/49630, ![14431260220895, 1291674845635, 28674687230, 2389577480], 6374797963821817⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons20

namespace Koala6971.Band2327.RescueData.CubicSingletons21
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,25⟩
  bank i := ![Koala6971.Band2327.Physical.src919.bank, Koala6971.Band2327.Physical.src920.bank, Koala6971.Band2327.Physical.src921.bank, Koala6971.Band2327.Physical.src922.bank, Koala6971.Band2327.Physical.src923.bank, Koala6971.Band2327.Physical.src926.bank, Koala6971.Band2327.Physical.src928.bank, Koala6971.Band2327.Physical.src929.bank, Koala6971.Band2327.Physical.src930.bank, Koala6971.Band2327.Physical.src929.bank, Koala6971.Band2327.Physical.src927.bank] i
  reserve i := ![0, 1, 4, 8, 20, 50, 110, 110, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 25

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank919
    · exact Koala6971.Band2327.Physical.rank920
    · exact Koala6971.Band2327.Physical.rank921
    · exact Koala6971.Band2327.Physical.rank922
    · exact Koala6971.Band2327.Physical.rank923
    · exact Koala6971.Band2327.Physical.rank926
    · exact Koala6971.Band2327.Physical.rank928
    · exact Koala6971.Band2327.Physical.rank929
    · exact Koala6971.Band2327.Physical.rank930
    · exact Koala6971.Band2327.Physical.rank929
    · exact Koala6971.Band2327.Physical.rank927
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover928⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover930⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 25, 10, 25306652693209/33392353607680, 14121/19100, ![9384772407696, 843558597588, 29869466760, 2389577480], 4550002542596223⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons21

namespace Koala6971.Band2327.RescueData.CubicSingletons22
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,26⟩
  bank i := ![Koala6971.Band2327.Physical.src931.bank, Koala6971.Band2327.Physical.src932.bank, Koala6971.Band2327.Physical.src933.bank, Koala6971.Band2327.Physical.src934.bank, Koala6971.Band2327.Physical.src935.bank, Koala6971.Band2327.Physical.src936.bank, Koala6971.Band2327.Physical.src937.bank, Koala6971.Band2327.Physical.src938.bank, Koala6971.Band2327.Physical.src941.bank, Koala6971.Band2327.Physical.src942.bank, Koala6971.Band2327.Physical.src943.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 20, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 26

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank931
    · exact Koala6971.Band2327.Physical.rank932
    · exact Koala6971.Band2327.Physical.rank933
    · exact Koala6971.Band2327.Physical.rank934
    · exact Koala6971.Band2327.Physical.rank935
    · exact Koala6971.Band2327.Physical.rank936
    · exact Koala6971.Band2327.Physical.rank937
    · exact Koala6971.Band2327.Physical.rank938
    · exact Koala6971.Band2327.Physical.rank941
    · exact Koala6971.Band2327.Physical.rank942
    · exact Koala6971.Band2327.Physical.rank943
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover936⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover942⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 26, 10, 109312514724599/144199022280704, 59107/82480, ![5025496366422, 481654726964, 31145192388, 2395804392], 3038003223811398⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons22

namespace Koala6971.Band2327.RescueData.CubicSingletons23
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,27⟩
  bank i := ![Koala6971.Band2327.Physical.src944.bank, Koala6971.Band2327.Physical.src945.bank, Koala6971.Band2327.Physical.src946.bank, Koala6971.Band2327.Physical.src947.bank, Koala6971.Band2327.Physical.src948.bank, Koala6971.Band2327.Physical.src949.bank, Koala6971.Band2327.Physical.src950.bank, Koala6971.Band2327.Physical.src951.bank, Koala6971.Band2327.Physical.src954.bank, Koala6971.Band2327.Physical.src955.bank, Koala6971.Band2327.Physical.src956.bank] i
  reserve i := ![0, 1, 2, 4, 6, 8, 13, 32, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 27

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank944
    · exact Koala6971.Band2327.Physical.rank945
    · exact Koala6971.Band2327.Physical.rank946
    · exact Koala6971.Band2327.Physical.rank947
    · exact Koala6971.Band2327.Physical.rank948
    · exact Koala6971.Band2327.Physical.rank949
    · exact Koala6971.Band2327.Physical.rank950
    · exact Koala6971.Band2327.Physical.rank951
    · exact Koala6971.Band2327.Physical.rank954
    · exact Koala6971.Band2327.Physical.rank955
    · exact Koala6971.Band2327.Physical.rank956
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover955⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 27, 10, 793274305752091/1083101094608896, 55491/77440, ![3587508056725, 362541672232, 32259022750, 2389577480], 2397688440202826⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons23

namespace Koala6971.Band2327.RescueData.CubicSingletons24
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,28⟩
  bank i := ![Koala6971.Band2327.Physical.src957.bank, Koala6971.Band2327.Physical.src958.bank, Koala6971.Band2327.Physical.src959.bank, Koala6971.Band2327.Physical.src960.bank, Koala6971.Band2327.Physical.src961.bank, Koala6971.Band2327.Physical.src962.bank, Koala6971.Band2327.Physical.src963.bank, Koala6971.Band2327.Physical.src964.bank, Koala6971.Band2327.Physical.src965.bank, Koala6971.Band2327.Physical.src968.bank, Koala6971.Band2327.Physical.src969.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 32, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 28

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank957
    · exact Koala6971.Band2327.Physical.rank958
    · exact Koala6971.Band2327.Physical.rank959
    · exact Koala6971.Band2327.Physical.rank960
    · exact Koala6971.Band2327.Physical.rank961
    · exact Koala6971.Band2327.Physical.rank962
    · exact Koala6971.Band2327.Physical.rank963
    · exact Koala6971.Band2327.Physical.rank964
    · exact Koala6971.Band2327.Physical.rank965
    · exact Koala6971.Band2327.Physical.rank968
    · exact Koala6971.Band2327.Physical.rank969
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover957⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover958⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover959⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover960⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover961⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover962⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover963⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover964⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover965⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover968⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover969⟩

def price : EarlyPrice := ⟨3, 28, 10, 423441031275785758827321/569071495601818362707968, 38218/53003, ![2532485291206, 279304184421, 33453799210, 2389577480], 2035221042032367⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons24

namespace Koala6971.Band2327.RescueData.CubicSingletons25
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,29⟩
  bank i := ![Koala6971.Band2327.Physical.src970.bank, Koala6971.Band2327.Physical.src971.bank, Koala6971.Band2327.Physical.src972.bank, Koala6971.Band2327.Physical.src973.bank, Koala6971.Band2327.Physical.src974.bank, Koala6971.Band2327.Physical.src975.bank, Koala6971.Band2327.Physical.src976.bank, Koala6971.Band2327.Physical.src980.bank, Koala6971.Band2327.Physical.src979.bank, Koala6971.Band2327.Physical.src982.bank, Koala6971.Band2327.Physical.src981.bank] i
  reserve i := ![0, 1, 2, 3, 6, 16, 32, 85, 85, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 29

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank970
    · exact Koala6971.Band2327.Physical.rank971
    · exact Koala6971.Band2327.Physical.rank972
    · exact Koala6971.Band2327.Physical.rank973
    · exact Koala6971.Band2327.Physical.rank974
    · exact Koala6971.Band2327.Physical.rank975
    · exact Koala6971.Band2327.Physical.rank976
    · exact Koala6971.Band2327.Physical.rank980
    · exact Koala6971.Band2327.Physical.rank979
    · exact Koala6971.Band2327.Physical.rank982
    · exact Koala6971.Band2327.Physical.rank981
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2330, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2330, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover979⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 29, 10, 1547487664455187669294069/2113613942158218659627008, 17246/25537, ![1469934916044, 214154912832, 34648578740, 2389577480], 1607630473069331⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons25

namespace Koala6971.Band2327.RescueData.CubicSingletons26
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,30⟩
  bank i := ![Koala6971.Band2327.Physical.src983.bank, Koala6971.Band2327.Physical.src984.bank, Koala6971.Band2327.Physical.src985.bank, Koala6971.Band2327.Physical.src986.bank, Koala6971.Band2327.Physical.src987.bank, Koala6971.Band2327.Physical.src988.bank, Koala6971.Band2327.Physical.src989.bank, Koala6971.Band2327.Physical.src992.bank, Koala6971.Band2327.Physical.src993.bank, Koala6971.Band2327.Physical.src995.bank, Koala6971.Band2327.Physical.src994.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 85, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 30

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank983
    · exact Koala6971.Band2327.Physical.rank984
    · exact Koala6971.Band2327.Physical.rank985
    · exact Koala6971.Band2327.Physical.rank986
    · exact Koala6971.Band2327.Physical.rank987
    · exact Koala6971.Band2327.Physical.rank988
    · exact Koala6971.Band2327.Physical.rank989
    · exact Koala6971.Band2327.Physical.rank992
    · exact Koala6971.Band2327.Physical.rank993
    · exact Koala6971.Band2327.Physical.rank995
    · exact Koala6971.Band2327.Physical.rank994
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover983⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover984⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover985⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover986⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover987⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover988⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover989⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover992⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover993⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover995⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover994⟩

def price : EarlyPrice := ⟨3, 30, 10, 1057336534749314294891331/1513829074133402244874240, 178936/246415, ![2212679201120, 276701068588, 36940839040, 2462743696], 1715645882156038⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons26

namespace Koala6971.Band2327.RescueData.CubicSingletons27
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,31⟩
  bank i := ![Koala6971.Band2327.Physical.src996.bank, Koala6971.Band2327.Physical.src997.bank, Koala6971.Band2327.Physical.src998.bank, Koala6971.Band2327.Physical.src999.bank, Koala6971.Band2327.Physical.src1000.bank, Koala6971.Band2327.Physical.src1001.bank, Koala6971.Band2327.Physical.src1002.bank, Koala6971.Band2327.Physical.src1003.bank, Koala6971.Band2327.Physical.src1006.bank, Koala6971.Band2327.Physical.src1008.bank, Koala6971.Band2327.Physical.src1007.bank] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 32, 65, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 31

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank996
    · exact Koala6971.Band2327.Physical.rank997
    · exact Koala6971.Band2327.Physical.rank998
    · exact Koala6971.Band2327.Physical.rank999
    · exact Koala6971.Band2327.Physical.rank1000
    · exact Koala6971.Band2327.Physical.rank1001
    · exact Koala6971.Band2327.Physical.rank1002
    · exact Koala6971.Band2327.Physical.rank1003
    · exact Koala6971.Band2327.Physical.rank1006
    · exact Koala6971.Band2327.Physical.rank1008
    · exact Koala6971.Band2327.Physical.rank1007
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1007⟩

def price : EarlyPrice := ⟨3, 31, 10, 622745112039187/852536508547072, 32429/48764, ![1396723744569, 191363361845, 30740445372, 1983271472], 1299494983280412⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons27

namespace Koala6971.Band2327.RescueData.CubicSingletons28
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,32⟩
  bank i := ![Koala6971.Band2327.Physical.src1009.bank, Koala6971.Band2327.Physical.src1010.bank, Koala6971.Band2327.Physical.src1011.bank, Koala6971.Band2327.Physical.src1012.bank, Koala6971.Band2327.Physical.src1013.bank, Koala6971.Band2327.Physical.src1014.bank, Koala6971.Band2327.Physical.src1015.bank, Koala6971.Band2327.Physical.src1016.bank, Koala6971.Band2327.Physical.src1019.bank, Koala6971.Band2327.Physical.src1018.bank, Koala6971.Band2327.Physical.src1017.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 25, 65, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 32

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1009
    · exact Koala6971.Band2327.Physical.rank1010
    · exact Koala6971.Band2327.Physical.rank1011
    · exact Koala6971.Band2327.Physical.rank1012
    · exact Koala6971.Band2327.Physical.rank1013
    · exact Koala6971.Band2327.Physical.rank1014
    · exact Koala6971.Band2327.Physical.rank1015
    · exact Koala6971.Band2327.Physical.rank1016
    · exact Koala6971.Band2327.Physical.rank1019
    · exact Koala6971.Band2327.Physical.rank1018
    · exact Koala6971.Band2327.Physical.rank1017
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1009⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1010⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1011⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1012⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1013⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1014⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1015⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1016⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1019⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1018⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1017⟩

def price : EarlyPrice := ⟨3, 32, 10, 581904898351603/820228095213568, 8428/11729, ![1240763824710, 184725051771, 31732070916, 1983271472], 1205605259364897⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons28

namespace Koala6971.Band2327.RescueData.CubicSingletons29
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,33⟩
  bank i := ![Koala6971.Band2327.Physical.src1020.bank, Koala6971.Band2327.Physical.src1021.bank, Koala6971.Band2327.Physical.src1022.bank, Koala6971.Band2327.Physical.src1023.bank, Koala6971.Band2327.Physical.src1024.bank, Koala6971.Band2327.Physical.src1025.bank, Koala6971.Band2327.Physical.src1026.bank, Koala6971.Band2327.Physical.src1027.bank, Koala6971.Band2327.Physical.src1030.bank, Koala6971.Band2327.Physical.src1031.bank, Koala6971.Band2327.Physical.src1032.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 33

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1020
    · exact Koala6971.Band2327.Physical.rank1021
    · exact Koala6971.Band2327.Physical.rank1022
    · exact Koala6971.Band2327.Physical.rank1023
    · exact Koala6971.Band2327.Physical.rank1024
    · exact Koala6971.Band2327.Physical.rank1025
    · exact Koala6971.Band2327.Physical.rank1026
    · exact Koala6971.Band2327.Physical.rank1027
    · exact Koala6971.Band2327.Physical.rank1030
    · exact Koala6971.Band2327.Physical.rank1031
    · exact Koala6971.Band2327.Physical.rank1032
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1020⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1021⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1022⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1023⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1024⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1025⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1026⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1027⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1030⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1031⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1032⟩

def price : EarlyPrice := ⟨3, 33, 10, 571764876764183/816381855531008, 8539/11674, ![1521998762064, 231973847756, 39427690720, 2389577480], 1312420753706736⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons29
