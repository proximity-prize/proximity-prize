import ProximityPrize.SubmissionLower.R6970Height2313Rescue
import ProximityPrize.SubmissionLower.Band2327_PhysSrc0
import ProximityPrize.SubmissionLower.Band2327_PhysSrc1
import ProximityPrize.SubmissionLower.Band2327_PhysSrc2

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Koala6971.Band2327.RescueData.CubicSingletons3
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,7⟩
  bank i := ![Koala6971.Band2327.Physical.src698.bank, Koala6971.Band2327.Physical.src699.bank, Koala6971.Band2327.Physical.src700.bank, Koala6971.Band2327.Physical.src701.bank, Koala6971.Band2327.Physical.src702.bank, Koala6971.Band2327.Physical.src703.bank, Koala6971.Band2327.Physical.src704.bank, Koala6971.Band2327.Physical.src705.bank, Koala6971.Band2327.Physical.src706.bank] i
  reserve i := ![0, 2, 4, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 7

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank698
    · exact Koala6971.Band2327.Physical.rank699
    · exact Koala6971.Band2327.Physical.rank700
    · exact Koala6971.Band2327.Physical.rank701
    · exact Koala6971.Band2327.Physical.rank702
    · exact Koala6971.Band2327.Physical.rank703
    · exact Koala6971.Band2327.Physical.rank704
    · exact Koala6971.Band2327.Physical.rank705
    · exact Koala6971.Band2327.Physical.rank706
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover698⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover699⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover700⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover703⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover706⟩

def price : EarlyPrice := ⟨3, 7, 8, 594660187740209/616237528776704, 236981/290796, ![1784168429680, 539577662402, 8200004540, 2342875640], 10484422358847779⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons3

namespace Koala6971.Band2327.RescueData.CubicSingletons30
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,34⟩
  bank i := ![Koala6971.Band2327.Physical.src1033.bank, Koala6971.Band2327.Physical.src1034.bank, Koala6971.Band2327.Physical.src1035.bank, Koala6971.Band2327.Physical.src1036.bank, Koala6971.Band2327.Physical.src1037.bank, Koala6971.Band2327.Physical.src1038.bank, Koala6971.Band2327.Physical.src1039.bank, Koala6971.Band2327.Physical.src1040.bank, Koala6971.Band2327.Physical.src1043.bank, Koala6971.Band2327.Physical.src1045.bank, Koala6971.Band2327.Physical.src1044.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 20, 40, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 34

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1033
    · exact Koala6971.Band2327.Physical.rank1034
    · exact Koala6971.Band2327.Physical.rank1035
    · exact Koala6971.Band2327.Physical.rank1036
    · exact Koala6971.Band2327.Physical.rank1037
    · exact Koala6971.Band2327.Physical.rank1038
    · exact Koala6971.Band2327.Physical.rank1039
    · exact Koala6971.Band2327.Physical.rank1040
    · exact Koala6971.Band2327.Physical.rank1043
    · exact Koala6971.Band2327.Physical.rank1045
    · exact Koala6971.Band2327.Physical.rank1044
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1033⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1034⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1035⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1036⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1037⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1038⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1039⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1040⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1043⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1045⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1044⟩

def price : EarlyPrice := ⟨3, 34, 10, 16147761937093/24023700471808, 14953/21986, ![1384736544100, 225209044536, 40622467180, 2389577480], 1192840825330558⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons30

namespace Koala6971.Band2327.RescueData.CubicSingletons31
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,35⟩
  bank i := ![Koala6971.Band2327.Physical.src1046.bank, Koala6971.Band2327.Physical.src1047.bank, Koala6971.Band2327.Physical.src1048.bank, Koala6971.Band2327.Physical.src1049.bank, Koala6971.Band2327.Physical.src1050.bank, Koala6971.Band2327.Physical.src1051.bank, Koala6971.Band2327.Physical.src1052.bank, Koala6971.Band2327.Physical.src1053.bank, Koala6971.Band2327.Physical.src1056.bank, Koala6971.Band2327.Physical.src1057.bank, Koala6971.Band2327.Physical.src1058.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 35

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1046
    · exact Koala6971.Band2327.Physical.rank1047
    · exact Koala6971.Band2327.Physical.rank1048
    · exact Koala6971.Band2327.Physical.rank1049
    · exact Koala6971.Band2327.Physical.rank1050
    · exact Koala6971.Band2327.Physical.rank1051
    · exact Koala6971.Band2327.Physical.rank1052
    · exact Koala6971.Band2327.Physical.rank1053
    · exact Koala6971.Band2327.Physical.rank1056
    · exact Koala6971.Band2327.Physical.rank1057
    · exact Koala6971.Band2327.Physical.rank1058
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1046⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1047⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1048⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1049⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1050⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1051⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1052⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1053⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1056⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1057⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1058⟩

def price : EarlyPrice := ⟨3, 35, 10, 78653878479452434516465/116631196957853658120192, 71929/117552, ![1683450658270, 218285297399, 35619576595, 2035421860], 1115874089995492⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons31

namespace Koala6971.Band2327.RescueData.CubicSingletons32
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,36⟩
  bank i := ![Koala6971.Band2327.Physical.src1059.bank, Koala6971.Band2327.Physical.src1060.bank, Koala6971.Band2327.Physical.src1061.bank, Koala6971.Band2327.Physical.src1062.bank, Koala6971.Band2327.Physical.src1063.bank, Koala6971.Band2327.Physical.src1064.bank, Koala6971.Band2327.Physical.src1065.bank, Koala6971.Band2327.Physical.src1066.bank, Koala6971.Band2327.Physical.src1069.bank, Koala6971.Band2327.Physical.src1070.bank] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 40, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 36

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1059
    · exact Koala6971.Band2327.Physical.rank1060
    · exact Koala6971.Band2327.Physical.rank1061
    · exact Koala6971.Band2327.Physical.rank1062
    · exact Koala6971.Band2327.Physical.rank1063
    · exact Koala6971.Band2327.Physical.rank1064
    · exact Koala6971.Band2327.Physical.rank1065
    · exact Koala6971.Band2327.Physical.rank1066
    · exact Koala6971.Band2327.Physical.rank1069
    · exact Koala6971.Band2327.Physical.rank1070
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1059⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1060⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1061⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1062⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1063⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1064⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1065⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1066⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1069⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1070⟩

def price : EarlyPrice := ⟨3, 36, 9, 20079258400001/29100299780096, 4483/6658, ![1031069648583, 162234280473, 29674092858, 1648574952], 927083259865196⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons32

namespace Koala6971.Band2327.RescueData.CubicSingletons33
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,37⟩
  bank i := ![Koala6971.Band2327.Physical.src1071.bank, Koala6971.Band2327.Physical.src1072.bank, Koala6971.Band2327.Physical.src1073.bank, Koala6971.Band2327.Physical.src1074.bank, Koala6971.Band2327.Physical.src1075.bank, Koala6971.Band2327.Physical.src1076.bank, Koala6971.Band2327.Physical.src1077.bank, Koala6971.Band2327.Physical.src1078.bank, Koala6971.Band2327.Physical.src1081.bank, Koala6971.Band2327.Physical.src1082.bank, Koala6971.Band2327.Physical.src1083.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 85, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 37

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1071
    · exact Koala6971.Band2327.Physical.rank1072
    · exact Koala6971.Band2327.Physical.rank1073
    · exact Koala6971.Band2327.Physical.rank1074
    · exact Koala6971.Band2327.Physical.rank1075
    · exact Koala6971.Band2327.Physical.rank1076
    · exact Koala6971.Band2327.Physical.rank1077
    · exact Koala6971.Band2327.Physical.rank1078
    · exact Koala6971.Band2327.Physical.rank1081
    · exact Koala6971.Band2327.Physical.rank1082
    · exact Koala6971.Band2327.Physical.rank1083
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1071⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1072⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1073⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1074⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1075⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1076⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1077⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1078⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1081⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1082⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1083⟩

def price : EarlyPrice := ⟨3, 37, 10, 20291970315043/29563596832768, 643/890, ![1991307667290, 264062142626, 44206802700, 2389577480], 1170225463154497⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons33

namespace Koala6971.Band2327.RescueData.CubicSingletons34
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,38⟩
  bank i := ![Koala6971.Band2327.Physical.src1084.bank, Koala6971.Band2327.Physical.src1085.bank, Koala6971.Band2327.Physical.src1086.bank, Koala6971.Band2327.Physical.src1087.bank, Koala6971.Band2327.Physical.src1088.bank, Koala6971.Band2327.Physical.src1089.bank, Koala6971.Band2327.Physical.src1090.bank, Koala6971.Band2327.Physical.src1091.bank, Koala6971.Band2327.Physical.src1094.bank, Koala6971.Band2327.Physical.src1095.bank, Koala6971.Band2327.Physical.src1096.bank] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 38

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1084
    · exact Koala6971.Band2327.Physical.rank1085
    · exact Koala6971.Band2327.Physical.rank1086
    · exact Koala6971.Band2327.Physical.rank1087
    · exact Koala6971.Band2327.Physical.rank1088
    · exact Koala6971.Band2327.Physical.rank1089
    · exact Koala6971.Band2327.Physical.rank1090
    · exact Koala6971.Band2327.Physical.rank1091
    · exact Koala6971.Band2327.Physical.rank1094
    · exact Koala6971.Band2327.Physical.rank1095
    · exact Koala6971.Band2327.Physical.rank1096
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1084⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1085⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1086⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1087⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1088⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1089⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1090⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1091⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1094⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1095⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1096⟩

def price : EarlyPrice := ⟨3, 38, 10, 73207284670679/110631839596544, 15051012848170745308939/24334371007270018351104, ![1352789684986, 196001814122, 38672683235, 2035421860], 941361797065000⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons34

namespace Koala6971.Band2327.RescueData.CubicSingletons35
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,39⟩
  bank i := ![Koala6971.Band2327.Physical.src1097.bank, Koala6971.Band2327.Physical.src1098.bank, Koala6971.Band2327.Physical.src1099.bank, Koala6971.Band2327.Physical.src1100.bank, Koala6971.Band2327.Physical.src1101.bank, Koala6971.Band2327.Physical.src1102.bank, Koala6971.Band2327.Physical.src1103.bank, Koala6971.Band2327.Physical.src1106.bank, Koala6971.Band2327.Physical.src1109.bank, Koala6971.Band2327.Physical.src1108.bank, Koala6971.Band2327.Physical.src1107.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 39

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1097
    · exact Koala6971.Band2327.Physical.rank1098
    · exact Koala6971.Band2327.Physical.rank1099
    · exact Koala6971.Band2327.Physical.rank1100
    · exact Koala6971.Band2327.Physical.rank1101
    · exact Koala6971.Band2327.Physical.rank1102
    · exact Koala6971.Band2327.Physical.rank1103
    · exact Koala6971.Band2327.Physical.rank1106
    · exact Koala6971.Band2327.Physical.rank1109
    · exact Koala6971.Band2327.Physical.rank1108
    · exact Koala6971.Band2327.Physical.rank1107
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1097⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1098⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1099⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1100⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1101⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1102⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1103⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1106⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1109⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1108⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1107⟩

def price : EarlyPrice := ⟨3, 39, 10, 204306776929337/321580603277312, 16556/27591, ![1589057255065, 245382506646, 47810596050, 2451846600], 1050766203674921⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons35

namespace Koala6971.Band2327.RescueData.CubicSingletons36
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,40⟩
  bank i := ![Koala6971.Band2327.Physical.src1110.bank, Koala6971.Band2327.Physical.src1111.bank, Koala6971.Band2327.Physical.src1112.bank, Koala6971.Band2327.Physical.src1113.bank, Koala6971.Band2327.Physical.src1114.bank, Koala6971.Band2327.Physical.src1115.bank, Koala6971.Band2327.Physical.src1116.bank, Koala6971.Band2327.Physical.src1117.bank, Koala6971.Band2327.Physical.src1118.bank, Koala6971.Band2327.Physical.src1121.bank, Koala6971.Band2327.Physical.src1122.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 13, 20, 40, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385913
  seedFloor := 40

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1110
    · exact Koala6971.Band2327.Physical.rank1111
    · exact Koala6971.Band2327.Physical.rank1112
    · exact Koala6971.Band2327.Physical.rank1113
    · exact Koala6971.Band2327.Physical.rank1114
    · exact Koala6971.Band2327.Physical.rank1115
    · exact Koala6971.Band2327.Physical.rank1116
    · exact Koala6971.Band2327.Physical.rank1117
    · exact Koala6971.Band2327.Physical.rank1118
    · exact Koala6971.Band2327.Physical.rank1121
    · exact Koala6971.Band2327.Physical.rank1122
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1110⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1111⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1112⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1113⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1114⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1115⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1116⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1117⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1118⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1121⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1122⟩

def price : EarlyPrice := ⟨3, 40, 10, 124575035913415625701507/187898163038044853108736, 64853/105504, ![1513391232682, 191956793608, 33842975404, 1692163336], 891567596916738⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons36

namespace Koala6971.Band2327.RescueData.CubicSingletons4
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,8⟩
  bank i := ![Koala6971.Band2327.Physical.src707.bank, Koala6971.Band2327.Physical.src708.bank, Koala6971.Band2327.Physical.src709.bank, Koala6971.Band2327.Physical.src710.bank, Koala6971.Band2327.Physical.src711.bank, Koala6971.Band2327.Physical.src712.bank, Koala6971.Band2327.Physical.src714.bank, Koala6971.Band2327.Physical.src713.bank, Koala6971.Band2327.Physical.src715.bank, Koala6971.Band2327.Physical.src716.bank] i
  reserve i := ![0, 1, 2, 4, 10, 16, 32, 32, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 8

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank707
    · exact Koala6971.Band2327.Physical.rank708
    · exact Koala6971.Band2327.Physical.rank709
    · exact Koala6971.Band2327.Physical.rank710
    · exact Koala6971.Band2327.Physical.rank711
    · exact Koala6971.Band2327.Physical.rank712
    · exact Koala6971.Band2327.Physical.rank714
    · exact Koala6971.Band2327.Physical.rank713
    · exact Koala6971.Band2327.Physical.rank715
    · exact Koala6971.Band2327.Physical.rank716
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover708⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover712⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover714⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover713⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover715⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover716⟩

def price : EarlyPrice := ⟨3, 8, 9, 104834302863143/111471019163648, 240884/289311, ![1544944609827, 395074928570, 9371433330, 2342875640], 9372937101055149⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons4

namespace Koala6971.Band2327.RescueData.CubicSingletons5
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,9⟩
  bank i := ![Koala6971.Band2327.Physical.src717.bank, Koala6971.Band2327.Physical.src718.bank, Koala6971.Band2327.Physical.src719.bank, Koala6971.Band2327.Physical.src720.bank, Koala6971.Band2327.Physical.src721.bank, Koala6971.Band2327.Physical.src722.bank, Koala6971.Band2327.Physical.src723.bank, Koala6971.Band2327.Physical.src725.bank, Koala6971.Band2327.Physical.src727.bank, Koala6971.Band2327.Physical.src728.bank, Koala6971.Band2327.Physical.src729.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 9

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank717
    · exact Koala6971.Band2327.Physical.rank718
    · exact Koala6971.Band2327.Physical.rank719
    · exact Koala6971.Band2327.Physical.rank720
    · exact Koala6971.Band2327.Physical.rank721
    · exact Koala6971.Band2327.Physical.rank722
    · exact Koala6971.Band2327.Physical.rank723
    · exact Koala6971.Band2327.Physical.rank725
    · exact Koala6971.Band2327.Physical.rank727
    · exact Koala6971.Band2327.Physical.rank728
    · exact Koala6971.Band2327.Physical.rank729
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover718⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover727⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover728⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover729⟩

def price : EarlyPrice := ⟨3, 9, 10, 1063804334981413/1119185815994368, 1003554137149399578823019/1245186078588767953747968, ![2345926256415, 539660635656, 10542859110, 2342875640], 9377275887581289⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons5

namespace Koala6971.Band2327.RescueData.CubicSingletons6
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,10⟩
  bank i := ![Koala6971.Band2327.Physical.src730.bank, Koala6971.Band2327.Physical.src731.bank, Koala6971.Band2327.Physical.src732.bank, Koala6971.Band2327.Physical.src733.bank, Koala6971.Band2327.Physical.src734.bank, Koala6971.Band2327.Physical.src735.bank, Koala6971.Band2327.Physical.src736.bank, Koala6971.Band2327.Physical.src737.bank, Koala6971.Band2327.Physical.src738.bank, Koala6971.Band2327.Physical.src739.bank] i
  reserve i := ![0, 1, 2, 4, 8, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 10

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank730
    · exact Koala6971.Band2327.Physical.rank731
    · exact Koala6971.Band2327.Physical.rank732
    · exact Koala6971.Band2327.Physical.rank733
    · exact Koala6971.Band2327.Physical.rank734
    · exact Koala6971.Band2327.Physical.rank735
    · exact Koala6971.Band2327.Physical.rank736
    · exact Koala6971.Band2327.Physical.rank737
    · exact Koala6971.Band2327.Physical.rank738
    · exact Koala6971.Band2327.Physical.rank739
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover734⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover735⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover736⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover737⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover738⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 10, 9, 102834899920315/111960540577792, 351067/432270, ![4769353618890, 978100577684, 11745422220, 2349102552], 12056301555961041⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons6

namespace Koala6971.Band2327.RescueData.CubicSingletons7
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,11⟩
  bank i := ![Koala6971.Band2327.Physical.src740.bank, Koala6971.Band2327.Physical.src741.bank, Koala6971.Band2327.Physical.src742.bank, Koala6971.Band2327.Physical.src743.bank, Koala6971.Band2327.Physical.src744.bank, Koala6971.Band2327.Physical.src745.bank, Koala6971.Band2327.Physical.src746.bank, Koala6971.Band2327.Physical.src747.bank, Koala6971.Band2327.Physical.src750.bank, Koala6971.Band2327.Physical.src748.bank, Koala6971.Band2327.Physical.src749.bank] i
  reserve i := ![0, 1, 2, 4, 10, 16, 25, 40, 110, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 11

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank740
    · exact Koala6971.Band2327.Physical.rank741
    · exact Koala6971.Band2327.Physical.rank742
    · exact Koala6971.Band2327.Physical.rank743
    · exact Koala6971.Band2327.Physical.rank744
    · exact Koala6971.Band2327.Physical.rank745
    · exact Koala6971.Band2327.Physical.rank746
    · exact Koala6971.Band2327.Physical.rank747
    · exact Koala6971.Band2327.Physical.rank750
    · exact Koala6971.Band2327.Physical.rank748
    · exact Koala6971.Band2327.Physical.rank749
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover741⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover742⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover747⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover750⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover748⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover749⟩

def price : EarlyPrice := ⟨3, 11, 10, 283231293769073/303538242584576, 5720745505439882549025/7632651725984358465536, ![11557299342824, 2133660869684, 12885713680, 2342875640], 17681152519465197⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons7

namespace Koala6971.Band2327.RescueData.CubicSingletons8
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,12⟩
  bank i := ![Koala6971.Band2327.Physical.src751.bank, Koala6971.Band2327.Physical.src752.bank, Koala6971.Band2327.Physical.src753.bank, Koala6971.Band2327.Physical.src754.bank, Koala6971.Band2327.Physical.src755.bank, Koala6971.Band2327.Physical.src756.bank, Koala6971.Band2327.Physical.src757.bank, Koala6971.Band2327.Physical.src758.bank, Koala6971.Band2327.Physical.src759.bank, Koala6971.Band2327.Physical.src760.bank, Koala6971.Band2327.Physical.src761.bank] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 12

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank751
    · exact Koala6971.Band2327.Physical.rank752
    · exact Koala6971.Band2327.Physical.rank753
    · exact Koala6971.Band2327.Physical.rank754
    · exact Koala6971.Band2327.Physical.rank755
    · exact Koala6971.Band2327.Physical.rank756
    · exact Koala6971.Band2327.Physical.rank757
    · exact Koala6971.Band2327.Physical.rank758
    · exact Koala6971.Band2327.Physical.rank759
    · exact Koala6971.Band2327.Physical.rank760
    · exact Koala6971.Band2327.Physical.rank761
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
    · exact ⟨_, Koala6971.Band2327.Physical.cover758⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover759⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover760⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover761⟩

def price : EarlyPrice := ⟨3, 12, 10, 3381312064199997649102957/3779842350832107508989952, 1251277/1502611, ![5006136055768, 863410933956, 14057142470, 2342875640], 10272001056087224⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons8

namespace Koala6971.Band2327.RescueData.CubicSingletons9
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,13⟩
  bank i := ![Koala6971.Band2327.Physical.src762.bank, Koala6971.Band2327.Physical.src763.bank, Koala6971.Band2327.Physical.src764.bank, Koala6971.Band2327.Physical.src765.bank, Koala6971.Band2327.Physical.src766.bank, Koala6971.Band2327.Physical.src767.bank, Koala6971.Band2327.Physical.src768.bank, Koala6971.Band2327.Physical.src772.bank, Koala6971.Band2327.Physical.src774.bank, Koala6971.Band2327.Physical.src775.bank, Koala6971.Band2327.Physical.src776.bank] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 32, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 13

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank762
    · exact Koala6971.Band2327.Physical.rank763
    · exact Koala6971.Band2327.Physical.rank764
    · exact Koala6971.Band2327.Physical.rank765
    · exact Koala6971.Band2327.Physical.rank766
    · exact Koala6971.Band2327.Physical.rank767
    · exact Koala6971.Band2327.Physical.rank768
    · exact Koala6971.Band2327.Physical.rank772
    · exact Koala6971.Band2327.Physical.rank774
    · exact Koala6971.Band2327.Physical.rank775
    · exact Koala6971.Band2327.Physical.rank776
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover764⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover768⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover775⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨3, 13, 10, 40866712431495041994579233/44383594408341465687130112, 338929/437857, ![5274604338075, 843034117264, 15390466650, 2367783288], 9450903719866480⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.CubicSingletons9

namespace Koala6971.Band2327.RescueData.HigherHelperCases0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,1⟩
  bank i := ![Koala6971.Band2327.Physical.src640.bank, Koala6971.Band2327.Physical.src641.bank, Koala6971.Band2327.Physical.src642.bank, Koala6971.Band2327.Physical.src643.bank, Koala6971.Band2327.Physical.src644.bank, Koala6971.Band2327.Physical.src646.bank, Koala6971.Band2327.Physical.src645.bank, Koala6971.Band2327.Physical.src647.bank, Koala6971.Band2327.Physical.src648.bank, Koala6971.Band2327.Physical.src651.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 8, 13, 20, 50] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 1

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank640
    · exact Koala6971.Band2327.Physical.rank641
    · exact Koala6971.Band2327.Physical.rank642
    · exact Koala6971.Band2327.Physical.rank643
    · exact Koala6971.Band2327.Physical.rank644
    · exact Koala6971.Band2327.Physical.rank646
    · exact Koala6971.Band2327.Physical.rank645
    · exact Koala6971.Band2327.Physical.rank647
    · exact Koala6971.Band2327.Physical.rank648
    · exact Koala6971.Band2327.Physical.rank651
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover640⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover641⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover644⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover646⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover647⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover648⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover651⟩

def price : EarlyPrice := ⟨3, 1, 9, 2320287954989047/2329492546650112, 297794/366421, ![154021507348, 310469557555, 667838028, 1335672624], 11586625833615065⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases0

namespace Koala6971.Band2327.RescueData.HigherHelperCases1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,3⟩
  bank i := ![Koala6971.Band2327.Physical.src652.bank, Koala6971.Band2327.Physical.src653.bank, Koala6971.Band2327.Physical.src654.bank, Koala6971.Band2327.Physical.src655.bank, Koala6971.Band2327.Physical.src657.bank, Koala6971.Band2327.Physical.src656.bank, Koala6971.Band2327.Physical.src658.bank, Koala6971.Band2327.Physical.src659.bank, Koala6971.Band2327.Physical.src661.bank, Koala6971.Band2327.Physical.src663.bank, Koala6971.Band2327.Physical.src664.bank] i
  reserve i := ![0, 1, 2, 4, 10, 6, 13, 20, 25, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 386207
  seedFloor := 2

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank652
    · exact Koala6971.Band2327.Physical.rank653
    · exact Koala6971.Band2327.Physical.rank654
    · exact Koala6971.Band2327.Physical.rank655
    · exact Koala6971.Band2327.Physical.rank657
    · exact Koala6971.Band2327.Physical.rank656
    · exact Koala6971.Band2327.Physical.rank658
    · exact Koala6971.Band2327.Physical.rank659
    · exact Koala6971.Band2327.Physical.rank661
    · exact Koala6971.Band2327.Physical.rank663
    · exact Koala6971.Band2327.Physical.rank664
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover653⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover654⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover655⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover657⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover659⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover661⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover663⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover664⟩

def price : EarlyPrice := ⟨3, 3, 10, 320220676290181/324168073609216, 580962/713867, ![960215252040, 652923181284, 3514295400, 2342875640], 14223621692074171⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases1

namespace Koala6971.Band2327.RescueData.HigherHelperCases2
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,1⟩
  bank i := ![Koala6971.Band2327.Physical.src1206.bank, Koala6971.Band2327.Physical.src1207.bank, Koala6971.Band2327.Physical.src1208.bank, Koala6971.Band2327.Physical.src1210.bank, Koala6971.Band2327.Physical.src1211.bank, Koala6971.Band2327.Physical.src1209.bank, Koala6971.Band2327.Physical.src1212.bank, Koala6971.Band2327.Physical.src1213.bank, Koala6971.Band2327.Physical.src1214.bank, Koala6971.Band2327.Physical.src1217.bank, Koala6971.Band2327.Physical.src1218.bank] i
  reserve i := ![0, 1, 2, 3, 6, 3, 10, 13, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 1

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1206
    · exact Koala6971.Band2327.Physical.rank1207
    · exact Koala6971.Band2327.Physical.rank1208
    · exact Koala6971.Band2327.Physical.rank1210
    · exact Koala6971.Band2327.Physical.rank1211
    · exact Koala6971.Band2327.Physical.rank1209
    · exact Koala6971.Band2327.Physical.rank1212
    · exact Koala6971.Band2327.Physical.rank1213
    · exact Koala6971.Band2327.Physical.rank1214
    · exact Koala6971.Band2327.Physical.rank1217
    · exact Koala6971.Band2327.Physical.rank1218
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
    · exact ⟨_, Koala6971.Band2327.Physical.cover1212⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1213⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1217⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1218⟩

def price : EarlyPrice := ⟨4, 1, 10, 88159310106719/92799273795584, 21025/25213, ![106968115099, 323824682143, 981648150, 2472856074], 2801933048830183⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases2

namespace Koala6971.Band2327.RescueData.HigherHelperCases3
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,3⟩
  bank i := ![Koala6971.Band2327.Physical.src1219.bank, Koala6971.Band2327.Physical.src1220.bank, Koala6971.Band2327.Physical.src1221.bank, Koala6971.Band2327.Physical.src1222.bank, Koala6971.Band2327.Physical.src1223.bank, Koala6971.Band2327.Physical.src1224.bank, Koala6971.Band2327.Physical.src1225.bank, Koala6971.Band2327.Physical.src1227.bank, Koala6971.Band2327.Physical.src1229.bank, Koala6971.Band2327.Physical.src1230.bank] i
  reserve i := ![0, 1, 3, 8, 13, 20, 32, 50, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 2

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1219
    · exact Koala6971.Band2327.Physical.rank1220
    · exact Koala6971.Band2327.Physical.rank1221
    · exact Koala6971.Band2327.Physical.rank1222
    · exact Koala6971.Band2327.Physical.rank1223
    · exact Koala6971.Band2327.Physical.rank1224
    · exact Koala6971.Band2327.Physical.rank1225
    · exact Koala6971.Band2327.Physical.rank1227
    · exact Koala6971.Band2327.Physical.rank1229
    · exact Koala6971.Band2327.Physical.rank1230
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1219⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1222⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1224⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1225⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩

def price : EarlyPrice := ⟨4, 3, 9, 790074171108271/806171837464576, 165659/207504, ![406366967160, 419131558602, 3518965560, 3518974602], 2904010602535003⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases3

namespace Koala6971.Band2327.RescueData.HigherHelperCases4
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,8⟩
  bank i := ![Koala6971.Band2327.Physical.src1231.bank, Koala6971.Band2327.Physical.src1232.bank, Koala6971.Band2327.Physical.src1233.bank, Koala6971.Band2327.Physical.src1234.bank, Koala6971.Band2327.Physical.src1235.bank, Koala6971.Band2327.Physical.src1236.bank, Koala6971.Band2327.Physical.src1240.bank, Koala6971.Band2327.Physical.src1238.bank, Koala6971.Band2327.Physical.src1241.bank, Koala6971.Band2327.Physical.src1242.bank] i
  reserve i := ![0, 1, 3, 10, 20, 32, 65, 50, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 4

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1231
    · exact Koala6971.Band2327.Physical.rank1232
    · exact Koala6971.Band2327.Physical.rank1233
    · exact Koala6971.Band2327.Physical.rank1234
    · exact Koala6971.Band2327.Physical.rank1235
    · exact Koala6971.Band2327.Physical.rank1236
    · exact Koala6971.Band2327.Physical.rank1240
    · exact Koala6971.Band2327.Physical.rank1238
    · exact Koala6971.Band2327.Physical.rank1241
    · exact Koala6971.Band2327.Physical.rank1242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1232⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1233⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1234⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1236⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1240⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1241⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1242⟩

def price : EarlyPrice := ⟨4, 8, 9, 195355063389119/206088515354624, 85488478830147062273017/112591647784988261220352, ![4577664972735, 1727470495458, 9558239310, 3584357010], 6894873876319457⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases4

namespace Koala6971.Band2327.RescueData.HigherHelperCases5
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,15⟩
  bank i := ![Koala6971.Band2327.Physical.src1243.bank, Koala6971.Band2327.Physical.src1244.bank, Koala6971.Band2327.Physical.src1245.bank, Koala6971.Band2327.Physical.src1247.bank, Koala6971.Band2327.Physical.src1246.bank, Koala6971.Band2327.Physical.src1248.bank, Koala6971.Band2327.Physical.src1249.bank, Koala6971.Band2327.Physical.src1250.bank, Koala6971.Band2327.Physical.src1254.bank, Koala6971.Band2327.Physical.src1253.bank, Koala6971.Band2327.Physical.src1255.bank] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 25, 85, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 9

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1243
    · exact Koala6971.Band2327.Physical.rank1244
    · exact Koala6971.Band2327.Physical.rank1245
    · exact Koala6971.Band2327.Physical.rank1247
    · exact Koala6971.Band2327.Physical.rank1246
    · exact Koala6971.Band2327.Physical.rank1248
    · exact Koala6971.Band2327.Physical.rank1249
    · exact Koala6971.Band2327.Physical.rank1250
    · exact Koala6971.Band2327.Physical.rank1254
    · exact Koala6971.Band2327.Physical.rank1253
    · exact Koala6971.Band2327.Physical.rank1255
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1243⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1249⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1250⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1254⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1253⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1255⟩

def price : EarlyPrice := ⟨4, 15, 10, 634650699761993/713582358560768, 18445/22959, ![6997121535066, 1419753188901, 14874413736, 2974899564], 5992732432230618⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases5

namespace Koala6971.Band2327.RescueData.HigherHelperCases6
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,25⟩
  bank i := ![Koala6971.Band2327.Physical.src1258.bank, Koala6971.Band2327.Physical.src1259.bank, Koala6971.Band2327.Physical.src1260.bank, Koala6971.Band2327.Physical.src1261.bank, Koala6971.Band2327.Physical.src1262.bank, Koala6971.Band2327.Physical.src1264.bank, Koala6971.Band2327.Physical.src1263.bank, Koala6971.Band2327.Physical.src1265.bank, Koala6971.Band2327.Physical.src1266.bank, Koala6971.Band2327.Physical.src1267.bank] i
  reserve i := ![0, 1, 4, 8, 20, 50, 50, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 16

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1258
    · exact Koala6971.Band2327.Physical.rank1259
    · exact Koala6971.Band2327.Physical.rank1260
    · exact Koala6971.Band2327.Physical.rank1261
    · exact Koala6971.Band2327.Physical.rank1262
    · exact Koala6971.Band2327.Physical.rank1264
    · exact Koala6971.Band2327.Physical.rank1263
    · exact Koala6971.Band2327.Physical.rank1265
    · exact Koala6971.Band2327.Physical.rank1266
    · exact Koala6971.Band2327.Physical.rank1267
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
    · exact ⟨_, Koala6971.Band2327.Physical.cover1263⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1266⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1267⟩

def price : EarlyPrice := ⟨4, 25, 9, 7135471118425248354499969/8753770194357534005919744, 53774/73497, ![47718214723872, 5816440670436, 25286887332, 3034444257], 16177821227676010⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases6

namespace Koala6971.Band2327.RescueData.QuarticIntervals0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,29⟩
  bank i := ![Koala6971.Band2327.Physical.src1274.bank, Koala6971.Band2327.Physical.src1275.bank, Koala6971.Band2327.Physical.src1276.bank, Koala6971.Band2327.Physical.src1277.bank, Koala6971.Band2327.Physical.src1278.bank, Koala6971.Band2327.Physical.src1279.bank, Koala6971.Band2327.Physical.src1280.bank, Koala6971.Band2327.Physical.src1282.bank, Koala6971.Band2327.Physical.src1283.bank, Koala6971.Band2327.Physical.src1282.bank, Koala6971.Band2327.Physical.src1281.bank] i
  reserve i := ![0, 1, 2, 6, 16, 50, 85, 190, 245, 190, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 26

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1274
    · exact Koala6971.Band2327.Physical.rank1275
    · exact Koala6971.Band2327.Physical.rank1276
    · exact Koala6971.Band2327.Physical.rank1277
    · exact Koala6971.Band2327.Physical.rank1278
    · exact Koala6971.Band2327.Physical.rank1279
    · exact Koala6971.Band2327.Physical.rank1280
    · exact Koala6971.Band2327.Physical.rank1282
    · exact Koala6971.Band2327.Physical.rank1283
    · exact Koala6971.Band2327.Physical.rank1282
    · exact Koala6971.Band2327.Physical.rank1281
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2331, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1283⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩

def price : EarlyPrice := ⟨4, 29, 10, 205553836084343/277208983666688, 16168523138698766541061/25463799618006350299136, ![25151730606644, 2705830489980, 35551473300, 3677760450], 6521800977348646⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals0

namespace Koala6971.Band2327.RescueData.QuarticIntervals1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,33⟩
  bank i := ![Koala6971.Band2327.Physical.src1286.bank, Koala6971.Band2327.Physical.src1287.bank, Koala6971.Band2327.Physical.src1288.bank, Koala6971.Band2327.Physical.src1289.bank, Koala6971.Band2327.Physical.src1290.bank, Koala6971.Band2327.Physical.src1291.bank, Koala6971.Band2327.Physical.src1292.bank, Koala6971.Band2327.Physical.src1294.bank, Koala6971.Band2327.Physical.src1293.bank, Koala6971.Band2327.Physical.src1295.bank, Koala6971.Band2327.Physical.src1296.bank] i
  reserve i := ![0, 1, 3, 6, 8, 16, 40, 110, 110, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514943
  seedFloor := 30

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1286
    · exact Koala6971.Band2327.Physical.rank1287
    · exact Koala6971.Band2327.Physical.rank1288
    · exact Koala6971.Band2327.Physical.rank1289
    · exact Koala6971.Band2327.Physical.rank1290
    · exact Koala6971.Band2327.Physical.rank1291
    · exact Koala6971.Band2327.Physical.rank1292
    · exact Koala6971.Band2327.Physical.rank1294
    · exact Koala6971.Band2327.Physical.rank1293
    · exact Koala6971.Band2327.Physical.rank1295
    · exact Koala6971.Band2327.Physical.rank1296
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2333, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1293⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1296⟩

def price : EarlyPrice := ⟨4, 33, 10, 65439026731387/95439192850432, 30281/43672, ![9221764415424, 956591789364, 33378686704, 3034444257], 2717209901868789⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals1

namespace Koala6971.Band2327.RescueData.QuarticIntervals2
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,37⟩
  bank i := ![Koala6971.Band2327.Physical.src1299.bank, Koala6971.Band2327.Physical.src1300.bank, Koala6971.Band2327.Physical.src1301.bank, Koala6971.Band2327.Physical.src1302.bank, Koala6971.Band2327.Physical.src1303.bank, Koala6971.Band2327.Physical.src1304.bank, Koala6971.Band2327.Physical.src1305.bank, Koala6971.Band2327.Physical.src1306.bank, Koala6971.Band2327.Physical.src1309.bank, Koala6971.Band2327.Physical.src1308.bank, Koala6971.Band2327.Physical.src1307.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 245, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514551
  seedFloor := 34

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1299
    · exact Koala6971.Band2327.Physical.rank1300
    · exact Koala6971.Band2327.Physical.rank1301
    · exact Koala6971.Band2327.Physical.rank1302
    · exact Koala6971.Band2327.Physical.rank1303
    · exact Koala6971.Band2327.Physical.rank1304
    · exact Koala6971.Band2327.Physical.rank1305
    · exact Koala6971.Band2327.Physical.rank1306
    · exact Koala6971.Band2327.Physical.rank1309
    · exact Koala6971.Band2327.Physical.rank1308
    · exact Koala6971.Band2327.Physical.rank1307
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1299⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1300⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1301⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1302⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1303⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1304⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1305⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1306⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1309⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1308⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1307⟩

def price : EarlyPrice := ⟨4, 37, 10, 451378310882693570501139/645490645755468210765824, 108281/159664, ![2584370004750, 338680482405, 44206802700, 3584357010], 1378627932018216⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals2

namespace Koala6971.Band2327.RescueData.QuarticIntervals3
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,40⟩
  bank i := ![Koala6971.Band2327.Physical.src1310.bank, Koala6971.Band2327.Physical.src1311.bank, Koala6971.Band2327.Physical.src1312.bank, Koala6971.Band2327.Physical.src1313.bank, Koala6971.Band2327.Physical.src1314.bank, Koala6971.Band2327.Physical.src1315.bank, Koala6971.Band2327.Physical.src1316.bank, Koala6971.Band2327.Physical.src1317.bank, Koala6971.Band2327.Physical.src1318.bank, Koala6971.Band2327.Physical.src1319.bank, Koala6971.Band2327.Physical.src1320.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 20, 40, 65, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514551
  seedFloor := 38

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1310
    · exact Koala6971.Band2327.Physical.rank1311
    · exact Koala6971.Band2327.Physical.rank1312
    · exact Koala6971.Band2327.Physical.rank1313
    · exact Koala6971.Band2327.Physical.rank1314
    · exact Koala6971.Band2327.Physical.rank1315
    · exact Koala6971.Band2327.Physical.rank1316
    · exact Koala6971.Band2327.Physical.rank1317
    · exact Koala6971.Band2327.Physical.rank1318
    · exact Koala6971.Band2327.Physical.rank1319
    · exact Koala6971.Band2327.Physical.rank1320
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1310⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1311⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1312⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1313⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1314⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1315⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1316⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1317⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1318⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1319⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1320⟩

def price : EarlyPrice := ⟨4, 40, 10, 207628664826943/308328559280128, 20771628925065468883475/31501853977810772688896, ![1601983860568, 259631143204, 40708086790, 3053124945], 1013148707805607⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals3

namespace Koala6971.Band2327.RescueData.QuarticIntervals4
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,44⟩
  bank i := ![Koala6971.Band2327.Physical.src1321.bank, Koala6971.Band2327.Physical.src1322.bank, Koala6971.Band2327.Physical.src1323.bank, Koala6971.Band2327.Physical.src1324.bank, Koala6971.Band2327.Physical.src1325.bank, Koala6971.Band2327.Physical.src1326.bank, Koala6971.Band2327.Physical.src1327.bank, Koala6971.Band2327.Physical.src1330.bank, Koala6971.Band2327.Physical.src1333.bank, Koala6971.Band2327.Physical.src1332.bank, Koala6971.Band2327.Physical.src1331.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 85, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514551
  seedFloor := 41

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1321
    · exact Koala6971.Band2327.Physical.rank1322
    · exact Koala6971.Band2327.Physical.rank1323
    · exact Koala6971.Band2327.Physical.rank1324
    · exact Koala6971.Band2327.Physical.rank1325
    · exact Koala6971.Band2327.Physical.rank1326
    · exact Koala6971.Band2327.Physical.rank1327
    · exact Koala6971.Band2327.Physical.rank1330
    · exact Koala6971.Band2327.Physical.rank1333
    · exact Koala6971.Band2327.Physical.rank1332
    · exact Koala6971.Band2327.Physical.rank1331
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1321⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1322⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1323⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1324⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1325⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1326⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1327⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1330⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1333⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1332⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1331⟩

def price : EarlyPrice := ⟨4, 44, 10, 329992582573/498262867968, 22001/32832, ![1660158227000, 261738850932, 43631595280, 2974899564], 1012575879622841⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals4

namespace Koala6971.Band2327.RescueData.QuarticIntervals5
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,48⟩
  bank i := ![Koala6971.Band2327.Physical.src1334.bank, Koala6971.Band2327.Physical.src1335.bank, Koala6971.Band2327.Physical.src1336.bank, Koala6971.Band2327.Physical.src1337.bank, Koala6971.Band2327.Physical.src1338.bank, Koala6971.Band2327.Physical.src1339.bank, Koala6971.Band2327.Physical.src1340.bank, Koala6971.Band2327.Physical.src1341.bank, Koala6971.Band2327.Physical.src1342.bank, Koala6971.Band2327.Physical.src1343.bank, Koala6971.Band2327.Physical.src1344.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 13, 32, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514551
  seedFloor := 45

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1334
    · exact Koala6971.Band2327.Physical.rank1335
    · exact Koala6971.Band2327.Physical.rank1336
    · exact Koala6971.Band2327.Physical.rank1337
    · exact Koala6971.Band2327.Physical.rank1338
    · exact Koala6971.Band2327.Physical.rank1339
    · exact Koala6971.Band2327.Physical.rank1340
    · exact Koala6971.Band2327.Physical.rank1341
    · exact Koala6971.Band2327.Physical.rank1342
    · exact Koala6971.Band2327.Physical.rank1343
    · exact Koala6971.Band2327.Physical.rank1344
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1334⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1335⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1336⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1337⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1338⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1339⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1340⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1341⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1342⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1343⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1344⟩

def price : EarlyPrice := ⟨4, 48, 10, 22452619200893/35354809991168, 11085/16178, ![1708786826076, 245914062960, 40611567876, 2538238482], 905206997791753⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals5

namespace Koala6971.Band2327.RescueData.QuarticIntervals6
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,52⟩
  bank i := ![Koala6971.Band2327.Physical.src1345.bank, Koala6971.Band2327.Physical.src1346.bank, Koala6971.Band2327.Physical.src1347.bank, Koala6971.Band2327.Physical.src1348.bank, Koala6971.Band2327.Physical.src1349.bank, Koala6971.Band2327.Physical.src1350.bank, Koala6971.Band2327.Physical.src1351.bank, Koala6971.Band2327.Physical.src1354.bank, Koala6971.Band2327.Physical.src1357.bank, Koala6971.Band2327.Physical.src1356.bank, Koala6971.Band2327.Physical.src1355.bank] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514551
  seedFloor := 49

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1345
    · exact Koala6971.Band2327.Physical.rank1346
    · exact Koala6971.Band2327.Physical.rank1347
    · exact Koala6971.Band2327.Physical.rank1348
    · exact Koala6971.Band2327.Physical.rank1349
    · exact Koala6971.Band2327.Physical.rank1350
    · exact Koala6971.Band2327.Physical.rank1351
    · exact Koala6971.Band2327.Physical.rank1354
    · exact Koala6971.Band2327.Physical.rank1357
    · exact Koala6971.Band2327.Physical.rank1356
    · exact Koala6971.Band2327.Physical.rank1355
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1345⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1346⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1347⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1348⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1349⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1350⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1351⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1354⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1357⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1356⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1355⟩

def price : EarlyPrice := ⟨4, 52, 10, 59454035278367/89757247864832, 14096/23103, ![1482259922272, 236222603228, 43995864112, 2538238482], 845424131374275⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals6

namespace Koala6971.Band2327.RescueData.QuarticIntervals7
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,56⟩
  bank i := ![Koala6971.Band2327.Physical.src1358.bank, Koala6971.Band2327.Physical.src1359.bank, Koala6971.Band2327.Physical.src1360.bank, Koala6971.Band2327.Physical.src1361.bank, Koala6971.Band2327.Physical.src1362.bank, Koala6971.Band2327.Physical.src1363.bank, Koala6971.Band2327.Physical.src1364.bank, Koala6971.Band2327.Physical.src1365.bank, Koala6971.Band2327.Physical.src1366.bank, Koala6971.Band2327.Physical.src1367.bank, Koala6971.Band2327.Physical.src1368.bank] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 16, 32, 50, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 514551
  seedFloor := 53

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1358
    · exact Koala6971.Band2327.Physical.rank1359
    · exact Koala6971.Band2327.Physical.rank1360
    · exact Koala6971.Band2327.Physical.rank1361
    · exact Koala6971.Band2327.Physical.rank1362
    · exact Koala6971.Band2327.Physical.rank1363
    · exact Koala6971.Band2327.Physical.rank1364
    · exact Koala6971.Band2327.Physical.rank1365
    · exact Koala6971.Band2327.Physical.rank1366
    · exact Koala6971.Band2327.Physical.rank1367
    · exact Koala6971.Band2327.Physical.rank1368
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1358⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1359⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1360⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1361⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1362⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1363⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1364⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1365⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1366⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1367⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1368⟩

def price : EarlyPrice := ⟨4, 56, 10, 164026061413517/263887008038912, 13796/22641, ![1270198024564, 180939671486, 32952531024, 1765325016], 711297291218082⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.QuarticIntervals7

namespace Koala6971.Band2327.RescueData.HigherHelperCases10
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,15⟩
  bank i := ![Koala6971.Band2327.Physical.src1465.bank, Koala6971.Band2327.Physical.src1466.bank, Koala6971.Band2327.Physical.src1467.bank, Koala6971.Band2327.Physical.src1468.bank, Koala6971.Band2327.Physical.src1469.bank, Koala6971.Band2327.Physical.src1470.bank, Koala6971.Band2327.Physical.src1473.bank, Koala6971.Band2327.Physical.src1475.bank, Koala6971.Band2327.Physical.src1474.bank, Koala6971.Band2327.Physical.src1475.bank] i
  reserve i := ![0, 1, 3, 8, 25, 40, 85, 245, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643189
  seedFloor := 9

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1465
    · exact Koala6971.Band2327.Physical.rank1466
    · exact Koala6971.Band2327.Physical.rank1467
    · exact Koala6971.Band2327.Physical.rank1468
    · exact Koala6971.Band2327.Physical.rank1469
    · exact Koala6971.Band2327.Physical.rank1470
    · exact Koala6971.Band2327.Physical.rank1473
    · exact Koala6971.Band2327.Physical.rank1475
    · exact Koala6971.Band2327.Physical.rank1474
    · exact Koala6971.Band2327.Physical.rank1475
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1465⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1466⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1467⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1468⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1469⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1470⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1473⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1475⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1474⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1475⟩

def price : EarlyPrice := ⟨5, 15, 9, 700650059677183/811836299542528, 12372526266469390956091/16799725534384008200192, ![5581606241388, 1518929927382, 17921683740, 4779133470], 3223836532518163⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases10

namespace Koala6971.Band2327.RescueData.HigherHelperCases11
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,25⟩
  bank i := ![Koala6971.Band2327.Physical.src1478.bank, Koala6971.Band2327.Physical.src1479.bank, Koala6971.Band2327.Physical.src1480.bank, Koala6971.Band2327.Physical.src1481.bank, Koala6971.Band2327.Physical.src1482.bank, Koala6971.Band2327.Physical.src1483.bank, Koala6971.Band2327.Physical.src1484.bank, Koala6971.Band2327.Physical.src1485.bank, Koala6971.Band2327.Physical.src1486.bank, Koala6971.Band2327.Physical.src1487.bank, Koala6971.Band2327.Physical.src1488.bank] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643189
  seedFloor := 16

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1478
    · exact Koala6971.Band2327.Physical.rank1479
    · exact Koala6971.Band2327.Physical.rank1480
    · exact Koala6971.Band2327.Physical.rank1481
    · exact Koala6971.Band2327.Physical.rank1482
    · exact Koala6971.Band2327.Physical.rank1483
    · exact Koala6971.Band2327.Physical.rank1484
    · exact Koala6971.Band2327.Physical.rank1485
    · exact Koala6971.Band2327.Physical.rank1486
    · exact Koala6971.Band2327.Physical.rank1487
    · exact Koala6971.Band2327.Physical.rank1488
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1478⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1479⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1480⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1481⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1482⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1483⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1484⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1485⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1486⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1487⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1488⟩

def price : EarlyPrice := ⟨5, 25, 10, 63257559805863/83848025079808, 3526/4905, ![7272689764788, 1214403301035, 29869466760, 4779133470], 2957209226609079⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases11

namespace Koala6971.Band2327.RescueData.HigherHelperCases7
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,1⟩
  bank i := ![Koala6971.Band2327.Physical.src1427.bank, Koala6971.Band2327.Physical.src1428.bank, Koala6971.Band2327.Physical.src1429.bank, Koala6971.Band2327.Physical.src1430.bank, Koala6971.Band2327.Physical.src1431.bank, Koala6971.Band2327.Physical.src1432.bank, Koala6971.Band2327.Physical.src1433.bank, Koala6971.Band2327.Physical.src1434.bank, Koala6971.Band2327.Physical.src1435.bank, Koala6971.Band2327.Physical.src1438.bank] i
  reserve i := ![0, 1, 2, 4, 8, 13, 25, 32, 40, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643189
  seedFloor := 1

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1427
    · exact Koala6971.Band2327.Physical.rank1428
    · exact Koala6971.Band2327.Physical.rank1429
    · exact Koala6971.Band2327.Physical.rank1430
    · exact Koala6971.Band2327.Physical.rank1431
    · exact Koala6971.Band2327.Physical.rank1432
    · exact Koala6971.Band2327.Physical.rank1433
    · exact Koala6971.Band2327.Physical.rank1434
    · exact Koala6971.Band2327.Physical.rank1435
    · exact Koala6971.Band2327.Physical.rank1438
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1427⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1428⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1429⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1430⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1431⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1432⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1433⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1434⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1435⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1438⟩

def price : EarlyPrice := ⟨5, 1, 9, 431078796559469/436338409078784, 9982/12479, ![92833766905, 374856495800, 978406062, 3913596594], 1211033372184367⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases7

namespace Koala6971.Band2327.RescueData.HigherHelperCases8
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,3⟩
  bank i := ![Koala6971.Band2327.Physical.src1439.bank, Koala6971.Band2327.Physical.src1440.bank, Koala6971.Band2327.Physical.src1441.bank, Koala6971.Band2327.Physical.src1442.bank, Koala6971.Band2327.Physical.src1443.bank, Koala6971.Band2327.Physical.src1444.bank, Koala6971.Band2327.Physical.src1445.bank, Koala6971.Band2327.Physical.src1446.bank, Koala6971.Band2327.Physical.src1447.bank, Koala6971.Band2327.Physical.src1449.bank, Koala6971.Band2327.Physical.src1451.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643189
  seedFloor := 2

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1439
    · exact Koala6971.Band2327.Physical.rank1440
    · exact Koala6971.Band2327.Physical.rank1441
    · exact Koala6971.Band2327.Physical.rank1442
    · exact Koala6971.Band2327.Physical.rank1443
    · exact Koala6971.Band2327.Physical.rank1444
    · exact Koala6971.Band2327.Physical.rank1445
    · exact Koala6971.Band2327.Physical.rank1446
    · exact Koala6971.Band2327.Physical.rank1447
    · exact Koala6971.Band2327.Physical.rank1449
    · exact Koala6971.Band2327.Physical.rank1451
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1439⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1440⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1441⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1442⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1443⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1444⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1445⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1446⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1447⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1449⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1451⟩

def price : EarlyPrice := ⟨5, 3, 10, 282210927773843/292943600549888, 38336/46079, ![171552489900, 231402293955, 2052535320, 2736715518], 1063823794755147⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases8

namespace Koala6971.Band2327.RescueData.HigherHelperCases9
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,8⟩
  bank i := ![Koala6971.Band2327.Physical.src1452.bank, Koala6971.Band2327.Physical.src1453.bank, Koala6971.Band2327.Physical.src1454.bank, Koala6971.Band2327.Physical.src1455.bank, Koala6971.Band2327.Physical.src1456.bank, Koala6971.Band2327.Physical.src1457.bank, Koala6971.Band2327.Physical.src1458.bank, Koala6971.Band2327.Physical.src1459.bank, Koala6971.Band2327.Physical.src1462.bank, Koala6971.Band2327.Physical.src1463.bank, Koala6971.Band2327.Physical.src1464.bank] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 85, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643679
  seedFloor := 4

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1452
    · exact Koala6971.Band2327.Physical.rank1453
    · exact Koala6971.Band2327.Physical.rank1454
    · exact Koala6971.Band2327.Physical.rank1455
    · exact Koala6971.Band2327.Physical.rank1456
    · exact Koala6971.Band2327.Physical.rank1457
    · exact Koala6971.Band2327.Physical.rank1458
    · exact Koala6971.Band2327.Physical.rank1459
    · exact Koala6971.Band2327.Physical.rank1462
    · exact Koala6971.Band2327.Physical.rank1463
    · exact Koala6971.Band2327.Physical.rank1464
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2326, 2330, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2331, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2331, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2330, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1456⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2328, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨5, 8, 10, 745756168574597/848690268864512, 87553/109224, ![854543955510, 438107959710, 7933027284, 3966525108], 1494259547177018⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases9

namespace Koala6971.Band2327.RescueData.RepricedHelperCases2
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,56⟩
  bank i := ![Koala6971.Band2327.Physical.src1510.bank, Koala6971.Band2327.Physical.src1511.bank, Koala6971.Band2327.Physical.src1512.bank, Koala6971.Band2327.Physical.src1513.bank, Koala6971.Band2327.Physical.src1514.bank, Koala6971.Band2327.Physical.src1515.bank, Koala6971.Band2327.Physical.src1516.bank, Koala6971.Band2327.Physical.src1519.bank, Koala6971.Band2327.Physical.src1521.bank, Koala6971.Band2327.Physical.src1520.bank, Koala6971.Band2327.Physical.src1519.bank] i
  reserve i := ![0, 1, 3, 6, 10, 32, 65, 145, 237, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643679
  seedFloor := 41

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1510
    · exact Koala6971.Band2327.Physical.rank1511
    · exact Koala6971.Band2327.Physical.rank1512
    · exact Koala6971.Band2327.Physical.rank1513
    · exact Koala6971.Band2327.Physical.rank1514
    · exact Koala6971.Band2327.Physical.rank1515
    · exact Koala6971.Band2327.Physical.rank1516
    · exact Koala6971.Band2327.Physical.rank1519
    · exact Koala6971.Band2327.Physical.rank1521
    · exact Koala6971.Band2327.Physical.rank1520
    · exact Koala6971.Band2327.Physical.rank1519
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2328, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2327, 2333, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1521⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨5, 56, 10, 44809862592617762930887/73780518486195018137600, 12189/26990, ![7282858060336, 656135533602, 38226679508, 2730488634], 1823333003886726⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.RepricedHelperCases2

namespace Koala6971.Band2327.RescueData.HigherHelperCases12
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,1⟩
  bank i := ![Koala6971.Band2327.Physical.src1557.bank, Koala6971.Band2327.Physical.src1558.bank, Koala6971.Band2327.Physical.src1559.bank, Koala6971.Band2327.Physical.src1560.bank, Koala6971.Band2327.Physical.src1561.bank, Koala6971.Band2327.Physical.src1562.bank, Koala6971.Band2327.Physical.src1563.bank, Koala6971.Band2327.Physical.src1564.bank, Koala6971.Band2327.Physical.src1565.bank, Koala6971.Band2327.Physical.src1568.bank, Koala6971.Band2327.Physical.src1569.bank] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 25, 40, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 772415
  seedFloor := 1

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1557
    · exact Koala6971.Band2327.Physical.rank1558
    · exact Koala6971.Band2327.Physical.rank1559
    · exact Koala6971.Band2327.Physical.rank1560
    · exact Koala6971.Band2327.Physical.rank1561
    · exact Koala6971.Band2327.Physical.rank1562
    · exact Koala6971.Band2327.Physical.rank1563
    · exact Koala6971.Band2327.Physical.rank1564
    · exact Koala6971.Band2327.Physical.rank1565
    · exact Koala6971.Band2327.Physical.rank1568
    · exact Koala6971.Band2327.Physical.rank1569
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2330, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1558⟩
    · exact ⟨[2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1560⟩
    · exact ⟨[2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1562⟩
    · exact ⟨[2327, 2333, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩

def price : EarlyPrice := ⟨6, 1, 10, 539176990642637/546585624707072, 56273/70344, ![72912656684, 368073628141, 991638284, 4958153200], 680149669170043⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases12

namespace Koala6971.Band2327.RescueData.HigherHelperCases13
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,3⟩
  bank i := ![Koala6971.Band2327.Physical.src1570.bank, Koala6971.Band2327.Physical.src1571.bank, Koala6971.Band2327.Physical.src1572.bank, Koala6971.Band2327.Physical.src1573.bank, Koala6971.Band2327.Physical.src1574.bank, Koala6971.Band2327.Physical.src1575.bank, Koala6971.Band2327.Physical.src1576.bank, Koala6971.Band2327.Physical.src1579.bank, Koala6971.Band2327.Physical.src1577.bank, Koala6971.Band2327.Physical.src1581.bank, Koala6971.Band2327.Physical.src1582.bank] i
  reserve i := ![0, 1, 3, 6, 10, 16, 25, 65, 50, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771827
  seedFloor := 2

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1570
    · exact Koala6971.Band2327.Physical.rank1571
    · exact Koala6971.Band2327.Physical.rank1572
    · exact Koala6971.Band2327.Physical.rank1573
    · exact Koala6971.Band2327.Physical.rank1574
    · exact Koala6971.Band2327.Physical.rank1575
    · exact Koala6971.Band2327.Physical.rank1576
    · exact Koala6971.Band2327.Physical.rank1579
    · exact Koala6971.Band2327.Physical.rank1577
    · exact Koala6971.Band2327.Physical.rank1581
    · exact Koala6971.Band2327.Physical.rank1582
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1570⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1571⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1572⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1573⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1574⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1575⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1576⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1579⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1577⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1581⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1582⟩

def price : EarlyPrice := ⟨6, 3, 10, 59908561830197/61959424704512, 14345/18606, ![216509785140, 371389025480, 2974891920, 4958153200], 752821643323488⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases13

namespace Koala6971.Band2327.RescueData.HigherHelperCases14
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,8⟩
  bank i := ![Koala6971.Band2327.Physical.src1583.bank, Koala6971.Band2327.Physical.src1584.bank, Koala6971.Band2327.Physical.src1585.bank, Koala6971.Band2327.Physical.src1586.bank, Koala6971.Band2327.Physical.src1587.bank, Koala6971.Band2327.Physical.src1588.bank, Koala6971.Band2327.Physical.src1589.bank, Koala6971.Band2327.Physical.src1590.bank, Koala6971.Band2327.Physical.src1593.bank, Koala6971.Band2327.Physical.src1592.bank, Koala6971.Band2327.Physical.src1595.bank] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 40, 85, 65, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771827
  seedFloor := 4

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1583
    · exact Koala6971.Band2327.Physical.rank1584
    · exact Koala6971.Band2327.Physical.rank1585
    · exact Koala6971.Band2327.Physical.rank1586
    · exact Koala6971.Band2327.Physical.rank1587
    · exact Koala6971.Band2327.Physical.rank1588
    · exact Koala6971.Band2327.Physical.rank1589
    · exact Koala6971.Band2327.Physical.rank1590
    · exact Koala6971.Band2327.Physical.rank1593
    · exact Koala6971.Band2327.Physical.rank1592
    · exact Koala6971.Band2327.Physical.rank1595
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1583⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1584⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1585⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1586⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1587⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1588⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1589⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1590⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1593⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1592⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1595⟩

def price : EarlyPrice := ⟨6, 8, 10, 26756061942193/29720943001600, 15581/18700, ![705285977490, 445723951140, 5448507750, 3405325000], 953091841446659⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases14

namespace Koala6971.Band2327.RescueData.HigherHelperCases15
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,15⟩
  bank i := ![Koala6971.Band2327.Physical.src1596.bank, Koala6971.Band2327.Physical.src1597.bank, Koala6971.Band2327.Physical.src1598.bank, Koala6971.Band2327.Physical.src1599.bank, Koala6971.Band2327.Physical.src1600.bank, Koala6971.Band2327.Physical.src1601.bank, Koala6971.Band2327.Physical.src1602.bank, Koala6971.Band2327.Physical.src1603.bank, Koala6971.Band2327.Physical.src1605.bank, Koala6971.Band2327.Physical.src1607.bank, Koala6971.Band2327.Physical.src1608.bank] i
  reserve i := ![0, 1, 3, 6, 10, 20, 40, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771827
  seedFloor := 9

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1596
    · exact Koala6971.Band2327.Physical.rank1597
    · exact Koala6971.Band2327.Physical.rank1598
    · exact Koala6971.Band2327.Physical.rank1599
    · exact Koala6971.Band2327.Physical.rank1600
    · exact Koala6971.Band2327.Physical.rank1601
    · exact Koala6971.Band2327.Physical.rank1602
    · exact Koala6971.Band2327.Physical.rank1603
    · exact Koala6971.Band2327.Physical.rank1605
    · exact Koala6971.Band2327.Physical.rank1607
    · exact Koala6971.Band2327.Physical.rank1608
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1596⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1597⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1598⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1599⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1600⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1601⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1602⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1603⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1605⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1607⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1608⟩

def price : EarlyPrice := ⟨6, 15, 10, 492252986270093/582460551200768, 45160/58303, ![5419931638398, 1837063773320, 10484476872, 3494836400], 2472239749384049⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases15

namespace Koala6971.Band2327.RescueData.HigherHelperCases16
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,25⟩
  bank i := ![Koala6971.Band2327.Physical.src1611.bank, Koala6971.Band2327.Physical.src1612.bank, Koala6971.Band2327.Physical.src1613.bank, Koala6971.Band2327.Physical.src1614.bank, Koala6971.Band2327.Physical.src1615.bank, Koala6971.Band2327.Physical.src1616.bank, Koala6971.Band2327.Physical.src1618.bank, Koala6971.Band2327.Physical.src1617.bank, Koala6971.Band2327.Physical.src1621.bank, Koala6971.Band2327.Physical.src1619.bank, Koala6971.Band2327.Physical.src1620.bank] i
  reserve i := ![0, 2, 4, 8, 20, 40, 85, 65, 245, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771827
  seedFloor := 16

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1611
    · exact Koala6971.Band2327.Physical.rank1612
    · exact Koala6971.Band2327.Physical.rank1613
    · exact Koala6971.Band2327.Physical.rank1614
    · exact Koala6971.Band2327.Physical.rank1615
    · exact Koala6971.Band2327.Physical.rank1616
    · exact Koala6971.Band2327.Physical.rank1618
    · exact Koala6971.Band2327.Physical.rank1617
    · exact Koala6971.Band2327.Physical.rank1621
    · exact Koala6971.Band2327.Physical.rank1619
    · exact Koala6971.Band2327.Physical.rank1620
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1611⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1612⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1613⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1614⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1615⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1616⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1618⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1617⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1621⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1619⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1620⟩

def price : EarlyPrice := ⟨6, 25, 10, 50403705873899/69197348470784, 5653/7916, ![8422245867924, 1735174430384, 25442558820, 5088528500], 2675884300703076⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases16

namespace Koala6971.Band2327.RescueData.MarkedExitCandidates0
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,40⟩
  bank i := ![Koala6971.Band2327.Physical.src1628.bank, Koala6971.Band2327.Physical.src1629.bank, Koala6971.Band2327.Physical.src1630.bank, Koala6971.Band2327.Physical.src1631.bank, Koala6971.Band2327.Physical.src1632.bank, Koala6971.Band2327.Physical.src1633.bank, Koala6971.Band2327.Physical.src1634.bank, Koala6971.Band2327.Physical.src1635.bank, Koala6971.Band2327.Physical.src1636.bank, Koala6971.Band2327.Physical.src1638.bank, Koala6971.Band2327.Physical.src1637.bank] i
  reserve i := ![0, 1, 4, 8, 16, 32, 50, 65, 85, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 771827
  seedFloor := 26

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1628
    · exact Koala6971.Band2327.Physical.rank1629
    · exact Koala6971.Band2327.Physical.rank1630
    · exact Koala6971.Band2327.Physical.rank1631
    · exact Koala6971.Band2327.Physical.rank1632
    · exact Koala6971.Band2327.Physical.rank1633
    · exact Koala6971.Band2327.Physical.rank1634
    · exact Koala6971.Band2327.Physical.rank1635
    · exact Koala6971.Band2327.Physical.rank1636
    · exact Koala6971.Band2327.Physical.rank1638
    · exact Koala6971.Band2327.Physical.rank1637
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1628⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1629⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1630⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1631⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1632⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1633⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1634⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1635⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1636⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1638⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1637⟩

def price : EarlyPrice := ⟨6, 40, 10, 200600843561437/284516839063552, 34381590828488638379633/53648125586449421565952, ![9128154101458, 1221878977024, 32971215228, 4121416200], 2381849620230408⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.MarkedExitCandidates0

namespace Koala6971.Band2327.RescueData.MarkedExitCandidates1
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,56⟩
  bank i := ![Koala6971.Band2327.Physical.src1643.bank, Koala6971.Band2327.Physical.src1644.bank, Koala6971.Band2327.Physical.src1645.bank, Koala6971.Band2327.Physical.src1646.bank, Koala6971.Band2327.Physical.src1647.bank, Koala6971.Band2327.Physical.src1648.bank, Koala6971.Band2327.Physical.src1649.bank, Koala6971.Band2327.Physical.src1650.bank, Koala6971.Band2327.Physical.src1651.bank, Koala6971.Band2327.Physical.src1654.bank, Koala6971.Band2327.Physical.src1655.bank] i
  reserve i := ![0, 1, 2, 3, 6, 13, 40, 65, 65, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 772415
  seedFloor := 41

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1643
    · exact Koala6971.Band2327.Physical.rank1644
    · exact Koala6971.Band2327.Physical.rank1645
    · exact Koala6971.Band2327.Physical.rank1646
    · exact Koala6971.Band2327.Physical.rank1647
    · exact Koala6971.Band2327.Physical.rank1648
    · exact Koala6971.Band2327.Physical.rank1649
    · exact Koala6971.Band2327.Physical.rank1650
    · exact Koala6971.Band2327.Physical.rank1651
    · exact Koala6971.Band2327.Physical.rank1654
    · exact Koala6971.Band2327.Physical.rank1655
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨[2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1644⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩
    · exact ⟨[2328, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2329, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩
    · exact ⟨[2326, 2328, 2334, 2335], ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, _root_.Research6969.PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩

def price : EarlyPrice := ⟨6, 56, 10, 182977965457373/280880394272768, 11125/16066, ![5503007299002, 604888446320, 32952531024, 2942200800], 1540891245798506⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.MarkedExitCandidates1

namespace Koala6971.Band2327.RescueData.HigherHelperCases17
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,1⟩
  bank i := ![Koala6971.Band2327.Physical.src1685.bank, Koala6971.Band2327.Physical.src1686.bank, Koala6971.Band2327.Physical.src1687.bank, Koala6971.Band2327.Physical.src1688.bank, Koala6971.Band2327.Physical.src1689.bank, Koala6971.Band2327.Physical.src1690.bank, Koala6971.Band2327.Physical.src1691.bank, Koala6971.Band2327.Physical.src1692.bank, Koala6971.Band2327.Physical.src1693.bank, Koala6971.Band2327.Physical.src1694.bank, Koala6971.Band2327.Physical.src1695.bank] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 32, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 1

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1685
    · exact Koala6971.Band2327.Physical.rank1686
    · exact Koala6971.Band2327.Physical.rank1687
    · exact Koala6971.Band2327.Physical.rank1688
    · exact Koala6971.Band2327.Physical.rank1689
    · exact Koala6971.Band2327.Physical.rank1690
    · exact Koala6971.Band2327.Physical.rank1691
    · exact Koala6971.Band2327.Physical.rank1692
    · exact Koala6971.Band2327.Physical.rank1693
    · exact Koala6971.Band2327.Physical.rank1694
    · exact Koala6971.Band2327.Physical.rank1695
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1685⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1686⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1687⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1688⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1689⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1690⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1691⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1692⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1693⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1694⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1695⟩

def price : EarlyPrice := ⟨7, 1, 10, 98597191615/100526718976, 7949/9936, ![51064701430, 309866437132, 1017713545, 6106228970], 433139297051796⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases17

namespace Koala6971.Band2327.RescueData.HigherHelperCases18
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,3⟩
  bank i := ![Koala6971.Band2327.Physical.src1696.bank, Koala6971.Band2327.Physical.src1697.bank, Koala6971.Band2327.Physical.src1698.bank, Koala6971.Band2327.Physical.src1699.bank, Koala6971.Band2327.Physical.src1700.bank, Koala6971.Band2327.Physical.src1701.bank, Koala6971.Band2327.Physical.src1702.bank, Koala6971.Band2327.Physical.src1703.bank, Koala6971.Band2327.Physical.src1704.bank, Koala6971.Band2327.Physical.src1705.bank] i
  reserve i := ![0, 1, 3, 8, 13, 20, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 2

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1696
    · exact Koala6971.Band2327.Physical.rank1697
    · exact Koala6971.Band2327.Physical.rank1698
    · exact Koala6971.Band2327.Physical.rank1699
    · exact Koala6971.Band2327.Physical.rank1700
    · exact Koala6971.Band2327.Physical.rank1701
    · exact Koala6971.Band2327.Physical.rank1702
    · exact Koala6971.Band2327.Physical.rank1703
    · exact Koala6971.Band2327.Physical.rank1704
    · exact Koala6971.Band2327.Physical.rank1705
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1696⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1697⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1698⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1699⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1700⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1701⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1702⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1703⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1704⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1705⟩

def price : EarlyPrice := ⟨7, 3, 9, 37819369768819/40000892698624, 41273/51480, ![153424096320, 315542600204, 2538231960, 5076459572], 486306549499436⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases18

namespace Koala6971.Band2327.RescueData.HigherHelperCases19
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,8⟩
  bank i := ![Koala6971.Band2327.Physical.src1706.bank, Koala6971.Band2327.Physical.src1707.bank, Koala6971.Band2327.Physical.src1708.bank, Koala6971.Band2327.Physical.src1709.bank, Koala6971.Band2327.Physical.src1710.bank, Koala6971.Band2327.Physical.src1711.bank, Koala6971.Band2327.Physical.src1712.bank, Koala6971.Band2327.Physical.src1713.bank, Koala6971.Band2327.Physical.src1715.bank, Koala6971.Band2327.Physical.src1714.bank, Koala6971.Band2327.Physical.src1716.bank] i
  reserve i := ![0, 1, 2, 4, 8, 20, 32, 40, 145, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 4

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1706
    · exact Koala6971.Band2327.Physical.rank1707
    · exact Koala6971.Band2327.Physical.rank1708
    · exact Koala6971.Band2327.Physical.rank1709
    · exact Koala6971.Band2327.Physical.rank1710
    · exact Koala6971.Band2327.Physical.rank1711
    · exact Koala6971.Band2327.Physical.rank1712
    · exact Koala6971.Band2327.Physical.rank1713
    · exact Koala6971.Band2327.Physical.rank1715
    · exact Koala6971.Band2327.Physical.rank1714
    · exact Koala6971.Band2327.Physical.rank1716
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1706⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1707⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1708⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1709⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1710⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1711⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1712⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1713⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1715⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1714⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1716⟩

def price : EarlyPrice := ⟨7, 8, 10, 7217424508937498372725315/8171912338142894644789248, 98470/122997, ![873339750531, 663788719039, 6594251094, 4945695204], 851941078468070⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases19

namespace Koala6971.Band2327.RescueData.HigherHelperCases20
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,15⟩
  bank i := ![Koala6971.Band2327.Physical.src1717.bank, Koala6971.Band2327.Physical.src1718.bank, Koala6971.Band2327.Physical.src1719.bank, Koala6971.Band2327.Physical.src1720.bank, Koala6971.Band2327.Physical.src1721.bank, Koala6971.Band2327.Physical.src1723.bank, Koala6971.Band2327.Physical.src1722.bank, Koala6971.Band2327.Physical.src1725.bank, Koala6971.Band2327.Physical.src1724.bank, Koala6971.Band2327.Physical.src1726.bank] i
  reserve i := ![0, 1, 3, 8, 20, 65, 50, 190, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 9

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1717
    · exact Koala6971.Band2327.Physical.rank1718
    · exact Koala6971.Band2327.Physical.rank1719
    · exact Koala6971.Band2327.Physical.rank1720
    · exact Koala6971.Band2327.Physical.rank1721
    · exact Koala6971.Band2327.Physical.rank1723
    · exact Koala6971.Band2327.Physical.rank1722
    · exact Koala6971.Band2327.Physical.rank1725
    · exact Koala6971.Band2327.Physical.rank1724
    · exact Koala6971.Band2327.Physical.rank1726
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1717⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1718⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1719⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1720⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1721⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1723⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1722⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1725⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1724⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1726⟩

def price : EarlyPrice := ⟨7, 15, 9, 5058437678093/6136500584448, 16945/25272, ![16967263596774, 6811975883690, 10215943500, 4086386500], 5648624064134434⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases20

namespace Koala6971.Band2327.RescueData.HigherHelperCases21
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,25⟩
  bank i := ![Koala6971.Band2327.Physical.src1727.bank, Koala6971.Band2327.Physical.src1728.bank, Koala6971.Band2327.Physical.src1729.bank, Koala6971.Band2327.Physical.src1730.bank, Koala6971.Band2327.Physical.src1731.bank, Koala6971.Band2327.Physical.src1732.bank, Koala6971.Band2327.Physical.src1733.bank, Koala6971.Band2327.Physical.src1734.bank, Koala6971.Band2327.Physical.src1735.bank, Koala6971.Band2327.Physical.src1736.bank, Koala6971.Band2327.Physical.src1737.bank] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 16

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1727
    · exact Koala6971.Band2327.Physical.rank1728
    · exact Koala6971.Band2327.Physical.rank1729
    · exact Koala6971.Band2327.Physical.rank1730
    · exact Koala6971.Band2327.Physical.rank1731
    · exact Koala6971.Band2327.Physical.rank1732
    · exact Koala6971.Band2327.Physical.rank1733
    · exact Koala6971.Band2327.Physical.rank1734
    · exact Koala6971.Band2327.Physical.rank1735
    · exact Koala6971.Band2327.Physical.rank1736
    · exact Koala6971.Band2327.Physical.rank1737
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1727⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1728⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1729⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1730⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1731⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1732⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1733⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1734⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1735⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1736⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1737⟩

def price : EarlyPrice := ⟨7, 25, 10, 6052217274973/8321864040448, 8248/11305, ![5080990885236, 1253172844262, 21151863432, 5076459572], 1730321163871985⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases21

namespace Koala6971.Band2327.RescueData.HigherHelperCases22
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,40⟩
  bank i := ![Koala6971.Band2327.Physical.src1738.bank, Koala6971.Band2327.Physical.src1739.bank, Koala6971.Band2327.Physical.src1740.bank, Koala6971.Band2327.Physical.src1741.bank, Koala6971.Band2327.Physical.src1742.bank, Koala6971.Band2327.Physical.src1743.bank, Koala6971.Band2327.Physical.src1744.bank, Koala6971.Band2327.Physical.src1745.bank, Koala6971.Band2327.Physical.src1747.bank, Koala6971.Band2327.Physical.src1748.bank, Koala6971.Band2327.Physical.src1746.bank] i
  reserve i := ![0, 1, 3, 6, 13, 32, 110, 145, 190, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 26

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1738
    · exact Koala6971.Band2327.Physical.rank1739
    · exact Koala6971.Band2327.Physical.rank1740
    · exact Koala6971.Band2327.Physical.rank1741
    · exact Koala6971.Band2327.Physical.rank1742
    · exact Koala6971.Band2327.Physical.rank1743
    · exact Koala6971.Band2327.Physical.rank1744
    · exact Koala6971.Band2327.Physical.rank1745
    · exact Koala6971.Band2327.Physical.rank1747
    · exact Koala6971.Band2327.Physical.rank1748
    · exact Koala6971.Band2327.Physical.rank1746
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1738⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1739⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1740⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1741⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1742⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1743⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1744⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1745⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1747⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1748⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1746⟩

def price : EarlyPrice := ⟨7, 40, 10, 44083624858637/61566059282432, 19357/28172, ![31613884633968, 4808909273656, 23537524752, 3530637936], 5886460413714762⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.HigherHelperCases22

namespace Koala6971.Band2327.RescueData.MarkedExitCandidates2
open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,56⟩
  bank i := ![Koala6971.Band2327.Physical.src1749.bank, Koala6971.Band2327.Physical.src1750.bank, Koala6971.Band2327.Physical.src1751.bank, Koala6971.Band2327.Physical.src1752.bank, Koala6971.Band2327.Physical.src1753.bank, Koala6971.Band2327.Physical.src1754.bank, Koala6971.Band2327.Physical.src1755.bank, Koala6971.Band2327.Physical.src1756.bank, Koala6971.Band2327.Physical.src1757.bank, Koala6971.Band2327.Physical.src1759.bank, Koala6971.Band2327.Physical.src1758.bank] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 145, 190, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 900465
  seedFloor := 41

theorem sources : plan.Sources 2326 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Koala6971.Band2327.Physical.rank1749
    · exact Koala6971.Band2327.Physical.rank1750
    · exact Koala6971.Band2327.Physical.rank1751
    · exact Koala6971.Band2327.Physical.rank1752
    · exact Koala6971.Band2327.Physical.rank1753
    · exact Koala6971.Band2327.Physical.rank1754
    · exact Koala6971.Band2327.Physical.rank1755
    · exact Koala6971.Band2327.Physical.rank1756
    · exact Koala6971.Band2327.Physical.rank1757
    · exact Koala6971.Band2327.Physical.rank1759
    · exact Koala6971.Band2327.Physical.rank1758
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Koala6971.Band2327.Physical.cover1749⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1750⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1751⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1752⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1753⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1754⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1755⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1756⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1757⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1759⟩
    · exact ⟨_, Koala6971.Band2327.Physical.cover1758⟩

def price : EarlyPrice := ⟨7, 56, 10, 1360503545473632727635065/2070476470749970103795712, 75725/123822, ![27561305161256, 3046544877568, 39142027592, 4193800088], 4484203721386322⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Koala6971.Band2327.RescueData.MarkedExitCandidates2
