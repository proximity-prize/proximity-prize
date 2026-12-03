import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgePhysical20_d8b136623f84d282

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,34⟩
  bank i := ![bank142 6096, bank156 6096, bank192 6858, bank193 6858, bank193 7715, bank204 10983, bank238 15636, bank268 25043, bank340 64247, bank377 102908, bank353 91474] i
  reserve i := ![0, 1, 2, 3, 4, 8, 20, 40, 110, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 34

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank238 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank268 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank340 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank377 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank353 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1033⟩
    · exact ⟨_, cover1034⟩
    · exact ⟨_, cover1035⟩
    · exact ⟨_, cover1036⟩
    · exact ⟨_, cover1037⟩
    · exact ⟨_, cover1038⟩
    · exact ⟨_, cover1039⟩
    · exact ⟨_, cover1040⟩
    · exact ⟨_, cover1043⟩
    · exact ⟨_, cover1045⟩
    · exact ⟨_, cover1044⟩

def price : EarlyPrice := ⟨3, 34, 10, 65/100, 60/100, ![1362085965864, 224130671484, 40634391060, 2390280510], 1184494018727037⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons30


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,35⟩
  bank i := ![bank142 5419, bank157 5419, bank157 6096, bank192 6858, bank194 6858, bank204 9763, bank228 13899, bank250 19788, bank301 40111, bank353 81311, bank366 115771] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 65, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 35

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank192 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank194 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank250 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank301 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank353 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank366 115771
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1046⟩
    · exact ⟨_, cover1047⟩
    · exact ⟨_, cover1048⟩
    · exact ⟨_, cover1049⟩
    · exact ⟨_, cover1050⟩
    · exact ⟨_, cover1051⟩
    · exact ⟨_, cover1052⟩
    · exact ⟨_, cover1053⟩
    · exact ⟨_, cover1056⟩
    · exact ⟨_, cover1057⟩
    · exact ⟨_, cover1058⟩

def price : EarlyPrice := ⟨3, 35, 10, 65/100, 60/100, ![1577408817750, 212247980703, 35630028750, 2036020695], 1093359339730716⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons31


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,36⟩
  bank i := ![bank142 4817, bank156 5419, bank156 6096, bank156 6858, bank193 8679, bank204 8679, bank228 12355, bank249 25043, bank324 72277, bank353 72277] i
  reserve i := ![0, 1, 2, 3, 6, 8, 16, 40, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 36

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank324 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank353 72277
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1059⟩
    · exact ⟨_, cover1060⟩
    · exact ⟨_, cover1061⟩
    · exact ⟨_, cover1062⟩
    · exact ⟨_, cover1063⟩
    · exact ⟨_, cover1064⟩
    · exact ⟨_, cover1065⟩
    · exact ⟨_, cover1066⟩
    · exact ⟨_, cover1069⟩
    · exact ⟨_, cover1070⟩

def price : EarlyPrice := ⟨3, 36, 9, 65/100, 70/100, ![1012929124411, 161481540562, 29682802074, 1649059974], 921303978885958⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons32


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,37⟩
  bank i := ![bank142 4817, bank142 5419, bank156 5419, bank156 6096, bank156 7715, bank193 7715, bank204 9763, bank234 15636, bank310 45124, bank365 91474, bank375 130242] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 85, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 37

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank234 15636
    · exact Checkpoint.EarlyJoinBridgeRanks.rank310 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank365 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank375 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1071⟩
    · exact ⟨_, cover1072⟩
    · exact ⟨_, cover1073⟩
    · exact ⟨_, cover1074⟩
    · exact ⟨_, cover1075⟩
    · exact ⟨_, cover1076⟩
    · exact ⟨_, cover1077⟩
    · exact ⟨_, cover1078⟩
    · exact ⟨_, cover1081⟩
    · exact ⟨_, cover1082⟩
    · exact ⟨_, cover1083⟩

def price : EarlyPrice := ⟨3, 37, 10, 65/100, 70/100, ![1875984408312, 258090437514, 44219776520, 2390280510], 1149019231546206⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons33


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,38⟩
  bank i := ![bank134 4817, bank142 4817, bank155 6096, bank156 6858, bank193 6858, bank205 8679, bank223 12355, bank243 17590, bank310 40111, bank339 91474, bank366 81311] i
  reserve i := ![0, 1, 3, 4, 6, 10, 16, 32, 85, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 38

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank205 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank223 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank243 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank310 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank339 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank366 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1084⟩
    · exact ⟨_, cover1085⟩
    · exact ⟨_, cover1086⟩
    · exact ⟨_, cover1087⟩
    · exact ⟨_, cover1088⟩
    · exact ⟨_, cover1089⟩
    · exact ⟨_, cover1090⟩
    · exact ⟨_, cover1091⟩
    · exact ⟨_, cover1094⟩
    · exact ⟨_, cover1095⟩
    · exact ⟨_, cover1096⟩

def price : EarlyPrice := ⟨3, 38, 10, 65/100, 60/100, ![1353186590672, 195884188559, 38684029720, 2036020695], 939794193379274⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons34


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,39⟩
  bank i := ![bank135 4282, bank142 4817, bank142 5419, bank156 5419, bank156 6096, bank194 7715, bank234 13899, bank324 50764, bank376 102908, bank365 81311, bank338 72277] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 110, 245, 190, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 39

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank135 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank194 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank234 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank324 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank376 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank365 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank338 72277
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1097⟩
    · exact ⟨_, cover1098⟩
    · exact ⟨_, cover1099⟩
    · exact ⟨_, cover1100⟩
    · exact ⟨_, cover1101⟩
    · exact ⟨_, cover1102⟩
    · exact ⟨_, cover1103⟩
    · exact ⟨_, cover1106⟩
    · exact ⟨_, cover1109⟩
    · exact ⟨_, cover1108⟩
    · exact ⟨_, cover1107⟩

def price : EarlyPrice := ⟨3, 39, 10, 65/100, 60/100, ![1562392580268, 244063230402, 47824626150, 2452567950], 1047230292295579⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons35
