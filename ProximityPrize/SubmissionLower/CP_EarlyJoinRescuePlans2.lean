import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMainPlans8_1f4c98421aa2a161
import ProximityPrize.SubmissionLower.CP_EarlyJoinSmall
import ProximityPrize.SubmissionLower.CP_EarlyJoinMainPlans1
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
set_option Elab.async false

-- merge9 module CP_EarlyJoinRescuePlans0
section Merged_CP_EarlyJoinRescuePlans0

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons0
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,4⟩
  bank i := ![bank221 57109, bank221 64247, bank236 91474, bank245 115771, bank269 146522, bank315 185441, bank252 234698, bank347 264035, bank382 677451] i
  reserve i := ![0, 1, 6, 10, 16, 25, 20, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 4

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 57109
    · exact Checkpoint.EarlyJoinRanks.rank221 64247
    · exact Checkpoint.EarlyJoinRanks.rank236 91474
    · exact Checkpoint.EarlyJoinRanks.rank245 115771
    · exact Checkpoint.EarlyJoinRanks.rank269 146522
    · exact Checkpoint.EarlyJoinRanks.rank315 185441
    · exact Checkpoint.EarlyJoinRanks.rank252 234698
    · exact Checkpoint.EarlyJoinRanks.rank347 264035
    · exact Checkpoint.EarlyJoinRanks.rank382 677451
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover665⟩
    · exact ⟨_, cover666⟩
    · exact ⟨_, cover667⟩
    · exact ⟨_, cover668⟩
    · exact ⟨_, cover669⟩
    · exact ⟨_, cover672⟩
    · exact ⟨_, cover670⟩
    · exact ⟨_, cover674⟩
    · exact ⟨_, cover675⟩

def price : EarlyPrice := ⟨3, 4, 8, 95/100, 80/100, ![1054909760925, 544498772468, 4687096750, 2343564930], 10959314630275786⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons0


namespace Lower6960.EarlyJoinRescueData.CubicSingletons1
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,5⟩
  bank i := ![bank220 57109, bank220 64247, bank227 64247, bank227 72277, bank227 81311, bank227 102908, bank244 115771, bank244 102908, bank252 102908, bank303 185441, bank384 475797] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 8, 10, 25, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 5

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank220 57109
    · exact Checkpoint.EarlyJoinRanks.rank220 64247
    · exact Checkpoint.EarlyJoinRanks.rank227 64247
    · exact Checkpoint.EarlyJoinRanks.rank227 72277
    · exact Checkpoint.EarlyJoinRanks.rank227 81311
    · exact Checkpoint.EarlyJoinRanks.rank227 102908
    · exact Checkpoint.EarlyJoinRanks.rank244 115771
    · exact Checkpoint.EarlyJoinRanks.rank244 102908
    · exact Checkpoint.EarlyJoinRanks.rank252 102908
    · exact Checkpoint.EarlyJoinRanks.rank303 185441
    · exact Checkpoint.EarlyJoinRanks.rank384 475797
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover676⟩
    · exact ⟨_, cover677⟩
    · exact ⟨_, cover678⟩
    · exact ⟨_, cover679⟩
    · exact ⟨_, cover680⟩
    · exact ⟨_, cover681⟩
    · exact ⟨_, cover683⟩
    · exact ⟨_, cover682⟩
    · exact ⟨_, cover684⟩
    · exact ⟨_, cover685⟩
    · exact ⟨_, cover686⟩

def price : EarlyPrice := ⟨3, 5, 10, 95/100, 80/100, ![926123634996, 391754359413, 5858868680, 2343564930], 10250198076901441⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons1


namespace Lower6960.EarlyJoinRescueData.CubicSingletons10
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,14⟩
  bank i := ![bank221 31694, bank221 35655, bank237 40111, bank237 50764, bank245 64247, bank252 72277, bank303 91474, bank252 130242, bank345 185441, bank342 677451, bank371 297039] i
  reserve i := ![0, 1, 3, 6, 10, 13, 20, 20, 50, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 14

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 31694
    · exact Checkpoint.EarlyJoinRanks.rank221 35655
    · exact Checkpoint.EarlyJoinRanks.rank237 40111
    · exact Checkpoint.EarlyJoinRanks.rank237 50764
    · exact Checkpoint.EarlyJoinRanks.rank245 64247
    · exact Checkpoint.EarlyJoinRanks.rank252 72277
    · exact Checkpoint.EarlyJoinRanks.rank303 91474
    · exact Checkpoint.EarlyJoinRanks.rank252 130242
    · exact Checkpoint.EarlyJoinRanks.rank345 185441
    · exact Checkpoint.EarlyJoinRanks.rank342 677451
    · exact Checkpoint.EarlyJoinRanks.rank371 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover777⟩
    · exact ⟨_, cover778⟩
    · exact ⟨_, cover779⟩
    · exact ⟨_, cover780⟩
    · exact ⟨_, cover781⟩
    · exact ⟨_, cover782⟩
    · exact ⟨_, cover784⟩
    · exact ⟨_, cover783⟩
    · exact ⟨_, cover787⟩
    · exact ⟨_, cover788⟩
    · exact ⟨_, cover789⟩

def price : EarlyPrice := ⟨3, 14, 10, 90/100, 80/100, ![3692177727453, 561445448751, 13614357294, 1944925314], 6770129019456721⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons10


namespace Lower6960.EarlyJoinRescueData.CubicSingletons11
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,15⟩
  bank i := ![bank220 31694, bank228 31694, bank227 35655, bank227 45124, bank237 57109, bank252 57109, bank252 81311, bank303 102908, bank328 185441, bank342 602179, bank385 264035] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 25, 50, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 15

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank220 31694
    · exact Checkpoint.EarlyJoinRanks.rank228 31694
    · exact Checkpoint.EarlyJoinRanks.rank227 35655
    · exact Checkpoint.EarlyJoinRanks.rank227 45124
    · exact Checkpoint.EarlyJoinRanks.rank237 57109
    · exact Checkpoint.EarlyJoinRanks.rank252 57109
    · exact Checkpoint.EarlyJoinRanks.rank252 81311
    · exact Checkpoint.EarlyJoinRanks.rank303 102908
    · exact Checkpoint.EarlyJoinRanks.rank328 185441
    · exact Checkpoint.EarlyJoinRanks.rank342 602179
    · exact Checkpoint.EarlyJoinRanks.rank385 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover790⟩
    · exact ⟨_, cover791⟩
    · exact ⟨_, cover792⟩
    · exact ⟨_, cover793⟩
    · exact ⟨_, cover794⟩
    · exact ⟨_, cover795⟩
    · exact ⟨_, cover796⟩
    · exact ⟨_, cover798⟩
    · exact ⟨_, cover800⟩
    · exact ⟨_, cover801⟩
    · exact ⟨_, cover802⟩

def price : EarlyPrice := ⟨3, 15, 10, 90/100, 80/100, ![3516361643884, 505266827603, 17926945720, 2390280510], 6547480685459393⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons11


namespace Lower6960.EarlyJoinRescueData.CubicSingletons12
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,3,1,16⟩
  bank i := ![bank221 28173, bank221 31694, bank227 40111, bank245 57109, bank304 91474, bank299 234698, bank371 264035, bank355 964572, bank382 334168] i
  reserve i := ![0, 1, 4, 10, 25, 40, 85, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 16

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 28173
    · exact Checkpoint.EarlyJoinRanks.rank221 31694
    · exact Checkpoint.EarlyJoinRanks.rank227 40111
    · exact Checkpoint.EarlyJoinRanks.rank245 57109
    · exact Checkpoint.EarlyJoinRanks.rank304 91474
    · exact Checkpoint.EarlyJoinRanks.rank299 234698
    · exact Checkpoint.EarlyJoinRanks.rank371 264035
    · exact Checkpoint.EarlyJoinRanks.rank355 964572
    · exact Checkpoint.EarlyJoinRanks.rank382 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover803⟩
    · exact ⟨_, cover804⟩
    · exact ⟨_, cover805⟩
    · exact ⟨_, cover806⟩
    · exact ⟨_, cover808⟩
    · exact ⟨_, cover810⟩
    · exact ⟨_, cover811⟩
    · exact ⟨_, cover812⟩
    · exact ⟨_, cover813⟩

def price : EarlyPrice := ⟨3, 16, 8, 90/100, 70/100, ![6008018041536, 798029372908, 18748350880, 2343564930], 7376323549714089⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons12


namespace Lower6960.EarlyJoinRescueData.CubicSingletons13
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,17⟩
  bank i := ![bank221 25043, bank221 28173, bank221 28173, bank227 31694, bank228 35655, bank237 40111, bank245 50764, bank270 81311, bank313 130242, bank342 535271, bank383 297039] i
  reserve i := ![0, 1, 1, 2, 4, 6, 10, 20, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 17

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 25043
    · exact Checkpoint.EarlyJoinRanks.rank221 28173
    · exact Checkpoint.EarlyJoinRanks.rank221 28173
    · exact Checkpoint.EarlyJoinRanks.rank227 31694
    · exact Checkpoint.EarlyJoinRanks.rank228 35655
    · exact Checkpoint.EarlyJoinRanks.rank237 40111
    · exact Checkpoint.EarlyJoinRanks.rank245 50764
    · exact Checkpoint.EarlyJoinRanks.rank270 81311
    · exact Checkpoint.EarlyJoinRanks.rank313 130242
    · exact Checkpoint.EarlyJoinRanks.rank342 535271
    · exact Checkpoint.EarlyJoinRanks.rank383 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover814⟩
    · exact ⟨_, cover815⟩
    · exact ⟨_, cover815⟩
    · exact ⟨_, cover816⟩
    · exact ⟨_, cover817⟩
    · exact ⟨_, cover818⟩
    · exact ⟨_, cover819⟩
    · exact ⟨_, cover820⟩
    · exact ⟨_, cover823⟩
    · exact ⟨_, cover824⟩
    · exact ⟨_, cover825⟩

def price : EarlyPrice := ⟨3, 17, 10, 85/100, 80/100, ![3542413307851, 458027983219, 20317201670, 2390280510], 5396897190533259⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons13

end Merged_CP_EarlyJoinRescuePlans0

-- merge9 module CP_Batch_EarlyJoinPhysical19_d8e2729836d5327e
section Merged_CP_Batch_EarlyJoinPhysical19_d8e2729836d5327e

/- Transported from Checkpoint.EarlyJoinPhysical19. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src875 : Request := ⟨⟨⟨8300,11579,2498,3000000⟩,17139238515245056,491470625461013⟩,145,3,1,385979,21⟩

theorem cover875 : Cover (Triangular src875) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src876 : Request := ⟨⟨⟨825,1151,248,17590⟩,16903818182656,48256472894⟩,0,3,1,385979,22⟩

theorem cover876 : Cover (Triangular src876) 2411 2334 [2346, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src877 : Request := ⟨⟨⟨1000,1395,301,17590⟩,30103476895744,104105680031⟩,1,3,1,385979,22⟩

theorem cover877 : Cover (Triangular src877) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src878 : Request := ⟨⟨⟨1000,1395,301,19788⟩,30103476895744,104105680031⟩,2,3,1,385979,22⟩

theorem cover878 : Cover (Triangular src878) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src879 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,3,3,1,385979,22⟩

theorem cover879 : Cover (Triangular src879) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src880 : Request := ⟨⟨⟨1200,1674,368,22261⟩,52718727069696,218807905514⟩,4,3,1,385979,22⟩

theorem cover880 : Cover (Triangular src880) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src881 : Request := ⟨⟨⟨1450,2023,445,28173⟩,92998964346880,466511127281⟩,8,3,1,385979,22⟩

theorem cover881 : Cover (Triangular src881) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src883 : Request := ⟨⟨⟨2600,3628,798,57109⟩,535425056505856,4816500515660⟩,25,3,1,385979,22⟩

theorem cover883 : Cover (Triangular src883) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src885 : Request := ⟨⟨⟨5700,7953,1750,115771⟩,5637370734182400,111115710437454⟩,65,3,1,385979,22⟩

theorem cover885 : Cover (Triangular src885) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src886 : Request := ⟨⟨⟨6900,9626,2077,475797⟩,9849424459857920,234809190715807⟩,110,3,1,385979,22⟩

theorem cover886 : Cover (Triangular src886) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src887 : Request := ⟨⟨⟨10000,13953,3010,185441⟩,29974681586237440,1036125345444439⟩,110,3,1,385979,22⟩

theorem cover887 : Cover (Triangular src887) 2411 2334 [2334, 2337, 2346, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src888 : Request := ⟨⟨⟨8300,11579,2498,2474877⟩,17139238515245056,491470625461013⟩,145,3,1,385979,22⟩

theorem cover888 : Cover (Triangular src888) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src889 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,0,3,1,385979,23⟩

theorem cover889 : Cover (Triangular src889) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src890 : Request := ⟨⟨⟨1000,1395,307,15636⟩,30557599170560,105715278267⟩,1,3,1,385979,23⟩

theorem cover890 : Cover (Triangular src890) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src891 : Request := ⟨⟨⟨1000,1395,301,17590⟩,30103476895744,104105680031⟩,2,3,1,385979,23⟩

theorem cover891 : Cover (Triangular src891) 2411 2334 [2339, 2357, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src892 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,4,3,1,385979,23⟩

theorem cover892 : Cover (Triangular src892) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src893 : Request := ⟨⟨⟨1450,2023,445,25043⟩,92998964346880,466511127281⟩,8,3,1,385979,23⟩

theorem cover893 : Cover (Triangular src893) 2411 2334 [2339, 2357, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src894 : Request := ⟨⟨⟨2100,2930,645,45124⟩,282396798484480,2051392203643⟩,20,3,1,385979,23⟩

theorem cover894 : Cover (Triangular src894) 2411 2334 [2335, 2341, 2358, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src899 : Request := ⟨⟨⟨4800,6697,1474,81311⟩,3367547627110400,55891290082931⟩,50,3,1,385979,23⟩

theorem cover899 : Cover (Triangular src899) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src900 : Request := ⟨⟨⟨4800,6697,1474,130242⟩,3367547627110400,55891290082931⟩,65,3,1,385979,23⟩

theorem cover900 : Cover (Triangular src900) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src901 : Request := ⟨⟨⟨6900,9626,2077,375939⟩,9849424459857920,234809190715807⟩,110,3,1,385979,23⟩

theorem cover901 : Cover (Triangular src901) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src902 : Request := ⟨⟨⟨10000,13953,3070,164837⟩,30428373265940480,1052197377228338⟩,110,3,1,385979,23⟩

theorem cover902 : Cover (Triangular src902) 2411 2334 [2343, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src903 : Request := ⟨⟨⟨8300,11579,2498,1955459⟩,17139238515245056,491470625461013⟩,145,3,1,385979,23⟩

theorem cover903 : Cover (Triangular src903) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src904 : Request := ⟨⟨⟨825,1151,248,13899⟩,16903818182656,48256472894⟩,0,3,1,385979,24⟩

theorem cover904 : Cover (Triangular src904) 2411 2334 [2346, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src905 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,1,3,1,385979,24⟩

theorem cover905 : Cover (Triangular src905) 2411 2334 [2345, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src906 : Request := ⟨⟨⟨1000,1395,301,15636⟩,30103476895744,104105680031⟩,2,3,1,385979,24⟩

theorem cover906 : Cover (Triangular src906) 2411 2334 [2337, 2349, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src907 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,4,3,1,385979,24⟩

theorem cover907 : Cover (Triangular src907) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src908 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,8,3,1,385979,24⟩

theorem cover908 : Cover (Triangular src908) 2411 2334 [2339, 2357, 2408, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src909 : Request := ⟨⟨⟨2100,2930,645,40111⟩,282396798484480,2051392203643⟩,20,3,1,385979,24⟩

theorem cover909 : Cover (Triangular src909) 2411 2334 [2338, 2352, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src914 : Request := ⟨⟨⟨5700,7953,1750,91474⟩,5637370734182400,111115710437454⟩,65,3,1,385979,24⟩

theorem cover914 : Cover (Triangular src914) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src915 : Request := ⟨⟨⟨6900,9626,2118,297039⟩,9997036108906496,238415548481346⟩,110,3,1,385979,24⟩

theorem cover915 : Cover (Triangular src915) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src916 : Request := ⟨⟨⟨8300,11580,2548,164837⟩,17399709518790656,499263802703202⟩,110,3,1,385979,24⟩

theorem cover916 : Cover (Triangular src916) 2411 2334 [2342, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src917 : Request := ⟨⟨⟨10000,13953,3070,146522⟩,30428373265940480,1052197377228338⟩,110,3,1,385979,24⟩

theorem cover917 : Cover (Triangular src917) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src918 : Request := ⟨⟨⟨8300,11579,2498,1545055⟩,17139238515245056,491470625461013⟩,145,3,1,385979,24⟩

theorem cover918 : Cover (Triangular src918) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src919 : Request := ⟨⟨⟨690,963,208,13899⟩,9921631092736,23724874690⟩,0,3,1,385979,25⟩

theorem cover919 : Cover (Triangular src919) 2411 2334 [2343, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical20. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src920 : Request := ⟨⟨⟨825,1151,248,13899⟩,16903818182656,48256472894⟩,1,3,1,385979,25⟩

theorem cover920 : Cover (Triangular src920) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src921 : Request := ⟨⟨⟨1000,1395,301,17590⟩,30103476895744,104105680031⟩,4,3,1,385979,25⟩

theorem cover921 : Cover (Triangular src921) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src922 : Request := ⟨⟨⟨1200,1674,368,22261⟩,52718727069696,218807905514⟩,8,3,1,385979,25⟩

theorem cover922 : Cover (Triangular src922) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src923 : Request := ⟨⟨⟨2100,2930,645,35655⟩,282396798484480,2051392203643⟩,20,3,1,385979,25⟩

theorem cover923 : Cover (Triangular src923) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src926 : Request := ⟨⟨⟨3950,5511,1213,72277⟩,1877062482395136,25637257621145⟩,50,3,1,385979,25⟩

theorem cover926 : Cover (Triangular src926) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src927 : Request := ⟨⟨⟨5700,7952,1750,146522⟩,5637370734182400,111070724916873⟩,85,3,1,385979,25⟩

theorem cover927 : Cover (Triangular src927) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src928 : Request := ⟨⟨⟨6900,9626,2118,234698⟩,9997036108906496,238415548481346⟩,110,3,1,385979,25⟩

theorem cover928 : Cover (Triangular src928) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src929 : Request := ⟨⟨⟨10000,13953,3070,130242⟩,30428373265940480,1052197377228338⟩,110,3,1,385979,25⟩

theorem cover929 : Cover (Triangular src929) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src930 : Request := ⟨⟨⟨8300,11579,2498,964572⟩,17139238515245056,491470625461013⟩,145,3,1,385979,25⟩

theorem cover930 : Cover (Triangular src930) 2411 2334 [2334, 2337, 2345, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src931 : Request := ⟨⟨⟨690,963,212,10983⟩,10065769922560,24078187611⟩,0,3,1,385979,26⟩

theorem cover931 : Cover (Triangular src931) 2411 2334 [2341, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src932 : Request := ⟨⟨⟨825,1151,248,12355⟩,16903818182656,48256472894⟩,1,3,1,385979,26⟩

theorem cover932 : Cover (Triangular src932) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src933 : Request := ⟨⟨⟨825,1151,253,13899⟩,17161575202816,49010625289⟩,2,3,1,385979,26⟩

theorem cover933 : Cover (Triangular src933) 2411 2334 [2349, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src934 : Request := ⟨⟨⟨1000,1395,301,13899⟩,30103476895744,104105680031⟩,3,3,1,385979,26⟩

theorem cover934 : Cover (Triangular src934) 2411 2334 [2337, 2349, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src935 : Request := ⟨⟨⟨1000,1395,301,15636⟩,30103476895744,104105680031⟩,4,3,1,385979,26⟩

theorem cover935 : Cover (Triangular src935) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src936 : Request := ⟨⟨⟨1000,1395,307,19788⟩,30557599170560,105715278267⟩,6,3,1,385979,26⟩

theorem cover936 : Cover (Triangular src936) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src937 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,8,3,1,385979,26⟩

theorem cover937 : Cover (Triangular src937) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src938 : Request := ⟨⟨⟨2100,2930,645,31694⟩,282396798484480,2051392203643⟩,20,3,1,385979,26⟩

theorem cover938 : Cover (Triangular src938) 2411 2334 [2344, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src941 : Request := ⟨⟨⟨4800,6697,1474,81311⟩,3367547627110400,55891290082931⟩,65,3,1,385979,26⟩

theorem cover941 : Cover (Triangular src941) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src942 : Request := ⟨⟨⟨8300,11579,2548,475797⟩,17399709518790656,499124969898998⟩,145,3,1,385979,26⟩

theorem cover942 : Cover (Triangular src942) 2411 2334 [2334, 2337, 2345, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src943 : Request := ⟨⟨⟨10000,13952,3070,164837⟩,30428373265940480,1051954539834997⟩,145,3,1,385979,26⟩

theorem cover943 : Cover (Triangular src943) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src944 : Request := ⟨⟨⟨690,963,212,9763⟩,10065769922560,24078187611⟩,0,3,1,385979,27⟩

theorem cover944 : Cover (Triangular src944) 2411 2334 [2344, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src945 : Request := ⟨⟨⟨825,1151,248,10983⟩,16903818182656,48256472894⟩,1,3,1,385979,27⟩

theorem cover945 : Cover (Triangular src945) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src946 : Request := ⟨⟨⟨825,1151,248,12355⟩,16903818182656,48256472894⟩,2,3,1,385979,27⟩

theorem cover946 : Cover (Triangular src946) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src947 : Request := ⟨⟨⟨1000,1395,301,13899⟩,30103476895744,104105680031⟩,4,3,1,385979,27⟩

theorem cover947 : Cover (Triangular src947) 2411 2334 [2340, 2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src948 : Request := ⟨⟨⟨1000,1395,307,17590⟩,30557599170560,105715278267⟩,6,3,1,385979,27⟩

theorem cover948 : Cover (Triangular src948) 2411 2334 [2347, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src949 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,8,3,1,385979,27⟩

theorem cover949 : Cover (Triangular src949) 2411 2334 [2344, 2376, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src950 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,13,3,1,385979,27⟩

theorem cover950 : Cover (Triangular src950) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src951 : Request := ⟨⟨⟨2600,3627,783,45124⟩,527755772952576,4741611634368⟩,32,3,1,385979,27⟩

theorem cover951 : Cover (Triangular src951) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src954 : Request := ⟨⟨⟨4800,6697,1474,72277⟩,3367547627110400,55891290082931⟩,65,3,1,385979,27⟩

theorem cover954 : Cover (Triangular src954) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src955 : Request := ⟨⟨⟨8300,11579,2548,264035⟩,17399709518790656,499124969898998⟩,145,3,1,385979,27⟩

theorem cover955 : Cover (Triangular src955) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src956 : Request := ⟨⟨⟨10000,13952,3070,146522⟩,30428373265940480,1051954539834997⟩,145,3,1,385979,27⟩

theorem cover956 : Cover (Triangular src956) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src957 : Request := ⟨⟨⟨690,963,212,8679⟩,10065769922560,24078187611⟩,0,3,1,385979,28⟩

theorem cover957 : Cover (Triangular src957) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src958 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,1,3,1,385979,28⟩

theorem cover958 : Cover (Triangular src958) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src959 : Request := ⟨⟨⟨825,1151,248,10983⟩,16903818182656,48256472894⟩,2,3,1,385979,28⟩

theorem cover959 : Cover (Triangular src959) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src960 : Request := ⟨⟨⟨825,1151,253,12355⟩,17161575202816,49010625289⟩,3,3,1,385979,28⟩

theorem cover960 : Cover (Triangular src960) 2411 2334 [2351, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical21. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src961 : Request := ⟨⟨⟨825,1151,253,13899⟩,17161575202816,49010625289⟩,4,3,1,385979,28⟩

theorem cover961 : Cover (Triangular src961) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src962 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,6,3,1,385979,28⟩

theorem cover962 : Cover (Triangular src962) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src963 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,8,3,1,385979,28⟩

theorem cover963 : Cover (Triangular src963) 2411 2334 [2346, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src964 : Request := ⟨⟨⟨1450,2023,445,19788⟩,92998964346880,466511127281⟩,13,3,1,385979,28⟩

theorem cover964 : Cover (Triangular src964) 2411 2334 [2339, 2356, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src965 : Request := ⟨⟨⟨2600,3627,798,35655⟩,535425056505856,4812227595495⟩,32,3,1,385979,28⟩

theorem cover965 : Cover (Triangular src965) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src968 : Request := ⟨⟨⟨8300,11579,2548,185441⟩,17399709518790656,499124969898998⟩,145,3,1,385979,28⟩

theorem cover968 : Cover (Triangular src968) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src969 : Request := ⟨⟨⟨10000,13952,3070,130242⟩,30428373265940480,1051954539834997⟩,145,3,1,385979,28⟩

theorem cover969 : Cover (Triangular src969) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src970 : Request := ⟨⟨⟨690,963,212,7715⟩,10065769922560,24078187611⟩,0,3,1,385979,29⟩

theorem cover970 : Cover (Triangular src970) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src971 : Request := ⟨⟨⟨690,963,212,8679⟩,10065769922560,24078187611⟩,1,3,1,385979,29⟩

theorem cover971 : Cover (Triangular src971) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src972 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,2,3,1,385979,29⟩

theorem cover972 : Cover (Triangular src972) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src973 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,3,3,1,385979,29⟩

theorem cover973 : Cover (Triangular src973) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src974 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,6,3,1,385979,29⟩

theorem cover974 : Cover (Triangular src974) 2411 2334 [2339, 2356, 2407, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src975 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,16,3,1,385979,29⟩

theorem cover975 : Cover (Triangular src975) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src976 : Request := ⟨⟨⟨2600,3627,798,31694⟩,535425056505856,4812227595495⟩,32,3,1,385979,29⟩

theorem cover976 : Cover (Triangular src976) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src979 : Request := ⟨⟨⟨4800,6696,1474,130242⟩,3367547627110400,55864419956306⟩,85,3,1,385979,29⟩

theorem cover979 : Cover (Triangular src979) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src980 : Request := ⟨⟨⟨5700,7952,1750,72277⟩,5637370734182400,111070724916873⟩,85,3,1,385979,29⟩

theorem cover980 : Cover (Triangular src980) 2411 2334 [2336, 2345, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src981 : Request := ⟨⟨⟨6900,9626,2118,102908⟩,9997036108906496,238415548481346⟩,110,3,1,385979,29⟩

theorem cover981 : Cover (Triangular src981) 2411 2334 [2346, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src982 : Request := ⟨⟨⟨10000,13952,3070,115771⟩,30428373265940480,1051954539834997⟩,145,3,1,385979,29⟩

theorem cover982 : Cover (Triangular src982) 2411 2334 [2339, 2355, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src983 : Request := ⟨⟨⟨560,781,169,8679⟩,5316921262080,10299257375⟩,0,3,1,385979,30⟩

theorem cover983 : Cover (Triangular src983) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src984 : Request := ⟨⟨⟨690,963,208,8679⟩,9921631092736,23724874690⟩,1,3,1,385979,30⟩

theorem cover984 : Cover (Triangular src984) 2411 2334 [2346, 2387, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src985 : Request := ⟨⟨⟨690,962,208,9763⟩,9921631092736,23645774460⟩,2,3,1,385979,30⟩

theorem cover985 : Cover (Triangular src985) 2411 2334 [2341, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src986 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,4,3,1,385979,30⟩

theorem cover986 : Cover (Triangular src986) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src987 : Request := ⟨⟨⟨1000,1395,315,10983⟩,31157463285760,107844841957⟩,6,3,1,385979,30⟩

theorem cover987 : Cover (Triangular src987) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src988 : Request := ⟨⟨⟨1200,1674,378,13899⟩,53798525730816,223406703910⟩,10,3,1,385979,30⟩

theorem cover988 : Cover (Triangular src988) 2411 2334 [2338, 2352, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src989 : Request := ⟨⟨⟨2100,2930,645,25043⟩,282396798484480,2051392203643⟩,25,3,1,385979,30⟩

theorem cover989 : Cover (Triangular src989) 2411 2334 [2344, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src992 : Request := ⟨⟨⟨3950,5510,1213,64247⟩,1877062482395136,25622281045803⟩,65,3,1,385979,30⟩

theorem cover992 : Cover (Triangular src992) 2411 2334 [2344, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src993 : Request := ⟨⟨⟨5700,7952,1796,64247⟩,5749327563587584,113334118485107⟩,85,3,1,385979,30⟩

theorem cover993 : Cover (Triangular src993) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src994 : Request := ⟨⟨⟨8300,11579,2548,115771⟩,17399709518790656,499124969898998⟩,145,3,1,385979,30⟩

theorem cover994 : Cover (Triangular src994) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src995 : Request := ⟨⟨⟨10000,13950,3070,185441⟩,30428373265940480,1051468979452278⟩,190,3,1,385979,30⟩

theorem cover995 : Cover (Triangular src995) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src996 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,0,3,1,385979,31⟩

theorem cover996 : Cover (Triangular src996) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src997 : Request := ⟨⟨⟨690,963,208,7715⟩,9921631092736,23724874690⟩,1,3,1,385979,31⟩

theorem cover997 : Cover (Triangular src997) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src998 : Request := ⟨⟨⟨690,962,208,8679⟩,9921631092736,23645774460⟩,2,3,1,385979,31⟩

theorem cover998 : Cover (Triangular src998) 2411 2334 [2343, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src999 : Request := ⟨⟨⟨690,962,212,9763⟩,10065769922560,23997864317⟩,3,3,1,385979,31⟩

theorem cover999 : Cover (Triangular src999) 2411 2334 [2347, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1000 : Request := ⟨⟨⟨825,1151,253,12355⟩,17161575202816,49010625289⟩,6,3,1,385979,31⟩

theorem cover1000 : Cover (Triangular src1000) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1001 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,8,3,1,385979,31⟩

theorem cover1001 : Cover (Triangular src1001) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical22. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1002 : Request := ⟨⟨⟨1450,2023,445,17590⟩,92998964346880,466511127281⟩,16,3,1,385979,31⟩

theorem cover1002 : Cover (Triangular src1002) 2411 2334 [2344, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1003 : Request := ⟨⟨⟨2100,2929,645,31694⟩,282396798484480,2049139102608⟩,32,3,1,385979,31⟩

theorem cover1003 : Cover (Triangular src1003) 2411 2334 [2337, 2349, 2382, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1006 : Request := ⟨⟨⟨3950,5510,1213,50764⟩,1877062482395136,25622281045803⟩,65,3,1,385979,31⟩

theorem cover1006 : Cover (Triangular src1006) 2411 2334 [2338, 2351, 2388, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1007 : Request := ⟨⟨⟨5700,7951,1750,115771⟩,5637370734182400,111025751789870⟩,110,3,1,385979,31⟩

theorem cover1007 : Cover (Triangular src1007) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1008 : Request := ⟨⟨⟨8300,11579,2548,102908⟩,17399709518790656,499124969898998⟩,145,3,1,385979,31⟩

theorem cover1008 : Cover (Triangular src1008) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1009 : Request := ⟨⟨⟨560,781,176,6096⟩,5482316038144,10627925923⟩,0,3,1,385979,32⟩

theorem cover1009 : Cover (Triangular src1009) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1010 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,1,3,1,385979,32⟩

theorem cover1010 : Cover (Triangular src1010) 2411 2334 [2349, 2398, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1011 : Request := ⟨⟨⟨690,962,208,7715⟩,9921631092736,23645774460⟩,2,3,1,385979,32⟩

theorem cover1011 : Cover (Triangular src1011) 2411 2334 [2340, 2361, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1012 : Request := ⟨⟨⟨690,962,212,9763⟩,10065769922560,23997864317⟩,4,3,1,385979,32⟩

theorem cover1012 : Cover (Triangular src1012) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1013 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,6,3,1,385979,32⟩

theorem cover1013 : Cover (Triangular src1013) 2411 2334 [2349, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1014 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,10,3,1,385979,32⟩

theorem cover1014 : Cover (Triangular src1014) 2411 2334 [2344, 2377, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1015 : Request := ⟨⟨⟨1750,2441,537,22261⟩,163381988556800,988269431527⟩,25,3,1,385979,32⟩

theorem cover1015 : Cover (Triangular src1015) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1016 : Request := ⟨⟨⟨3950,5510,1213,45124⟩,1877062482395136,25622281045803⟩,65,3,1,385979,32⟩

theorem cover1016 : Cover (Triangular src1016) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1017 : Request := ⟨⟨⟨4800,6696,1512,57109⟩,3433136573644800,56980856955989⟩,85,3,1,385979,32⟩

theorem cover1017 : Cover (Triangular src1017) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1018 : Request := ⟨⟨⟨5700,7951,1750,91474⟩,5637370734182400,111025751789870⟩,110,3,1,385979,32⟩

theorem cover1018 : Cover (Triangular src1018) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1019 : Request := ⟨⟨⟨8300,11579,2548,91474⟩,17399709518790656,499124969898998⟩,145,3,1,385979,32⟩

theorem cover1019 : Cover (Triangular src1019) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1020 : Request := ⟨⟨⟨560,781,169,6096⟩,5316921262080,10299257375⟩,0,3,1,385979,33⟩

theorem cover1020 : Cover (Triangular src1020) 2411 2334 [2345, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1021 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,1,3,1,385979,33⟩

theorem cover1021 : Cover (Triangular src1021) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1022 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,2,3,1,385979,33⟩

theorem cover1022 : Cover (Triangular src1022) 2411 2334 [2348, 2394, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1023 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,3,3,1,385979,33⟩

theorem cover1023 : Cover (Triangular src1023) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1024 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,4,3,1,385979,33⟩

theorem cover1024 : Cover (Triangular src1024) 2411 2334 [2346, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1025 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,6,3,1,385979,33⟩

theorem cover1025 : Cover (Triangular src1025) 2411 2334 [2351, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1026 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,10,3,1,385979,33⟩

theorem cover1026 : Cover (Triangular src1026) 2411 2334 [2349, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1027 : Request := ⟨⟨⟨1750,2441,537,19788⟩,163381988556800,988269431527⟩,25,3,1,385979,33⟩

theorem cover1027 : Cover (Triangular src1027) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1030 : Request := ⟨⟨⟨3950,5510,1244,40111⟩,1913299978158080,26129827888718⟩,65,3,1,385979,33⟩

theorem cover1030 : Cover (Triangular src1030) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1031 : Request := ⟨⟨⟨6900,9625,2118,115771⟩,9997036108906496,238335796784464⟩,145,3,1,385979,33⟩

theorem cover1031 : Cover (Triangular src1031) 2411 2334 [2336, 2345, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1032 : Request := ⟨⟨⟨10000,13950,3070,115771⟩,30428373265940480,1051468979452278⟩,190,3,1,385979,33⟩

theorem cover1032 : Cover (Triangular src1032) 2411 2334 [2342, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1033 : Request := ⟨⟨⟨470,655,144,6096⟩,3184589537280,5168862572⟩,0,3,1,385979,34⟩

theorem cover1033 : Cover (Triangular src1033) 2411 2334 [2349, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1034 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,1,3,1,385979,34⟩

theorem cover1034 : Cover (Triangular src1034) 2411 2334 [2349, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1035 : Request := ⟨⟨⟨690,962,208,6858⟩,9921631092736,23645774460⟩,2,3,1,385979,34⟩

theorem cover1035 : Cover (Triangular src1035) 2411 2334 [2350, 2403, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1036 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,3,3,1,385979,34⟩

theorem cover1036 : Cover (Triangular src1036) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1037 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,4,3,1,385979,34⟩

theorem cover1037 : Cover (Triangular src1037) 2411 2334 [2346, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1038 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,8,3,1,385979,34⟩

theorem cover1038 : Cover (Triangular src1038) 2411 2334 [2343, 2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1039 : Request := ⟨⟨⟨1450,2023,457,15636⟩,94890063298560,476245648464⟩,20,3,1,385979,34⟩

theorem cover1039 : Cover (Triangular src1039) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1040 : Request := ⟨⟨⟨2600,3627,819,25043⟩,546063062138880,4910333421859⟩,40,3,1,385979,34⟩

theorem cover1040 : Cover (Triangular src1040) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical23. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1043 : Request := ⟨⟨⟨5700,7951,1750,64247⟩,5637370734182400,111025751789870⟩,110,3,1,385979,34⟩

theorem cover1043 : Cover (Triangular src1043) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1044 : Request := ⟨⟨⟨6900,9625,2118,91474⟩,9997036108906496,238335796784464⟩,145,3,1,385979,34⟩

theorem cover1044 : Cover (Triangular src1044) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1045 : Request := ⟨⟨⟨10000,13950,3070,102908⟩,30428373265940480,1051468979452278⟩,190,3,1,385979,34⟩

theorem cover1045 : Cover (Triangular src1045) 2411 2334 [2336, 2345, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1046 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,0,3,1,385979,35⟩

theorem cover1046 : Cover (Triangular src1046) 2411 2334 [2351, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1047 : Request := ⟨⟨⟨560,781,176,5419⟩,5482316038144,10627925923⟩,1,3,1,385979,35⟩

theorem cover1047 : Cover (Triangular src1047) 2411 2334 [2342, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1048 : Request := ⟨⟨⟨560,781,176,6096⟩,5482316038144,10627925923⟩,2,3,1,385979,35⟩

theorem cover1048 : Cover (Triangular src1048) 2411 2334 [2341, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1049 : Request := ⟨⟨⟨690,962,208,6858⟩,9921631092736,23645774460⟩,3,3,1,385979,35⟩

theorem cover1049 : Cover (Triangular src1049) 2411 2334 [2343, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1050 : Request := ⟨⟨⟨690,962,217,6858⟩,10244384358400,24434817260⟩,4,3,1,385979,35⟩

theorem cover1050 : Cover (Triangular src1050) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1051 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,8,3,1,385979,35⟩

theorem cover1051 : Cover (Triangular src1051) 2411 2334 [2347, 2389, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1052 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,16,3,1,385979,35⟩

theorem cover1052 : Cover (Triangular src1052) 2411 2334 [2348, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1053 : Request := ⟨⟨⟨2100,2929,662,19788⟩,288013660979200,2090961110089⟩,32,3,1,385979,35⟩

theorem cover1053 : Cover (Triangular src1053) 2411 2334 [2336, 2344, 2367, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1056 : Request := ⟨⟨⟨3200,4464,1008,40111⟩,1017717693874176,11262426748352⟩,65,3,1,385979,35⟩

theorem cover1056 : Cover (Triangular src1056) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1057 : Request := ⟨⟨⟨6900,9625,2118,81311⟩,9997036108906496,238335796784464⟩,145,3,1,385979,35⟩

theorem cover1057 : Cover (Triangular src1057) 2411 2334 [2341, 2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1058 : Request := ⟨⟨⟨8300,11577,2615,115771⟩,17745461310914560,509018341309343⟩,190,3,1,385979,35⟩

theorem cover1058 : Cover (Triangular src1058) 2411 2334 [2335, 2340, 2354, 2392, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1059 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,3,1,385979,36⟩

theorem cover1059 : Cover (Triangular src1059) 2411 2334 [2344, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1060 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,1,3,1,385979,36⟩

theorem cover1060 : Cover (Triangular src1060) 2411 2334 [2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1061 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,2,3,1,385979,36⟩

theorem cover1061 : Cover (Triangular src1061) 2411 2334 [2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1062 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,3,3,1,385979,36⟩

theorem cover1062 : Cover (Triangular src1062) 2411 2334 [2345, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1063 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,6,3,1,385979,36⟩

theorem cover1063 : Cover (Triangular src1063) 2411 2334 [2352, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1064 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,8,3,1,385979,36⟩

theorem cover1064 : Cover (Triangular src1064) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1065 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,16,3,1,385979,36⟩

theorem cover1065 : Cover (Triangular src1065) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1066 : Request := ⟨⟨⟨2100,2929,645,25043⟩,282396798484480,2049139102608⟩,40,3,1,385979,36⟩

theorem cover1066 : Cover (Triangular src1066) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1069 : Request := ⟨⟨⟨4800,6695,1474,72277⟩,3367547627110400,55837558620681⟩,110,3,1,385979,36⟩

theorem cover1069 : Cover (Triangular src1069) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1070 : Request := ⟨⟨⟨6900,9625,2118,72277⟩,9997036108906496,238335796784464⟩,145,3,1,385979,36⟩

theorem cover1070 : Cover (Triangular src1070) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1071 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,3,1,385979,37⟩

theorem cover1071 : Cover (Triangular src1071) 2411 2334 [2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1072 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,1,3,1,385979,37⟩

theorem cover1072 : Cover (Triangular src1072) 2411 2334 [2351, 2410, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1073 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,2,3,1,385979,37⟩

theorem cover1073 : Cover (Triangular src1073) 2411 2334 [2344, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1074 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,3,3,1,385979,37⟩

theorem cover1074 : Cover (Triangular src1074) 2411 2334 [2344, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1075 : Request := ⟨⟨⟨560,781,172,7715⟩,5388141854720,10440670587⟩,4,3,1,385979,37⟩

theorem cover1075 : Cover (Triangular src1075) 2411 2334 [2343, 2374, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1076 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,6,3,1,385979,37⟩

theorem cover1076 : Cover (Triangular src1076) 2411 2334 [2353, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1077 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,10,3,1,385979,37⟩

theorem cover1077 : Cover (Triangular src1077) 2411 2334 [2341, 2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1078 : Request := ⟨⟨⟨1450,2022,457,15636⟩,94890063298560,475487789910⟩,25,3,1,385979,37⟩

theorem cover1078 : Cover (Triangular src1078) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1081 : Request := ⟨⟨⟨3950,5510,1213,45124⟩,1877062482395136,25622281045803⟩,85,3,1,385979,37⟩

theorem cover1081 : Cover (Triangular src1081) 2411 2334 [2344, 2375, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1082 : Request := ⟨⟨⟨8300,11577,2548,91474⟩,17399709518790656,498847383098023⟩,190,3,1,385979,37⟩

theorem cover1082 : Cover (Triangular src1082) 2411 2334 [2338, 2352, 2390, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1083 : Request := ⟨⟨⟨10000,13948,3070,130242⟩,30428373265940480,1050983571587703⟩,245,3,1,385979,37⟩

theorem cover1083 : Cover (Triangular src1083) 2411 2334 [2337, 2348, 2379, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical37. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1705 : Request := ⟨⟨⟨6900,9621,2174,130242⟩,10196763128627200,242895948111878⟩,245,7,1,900619,2⟩

theorem cover1705 : Cover (Triangular src1705) 2411 2334 [2336, 2344, 2366, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1706 : Request := ⟨⟨⟨275,383,84,5419⟩,640970915840,608607683⟩,0,7,1,900619,4⟩

theorem cover1706 : Cover (Triangular src1706) 2411 2334 [2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1707 : Request := ⟨⟨⟨325,453,98,6096⟩,1045036793856,1174588250⟩,1,7,1,900619,4⟩

theorem cover1707 : Cover (Triangular src1707) 2411 2334 [2372, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1708 : Request := ⟨⟨⟨325,453,98,6858⟩,1045036793856,1174588250⟩,2,7,1,900619,4⟩

theorem cover1708 : Cover (Triangular src1708) 2411 2334 [2373, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1709 : Request := ⟨⟨⟨325,453,98,8679⟩,1045036793856,1174588250⟩,4,7,1,900619,4⟩

theorem cover1709 : Cover (Triangular src1709) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1710 : Request := ⟨⟨⟨470,655,144,9763⟩,3184589537280,5168862572⟩,8,7,1,900619,4⟩

theorem cover1710 : Cover (Triangular src1710) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1711 : Request := ⟨⟨⟨825,1150,253,15636⟩,17161575202816,48873782027⟩,20,7,1,900619,4⟩

theorem cover1711 : Cover (Triangular src1711) 2411 2334 [2350, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1712 : Request := ⟨⟨⟨825,1150,253,31694⟩,17161575202816,48873782027⟩,32,7,1,900619,4⟩

theorem cover1712 : Cover (Triangular src1712) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1713 : Request := ⟨⟨⟨1450,2022,445,25043⟩,92998964346880,465769321795⟩,40,7,1,900619,4⟩

theorem cover1713 : Cover (Triangular src1713) 2411 2334 [2338, 2353, 2396, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1714 : Request := ⟨⟨⟨2600,3623,798,264035⟩,535425056505856,4795161706555⟩,145,7,1,900619,4⟩

theorem cover1714 : Cover (Triangular src1714) 2411 2334 [2338, 2352, 2391, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1715 : Request := ⟨⟨⟨3950,5507,1213,81311⟩,1877062482395136,25577387039299⟩,145,7,1,900619,4⟩

theorem cover1715 : Cover (Triangular src1715) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1716 : Request := ⟨⟨⟨6900,9621,2118,130242⟩,9997036108906496,238016971510476⟩,245,7,1,900619,4⟩

theorem cover1716 : Cover (Triangular src1716) 2411 2334 [2343, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1717 : Request := ⟨⟨⟨325,453,100,4817⟩,1061047500800,1193036697⟩,0,7,1,900619,9⟩

theorem cover1717 : Cover (Triangular src1717) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1718 : Request := ⟨⟨⟨325,453,98,5419⟩,1045036793856,1174588250⟩,1,7,1,900619,9⟩

theorem cover1718 : Cover (Triangular src1718) 2411 2334 [2349, 2407, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1719 : Request := ⟨⟨⟨325,453,98,6858⟩,1045036793856,1174588250⟩,3,7,1,900619,9⟩

theorem cover1719 : Cover (Triangular src1719) 2411 2334 [2348, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1720 : Request := ⟨⟨⟨470,655,148,8679⟩,3250957582336,5279398867⟩,8,7,1,900619,9⟩

theorem cover1720 : Cover (Triangular src1720) 2411 2334 [2344, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1721 : Request := ⟨⟨⟨825,1150,260,13899⟩,17518948515840,49918096074⟩,20,7,1,900619,9⟩

theorem cover1721 : Cover (Triangular src1721) 2411 2334 [2339, 2357, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1722 : Request := ⟨⟨⟨1000,1393,307,102908⟩,30557599170560,105228376929⟩,50,7,1,900619,9⟩

theorem cover1722 : Cover (Triangular src1722) 2411 2334 [2337, 2349, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1723 : Request := ⟨⟨⟨2100,2928,645,35655⟩,282396798484480,2046887686018⟩,65,7,1,900619,9⟩

theorem cover1723 : Cover (Triangular src1723) 2411 2334 [2351, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1724 : Request := ⟨⟨⟨3200,4459,1008,602179⟩,1017717693874176,11221829825062⟩,190,7,1,900619,9⟩

theorem cover1724 : Cover (Triangular src1724) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1725 : Request := ⟨⟨⟨5700,7948,1750,91474⟩,5637370734182400,110890906752819⟩,190,7,1,900619,9⟩

theorem cover1725 : Cover (Triangular src1725) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1726 : Request := ⟨⟨⟨3950,5504,1244,2474877⟩,1913299978158080,26038250013848⟩,245,7,1,900619,9⟩

theorem cover1726 : Cover (Triangular src1726) 2411 2334 [2335, 2341, 2358, 2405, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1727 : Request := ⟨⟨⟨325,453,100,4282⟩,1061047500800,1193036697⟩,0,7,1,900619,16⟩

theorem cover1727 : Cover (Triangular src1727) 2411 2334 [2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1728 : Request := ⟨⟨⟨325,453,98,4817⟩,1045036793856,1174588250⟩,1,7,1,900619,16⟩

theorem cover1728 : Cover (Triangular src1728) 2411 2334 [2350, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1729 : Request := ⟨⟨⟨325,453,98,5419⟩,1045036793856,1174588250⟩,2,7,1,900619,16⟩

theorem cover1729 : Cover (Triangular src1729) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1730 : Request := ⟨⟨⟨400,558,123,6096⟩,1971918995456,2734096379⟩,4,7,1,900619,16⟩

theorem cover1730 : Cover (Triangular src1730) 2411 2334 [2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1731 : Request := ⟨⟨⟨470,655,148,7715⟩,3250957582336,5279398867⟩,8,7,1,900619,16⟩

theorem cover1731 : Cover (Triangular src1731) 2411 2334 [2346, 2389, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1732 : Request := ⟨⟨⟨690,962,212,10983⟩,10065769922560,23997864317⟩,16,7,1,900619,16⟩

theorem cover1732 : Cover (Triangular src1732) 2411 2334 [2339, 2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1733 : Request := ⟨⟨⟨1200,1673,368,22261⟩,52718727069696,218387554859⟩,40,7,1,900619,16⟩

theorem cover1733 : Cover (Triangular src1733) 2411 2334 [2338, 2353, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1734 : Request := ⟨⟨⟨1750,2439,537,72277⟩,163381988556800,985665319192⟩,85,7,1,900619,16⟩

theorem cover1734 : Cover (Triangular src1734) 2411 2334 [2341, 2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1735 : Request := ⟨⟨⟨3950,5507,1244,64247⟩,1913299978158080,26084011577468⟩,145,7,1,900619,16⟩

theorem cover1735 : Cover (Triangular src1735) 2411 2334 [2337, 2348, 2378, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1736 : Request := ⟨⟨⟨3200,4459,1008,475797⟩,1017717693874176,11221829825062⟩,190,7,1,900619,16⟩

theorem cover1736 : Cover (Triangular src1736) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1737 : Request := ⟨⟨⟨6900,9621,2174,102908⟩,10196763128627200,242895948111878⟩,245,7,1,900619,16⟩

theorem cover1737 : Cover (Triangular src1737) 2411 2334 [2335, 2341, 2357, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1738 : Request := ⟨⟨⟨225,314,69,4282⟩,353440890880,276676118⟩,0,7,1,900619,26⟩

theorem cover1738 : Cover (Triangular src1738) 2411 2334 [2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1739 : Request := ⟨⟨⟨275,383,83,4282⟩,635228389376,603020643⟩,1,7,1,900619,26⟩

theorem cover1739 : Cover (Triangular src1739) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinPhysical34. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinPhysical
open MidJoinStockWindow

def src1556 : Request := ⟨⟨⟨556,772,170,4324⟩,5255817068544,9968090926⟩,10,5,2,643298,54⟩

theorem cover1556 : Cover (Triangular src1556) 2411 2334 [2340, 2362, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1557 : Request := ⟨⟨⟨325,453,100,7715⟩,1061047500800,1193036697⟩,0,6,1,771959,1⟩

theorem cover1557 : Cover (Triangular src1557) 2411 2334 [2358, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1558 : Request := ⟨⟨⟨325,453,100,8679⟩,1061047500800,1193036697⟩,1,6,1,771959,1⟩

theorem cover1558 : Cover (Triangular src1558) 2411 2334 [2347, 2397, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1559 : Request := ⟨⟨⟨400,558,120,9763⟩,1935519252480,2682384904⟩,2,6,1,771959,1⟩

theorem cover1559 : Cover (Triangular src1559) 2411 2334 [2364, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1560 : Request := ⟨⟨⟨470,655,141,10983⟩,3134317133824,5085275599⟩,4,6,1,771959,1⟩

theorem cover1560 : Cover (Triangular src1560) 2411 2334 [2350, 2406, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1561 : Request := ⟨⟨⟨560,781,172,13899⟩,5388141854720,10440670587⟩,8,6,1,771959,1⟩

theorem cover1561 : Cover (Triangular src1561) 2411 2334 [2354, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1562 : Request := ⟨⟨⟨690,962,212,17590⟩,10065769922560,23997864317⟩,13,6,1,771959,1⟩

theorem cover1562 : Cover (Triangular src1562) 2411 2334 [2345, 2381, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1563 : Request := ⟨⟨⟨1000,1395,307,22261⟩,30557599170560,105715278267⟩,20,6,1,771959,1⟩

theorem cover1563 : Cover (Triangular src1563) 2411 2334 [2350, 2400, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1564 : Request := ⟨⟨⟨1200,1673,368,25043⟩,52718727069696,218387554859⟩,25,6,1,771959,1⟩

theorem cover1564 : Cover (Triangular src1564) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1565 : Request := ⟨⟨⟨1750,2441,537,35655⟩,163381988556800,988269431527⟩,40,6,1,771959,1⟩

theorem cover1565 : Cover (Triangular src1565) 2411 2334 [2337, 2348, 2380, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1568 : Request := ⟨⟨⟨4800,6694,1474,115771⟩,3367547627110400,55810706074581⟩,145,6,1,771959,1⟩

theorem cover1568 : Cover (Triangular src1568) 2411 2334 [2347, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1569 : Request := ⟨⟨⟨8300,11575,2548,185441⟩,17399709518790656,498569901356632⟩,245,6,1,771959,1⟩

theorem cover1569 : Cover (Triangular src1569) 2411 2334 [2343, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1570 : Request := ⟨⟨⟨325,453,98,7715⟩,1045036793856,1174588250⟩,0,6,1,771959,2⟩

theorem cover1570 : Cover (Triangular src1570) 2411 2334 [2351, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1571 : Request := ⟨⟨⟨325,453,100,8679⟩,1061047500800,1193036697⟩,1,6,1,771959,2⟩

theorem cover1571 : Cover (Triangular src1571) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1572 : Request := ⟨⟨⟨400,558,123,9763⟩,1971918995456,2734096379⟩,3,6,1,771959,2⟩

theorem cover1572 : Cover (Triangular src1572) 2411 2334 [2345, 2386, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1573 : Request := ⟨⟨⟨470,655,144,12355⟩,3184589537280,5168862572⟩,6,6,1,771959,2⟩

theorem cover1573 : Cover (Triangular src1573) 2411 2334 [2347, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1574 : Request := ⟨⟨⟨560,781,176,15636⟩,5482316038144,10627925923⟩,10,6,1,771959,2⟩

theorem cover1574 : Cover (Triangular src1574) 2411 2334 [2342, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1575 : Request := ⟨⟨⟨825,1150,248,19788⟩,16903818182656,48121815022⟩,16,6,1,771959,2⟩

theorem cover1575 : Cover (Triangular src1575) 2411 2334 [2342, 2369, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1576 : Request := ⟨⟨⟨1200,1673,368,25043⟩,52718727069696,218387554859⟩,25,6,1,771959,2⟩

theorem cover1576 : Cover (Triangular src1576) 2411 2334 [2346, 2384, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1577 : Request := ⟨⟨⟨1200,1673,368,130242⟩,52718727069696,218387554859⟩,50,6,1,771959,2⟩

theorem cover1577 : Cover (Triangular src1577) 2411 2334 [2342, 2368, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1579 : Request := ⟨⟨⟨2100,2928,645,57109⟩,282396798484480,2046887686018⟩,65,6,1,771959,2⟩

theorem cover1579 : Cover (Triangular src1579) 2411 2334 [2337, 2349, 2383, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1581 : Request := ⟨⟨⟨4800,6694,1445,115771⟩,3317023033262080,54952917346103⟩,145,6,1,771959,2⟩

theorem cover1581 : Cover (Triangular src1581) 2411 2334 [2335, 2341, 2357, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1582 : Request := ⟨⟨⟨8300,11575,2548,185441⟩,17399709518790656,498569901356632⟩,245,6,1,771959,2⟩

theorem cover1582 : Cover (Triangular src1582) 2411 2334 [2351, 2401, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1583 : Request := ⟨⟨⟨325,453,98,7715⟩,1045036793856,1174588250⟩,0,6,1,771959,4⟩

theorem cover1583 : Cover (Triangular src1583) 2411 2334 [2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1584 : Request := ⟨⟨⟨325,453,98,8679⟩,1045036793856,1174588250⟩,1,6,1,771959,4⟩

theorem cover1584 : Cover (Triangular src1584) 2411 2334 [2356, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1585 : Request := ⟨⟨⟨325,453,100,9763⟩,1061047500800,1193036697⟩,2,6,1,771959,4⟩

theorem cover1585 : Cover (Triangular src1585) 2411 2334 [2352, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1586 : Request := ⟨⟨⟨400,558,123,10983⟩,1971918995456,2734096379⟩,4,6,1,771959,4⟩

theorem cover1586 : Cover (Triangular src1586) 2411 2334 [2360, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1587 : Request := ⟨⟨⟨470,655,144,12355⟩,3184589537280,5168862572⟩,6,6,1,771959,4⟩

theorem cover1587 : Cover (Triangular src1587) 2411 2334 [2363, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1588 : Request := ⟨⟨⟨690,962,212,13899⟩,10065769922560,23997864317⟩,10,6,1,771959,4⟩

theorem cover1588 : Cover (Triangular src1588) 2411 2334 [2350, 2402, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1589 : Request := ⟨⟨⟨1000,1395,307,17590⟩,30557599170560,105715278267⟩,16,6,1,771959,4⟩

theorem cover1589 : Cover (Triangular src1589) 2411 2334 [2337, 2349, 2385, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1590 : Request := ⟨⟨⟨1450,2022,445,35655⟩,92998964346880,465769321795⟩,40,6,1,771959,4⟩

theorem cover1590 : Cover (Triangular src1590) 2411 2334 [2336, 2345, 2370, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1592 : Request := ⟨⟨⟨1450,2021,445,208621⟩,92998964346880,465028319332⟩,65,6,1,771959,4⟩

theorem cover1592 : Cover (Triangular src1592) 2411 2334 [2336, 2345, 2371, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1593 : Request := ⟨⟨⟨3200,4463,982,64247⟩,997767489781760,11028049925768⟩,85,6,1,771959,4⟩

theorem cover1593 : Cover (Triangular src1593) 2411 2334 [2340, 2359, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1595 : Request := ⟨⟨⟨5700,7950,1750,102908⟩,5637370734182400,110980791054694⟩,145,6,1,771959,4⟩

theorem cover1595 : Cover (Triangular src1595) 2411 2334 [2335, 2340, 2354, 2393, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1596 : Request := ⟨⟨⟨325,453,98,6858⟩,1045036793856,1174588250⟩,0,6,1,771959,9⟩

theorem cover1596 : Cover (Triangular src1596) 2411 2334 [2365, 2411] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),
    by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinPhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical25. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src1125 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,2,3,1,385916,41⟩

theorem cover1125 : Cover (Triangular src1125) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1126 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,3,3,1,385916,41⟩

theorem cover1126 : Cover (Triangular src1126) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1127 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,4,3,1,385916,41⟩

theorem cover1127 : Cover (Triangular src1127) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1128 : Request := ⟨⟨⟨560,781,176,6858⟩,5482316038144,10627925923⟩,6,3,1,385916,41⟩

theorem cover1128 : Cover (Triangular src1128) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1129 : Request := ⟨⟨⟨690,962,217,8679⟩,10244384358400,24434817260⟩,10,3,1,385916,41⟩

theorem cover1129 : Cover (Triangular src1129) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1130 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,16,3,1,385916,41⟩

theorem cover1130 : Cover (Triangular src1130) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1131 : Request := ⟨⟨⟨1450,2022,457,17590⟩,94890063298560,475487789910⟩,32,3,1,385916,41⟩

theorem cover1131 : Cover (Triangular src1131) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1134 : Request := ⟨⟨⟨2600,3626,798,31694⟩,535425056505856,4807957255301⟩,65,3,1,385916,41⟩

theorem cover1134 : Cover (Triangular src1134) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1135 : Request := ⟨⟨⟨6900,9623,2174,81311⟩,10196763128627200,243058712908678⟩,190,3,1,385916,41⟩

theorem cover1135 : Cover (Triangular src1135) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1164 : Request := ⟨⟨⟨556,772,170,4563⟩,5255817068544,9968090926⟩,10,3,2,421543,52⟩

theorem cover1164 : Cover (Triangular src1164) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1165 : Request := ⟨⟨⟨556,772,170,5104⟩,5255817068544,9968090926⟩,10,3,2,424681,42⟩

theorem cover1165 : Cover (Triangular src1165) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1166 : Request := ⟨⟨⟨556,772,170,5157⟩,5255817068544,9968090926⟩,10,3,2,432280,41⟩

theorem cover1166 : Cover (Triangular src1166) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1167 : Request := ⟨⟨⟨556,772,170,5222⟩,5255817068544,9968090926⟩,10,3,2,432514,40⟩

theorem cover1167 : Cover (Triangular src1167) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1168 : Request := ⟨⟨⟨556,772,170,5289⟩,5255817068544,9968090926⟩,10,3,2,432742,39⟩

theorem cover1168 : Cover (Triangular src1168) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1169 : Request := ⟨⟨⟨556,772,170,5358⟩,5255817068544,9968090926⟩,10,3,2,432964,38⟩

theorem cover1169 : Cover (Triangular src1169) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1170 : Request := ⟨⟨⟨556,772,170,5428⟩,5255817068544,9968090926⟩,10,3,2,433181,37⟩

theorem cover1170 : Cover (Triangular src1170) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1171 : Request := ⟨⟨⟨556,772,170,5500⟩,5255817068544,9968090926⟩,10,3,2,433391,36⟩

theorem cover1171 : Cover (Triangular src1171) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1172 : Request := ⟨⟨⟨556,772,170,5573⟩,5255817068544,9968090926⟩,10,3,2,433595,35⟩

theorem cover1172 : Cover (Triangular src1172) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1173 : Request := ⟨⟨⟨556,772,170,5648⟩,5255817068544,9968090926⟩,10,3,2,433793,34⟩

theorem cover1173 : Cover (Triangular src1173) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1174 : Request := ⟨⟨⟨556,772,170,5725⟩,5255817068544,9968090926⟩,10,3,2,433986,33⟩

theorem cover1174 : Cover (Triangular src1174) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1175 : Request := ⟨⟨⟨556,772,170,5803⟩,5255817068544,9968090926⟩,10,3,2,434172,32⟩

theorem cover1175 : Cover (Triangular src1175) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1176 : Request := ⟨⟨⟨556,772,170,5882⟩,5255817068544,9968090926⟩,10,3,2,434353,31⟩

theorem cover1176 : Cover (Triangular src1176) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1177 : Request := ⟨⟨⟨556,772,170,5963⟩,5255817068544,9968090926⟩,10,3,2,434528,30⟩

theorem cover1177 : Cover (Triangular src1177) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1178 : Request := ⟨⟨⟨556,772,170,6045⟩,5255817068544,9968090926⟩,10,3,2,434696,29⟩

theorem cover1178 : Cover (Triangular src1178) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1179 : Request := ⟨⟨⟨556,772,170,6129⟩,5255817068544,9968090926⟩,10,3,2,434859,28⟩

theorem cover1179 : Cover (Triangular src1179) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1180 : Request := ⟨⟨⟨556,772,170,6214⟩,5255817068544,9968090926⟩,10,3,2,435016,27⟩

theorem cover1180 : Cover (Triangular src1180) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1181 : Request := ⟨⟨⟨556,772,170,6301⟩,5255817068544,9968090926⟩,10,3,2,435167,26⟩

theorem cover1181 : Cover (Triangular src1181) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1182 : Request := ⟨⟨⟨556,772,170,6389⟩,5255817068544,9968090926⟩,10,3,2,435312,25⟩

theorem cover1182 : Cover (Triangular src1182) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1183 : Request := ⟨⟨⟨556,772,170,6477⟩,5255817068544,9968090926⟩,10,3,2,435451,24⟩

theorem cover1183 : Cover (Triangular src1183) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1184 : Request := ⟨⟨⟨556,772,170,6567⟩,5255817068544,9968090926⟩,10,3,2,435585,23⟩

theorem cover1184 : Cover (Triangular src1184) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1185 : Request := ⟨⟨⟨556,772,170,6658⟩,5255817068544,9968090926⟩,10,3,2,435712,22⟩

theorem cover1185 : Cover (Triangular src1185) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1186 : Request := ⟨⟨⟨556,772,170,6751⟩,5255817068544,9968090926⟩,10,3,2,435833,21⟩

theorem cover1186 : Cover (Triangular src1186) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1187 : Request := ⟨⟨⟨556,772,170,6844⟩,5255817068544,9968090926⟩,10,3,2,435949,20⟩

theorem cover1187 : Cover (Triangular src1187) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1188 : Request := ⟨⟨⟨556,772,170,6939⟩,5255817068544,9968090926⟩,10,3,2,436058,19⟩

theorem cover1188 : Cover (Triangular src1188) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1189 : Request := ⟨⟨⟨556,772,170,7034⟩,5255817068544,9968090926⟩,10,3,2,436162,18⟩

theorem cover1189 : Cover (Triangular src1189) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinPhysical19_d8e2729836d5327e

-- merge9 module CP_EarlyJoinRescuePlans1
section Merged_CP_EarlyJoinRescuePlans1

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons14
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,18⟩
  bank i := ![bank204 25043, bank228 25043, bank227 28173, bank227 35655, bank246 45124, bank316 91474, bank372 208621, bank329 264035, bank355 857398, bank372 208621] i
  reserve i := ![0, 1, 2, 4, 10, 32, 85, 65, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 18

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank204 25043
    · exact Checkpoint.EarlyJoinRanks.rank228 25043
    · exact Checkpoint.EarlyJoinRanks.rank227 28173
    · exact Checkpoint.EarlyJoinRanks.rank227 35655
    · exact Checkpoint.EarlyJoinRanks.rank246 45124
    · exact Checkpoint.EarlyJoinRanks.rank316 91474
    · exact Checkpoint.EarlyJoinRanks.rank372 208621
    · exact Checkpoint.EarlyJoinRanks.rank329 264035
    · exact Checkpoint.EarlyJoinRanks.rank355 857398
    · exact Checkpoint.EarlyJoinRanks.rank372 208621
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover826⟩
    · exact ⟨_, cover827⟩
    · exact ⟨_, cover828⟩
    · exact ⟨_, cover829⟩
    · exact ⟨_, cover830⟩
    · exact ⟨_, cover833⟩
    · exact ⟨_, cover835⟩
    · exact ⟨_, cover834⟩
    · exact ⟨_, cover836⟩
    · exact ⟨_, cover835⟩

def price : EarlyPrice := ⟨3, 18, 9, 85/100, 70/100, ![6008022713052, 720461992440, 17854534152, 1983854964], 6072271229300059⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons14


namespace Lower6960.EarlyJoinRescueData.CubicSingletons15
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,19⟩
  bank i := ![bank204 22261, bank228 22261, bank227 25043, bank227 31694, bank237 40111, bank252 57109, bank303 72277, bank299 164837, bank360 146522, bank355 762132, bank342 422931] i
  reserve i := ![0, 1, 2, 4, 8, 16, 25, 40, 65, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 19

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank204 22261
    · exact Checkpoint.EarlyJoinRanks.rank228 22261
    · exact Checkpoint.EarlyJoinRanks.rank227 25043
    · exact Checkpoint.EarlyJoinRanks.rank227 31694
    · exact Checkpoint.EarlyJoinRanks.rank237 40111
    · exact Checkpoint.EarlyJoinRanks.rank252 57109
    · exact Checkpoint.EarlyJoinRanks.rank303 72277
    · exact Checkpoint.EarlyJoinRanks.rank299 164837
    · exact Checkpoint.EarlyJoinRanks.rank360 146522
    · exact Checkpoint.EarlyJoinRanks.rank355 762132
    · exact Checkpoint.EarlyJoinRanks.rank342 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover837⟩
    · exact ⟨_, cover838⟩
    · exact ⟨_, cover839⟩
    · exact ⟨_, cover840⟩
    · exact ⟨_, cover841⟩
    · exact ⟨_, cover842⟩
    · exact ⟨_, cover844⟩
    · exact ⟨_, cover846⟩
    · exact ⟨_, cover847⟩
    · exact ⟨_, cover849⟩
    · exact ⟨_, cover848⟩

def price : EarlyPrice := ⟨3, 19, 10, 85/100, 80/100, ![5637159638712, 649227317010, 15665926788, 1649059974], 5295921077546914⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons15


namespace Lower6960.EarlyJoinRescueData.CubicSingletons16
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,20⟩
  bank i := ![bank221 19788, bank221 22261, bank221 25043, bank227 28173, bank237 35655, bank253 50764, bank271 72277, bank299 146522, bank346 146522, bank355 677451, bank382 234698] i
  reserve i := ![0, 1, 2, 4, 8, 16, 25, 40, 65, 110, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 20

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 19788
    · exact Checkpoint.EarlyJoinRanks.rank221 22261
    · exact Checkpoint.EarlyJoinRanks.rank221 25043
    · exact Checkpoint.EarlyJoinRanks.rank227 28173
    · exact Checkpoint.EarlyJoinRanks.rank237 35655
    · exact Checkpoint.EarlyJoinRanks.rank253 50764
    · exact Checkpoint.EarlyJoinRanks.rank271 72277
    · exact Checkpoint.EarlyJoinRanks.rank299 146522
    · exact Checkpoint.EarlyJoinRanks.rank346 146522
    · exact Checkpoint.EarlyJoinRanks.rank355 677451
    · exact Checkpoint.EarlyJoinRanks.rank382 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover850⟩
    · exact ⟨_, cover851⟩
    · exact ⟨_, cover852⟩
    · exact ⟨_, cover853⟩
    · exact ⟨_, cover854⟩
    · exact ⟨_, cover855⟩
    · exact ⟨_, cover857⟩
    · exact ⟨_, cover859⟩
    · exact ⟨_, cover860⟩
    · exact ⟨_, cover861⟩
    · exact ⟨_, cover862⟩

def price : EarlyPrice := ⟨3, 20, 10, 85/100, 80/100, ![5274537965409, 586234056034, 23435435590, 2343564930], 4985745419974176⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons16


namespace Lower6960.EarlyJoinRescueData.CubicSingletons17
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,21⟩
  bank i := ![bank221 17590, bank221 19788, bank221 22261, bank228 22261, bank227 25043, bank237 31694, bank271 64247, bank346 130242, bank355 535271, bank382 208621, bank367 3000000] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 21

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 17590
    · exact Checkpoint.EarlyJoinRanks.rank221 19788
    · exact Checkpoint.EarlyJoinRanks.rank221 22261
    · exact Checkpoint.EarlyJoinRanks.rank228 22261
    · exact Checkpoint.EarlyJoinRanks.rank227 25043
    · exact Checkpoint.EarlyJoinRanks.rank237 31694
    · exact Checkpoint.EarlyJoinRanks.rank271 64247
    · exact Checkpoint.EarlyJoinRanks.rank346 130242
    · exact Checkpoint.EarlyJoinRanks.rank355 535271
    · exact Checkpoint.EarlyJoinRanks.rank382 208621
    · exact Checkpoint.EarlyJoinRanks.rank367 3000000
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover863⟩
    · exact ⟨_, cover864⟩
    · exact ⟨_, cover865⟩
    · exact ⟨_, cover866⟩
    · exact ⟨_, cover867⟩
    · exact ⟨_, cover868⟩
    · exact ⟨_, cover870⟩
    · exact ⟨_, cover872⟩
    · exact ⟨_, cover873⟩
    · exact ⟨_, cover874⟩
    · exact ⟨_, cover875⟩

def price : EarlyPrice := ⟨3, 21, 10, 80/100, 70/100, ![24525456000000, 2410017555312, 24607207520, 2343564930], 11530054708419846⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons17


namespace Lower6960.EarlyJoinRescueData.CubicSingletons18
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,22⟩
  bank i := ![bank203 17590, bank221 17590, bank221 19788, bank228 19788, bank228 22261, bank237 28173, bank271 57109, bank346 115771, bank355 475797, bank382 185441, bank367 2474877] i
  reserve i := ![0, 1, 2, 3, 4, 8, 25, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 22

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank203 17590
    · exact Checkpoint.EarlyJoinRanks.rank221 17590
    · exact Checkpoint.EarlyJoinRanks.rank221 19788
    · exact Checkpoint.EarlyJoinRanks.rank228 19788
    · exact Checkpoint.EarlyJoinRanks.rank228 22261
    · exact Checkpoint.EarlyJoinRanks.rank237 28173
    · exact Checkpoint.EarlyJoinRanks.rank271 57109
    · exact Checkpoint.EarlyJoinRanks.rank346 115771
    · exact Checkpoint.EarlyJoinRanks.rank355 475797
    · exact Checkpoint.EarlyJoinRanks.rank382 185441
    · exact Checkpoint.EarlyJoinRanks.rank367 2474877
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover876⟩
    · exact ⟨_, cover877⟩
    · exact ⟨_, cover878⟩
    · exact ⟨_, cover879⟩
    · exact ⟨_, cover880⟩
    · exact ⟨_, cover881⟩
    · exact ⟨_, cover883⟩
    · exact ⟨_, cover885⟩
    · exact ⟨_, cover886⟩
    · exact ⟨_, cover887⟩
    · exact ⟨_, cover888⟩

def price : EarlyPrice := ⟨3, 22, 10, 80/100, 80/100, ![21195947948265, 2004695633106, 25778979450, 2343564930], 9529049940967295⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons18


namespace Lower6960.EarlyJoinRescueData.CubicSingletons19
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,23⟩
  bank i := ![bank222 13899, bank222 15636, bank221 17590, bank228 19788, bank237 25043, bank253 45124, bank329 81311, bank329 130242, bank383 164837, bank355 375939, bank367 1955459] i
  reserve i := ![0, 1, 2, 4, 8, 20, 50, 65, 110, 110, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 23

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank222 15636
    · exact Checkpoint.EarlyJoinRanks.rank221 17590
    · exact Checkpoint.EarlyJoinRanks.rank228 19788
    · exact Checkpoint.EarlyJoinRanks.rank237 25043
    · exact Checkpoint.EarlyJoinRanks.rank253 45124
    · exact Checkpoint.EarlyJoinRanks.rank329 81311
    · exact Checkpoint.EarlyJoinRanks.rank329 130242
    · exact Checkpoint.EarlyJoinRanks.rank383 164837
    · exact Checkpoint.EarlyJoinRanks.rank355 375939
    · exact Checkpoint.EarlyJoinRanks.rank367 1955459
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover889⟩
    · exact ⟨_, cover890⟩
    · exact ⟨_, cover891⟩
    · exact ⟨_, cover892⟩
    · exact ⟨_, cover893⟩
    · exact ⟨_, cover894⟩
    · exact ⟨_, cover899⟩
    · exact ⟨_, cover900⟩
    · exact ⟨_, cover902⟩
    · exact ⟨_, cover901⟩
    · exact ⟨_, cover903⟩

def price : EarlyPrice := ⟨3, 23, 10, 75/100, 70/100, ![17508665600283, 1603815574884, 27487972590, 2390280510], 7645121290377554⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons19

end Merged_CP_EarlyJoinRescuePlans1

-- merge9 module CP_EarlyJoinCases0
section Merged_CP_EarlyJoinCases0

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5220,179,6211,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons0.plan Lower6960.EarlyJoinRescueData.CubicSingletons0.plan Lower6960.EarlyJoinRescueData.CubicSingletons0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 4 4 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons0.plan, Lower6960.EarlyJoinMainCases.CubicSingletons0.price, Lower6960.EarlyJoinMainCases.CubicSingletons0.valid, Lower6960.EarlyJoinMainCases.CubicSingletons0.priced, Lower6960.EarlyJoinMainCases.CubicSingletons0.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons0.plan, Lower6960.EarlyJoinRescueData.CubicSingletons0.price, Lower6960.EarlyJoinRescueData.CubicSingletons0.sources, Lower6960.EarlyJoinRescueData.CubicSingletons0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 217246555493171307 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons0

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,5186,232,5707,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons1.plan Lower6960.EarlyJoinRescueData.CubicSingletons1.plan Lower6960.EarlyJoinRescueData.CubicSingletons1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 5 5 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons1.plan, Lower6960.EarlyJoinMainCases.CubicSingletons1.price, Lower6960.EarlyJoinMainCases.CubicSingletons1.valid, Lower6960.EarlyJoinMainCases.CubicSingletons1.priced, Lower6960.EarlyJoinMainCases.CubicSingletons1.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons1.plan, Lower6960.EarlyJoinRescueData.CubicSingletons1.price, Lower6960.EarlyJoinRescueData.CubicSingletons1.sources, Lower6960.EarlyJoinRescueData.CubicSingletons1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 218816649448918272 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons1

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons10
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4895,132,3860,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons10.plan Lower6960.EarlyJoinRescueData.CubicSingletons10.plan Lower6960.EarlyJoinRescueData.CubicSingletons10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 14 14 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons10.plan, Lower6960.EarlyJoinMainCases.CubicSingletons10.price, Lower6960.EarlyJoinMainCases.CubicSingletons10.valid, Lower6960.EarlyJoinMainCases.CubicSingletons10.priced, Lower6960.EarlyJoinMainCases.CubicSingletons10.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons10.plan, Lower6960.EarlyJoinRescueData.CubicSingletons10.price, Lower6960.EarlyJoinRescueData.CubicSingletons10.sources, Lower6960.EarlyJoinRescueData.CubicSingletons10.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224193095564930656 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons10

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons11
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4863,132,3605,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons11.plan Lower6960.EarlyJoinRescueData.CubicSingletons11.plan Lower6960.EarlyJoinRescueData.CubicSingletons11.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 15 15 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons11.plan, Lower6960.EarlyJoinMainCases.CubicSingletons11.price, Lower6960.EarlyJoinMainCases.CubicSingletons11.valid, Lower6960.EarlyJoinMainCases.CubicSingletons11.priced, Lower6960.EarlyJoinMainCases.CubicSingletons11.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons11.plan, Lower6960.EarlyJoinRescueData.CubicSingletons11.price, Lower6960.EarlyJoinRescueData.CubicSingletons11.sources, Lower6960.EarlyJoinRescueData.CubicSingletons11.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 223341574599807088 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons11

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons12
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4831,124,3444,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons12.plan Lower6960.EarlyJoinRescueData.CubicSingletons12.plan Lower6960.EarlyJoinRescueData.CubicSingletons12.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 16 16 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons12.plan, Lower6960.EarlyJoinMainCases.CubicSingletons12.price, Lower6960.EarlyJoinMainCases.CubicSingletons12.valid, Lower6960.EarlyJoinMainCases.CubicSingletons12.priced, Lower6960.EarlyJoinMainCases.CubicSingletons12.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons12.plan, Lower6960.EarlyJoinRescueData.CubicSingletons12.price, Lower6960.EarlyJoinRescueData.CubicSingletons12.sources, Lower6960.EarlyJoinRescueData.CubicSingletons12.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 222921342459120737 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons12

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons13
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4799,132,3146,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons13.plan Lower6960.EarlyJoinRescueData.CubicSingletons13.plan Lower6960.EarlyJoinRescueData.CubicSingletons13.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 17 17 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons13.plan, Lower6960.EarlyJoinMainCases.CubicSingletons13.price, Lower6960.EarlyJoinMainCases.CubicSingletons13.valid, Lower6960.EarlyJoinMainCases.CubicSingletons13.priced, Lower6960.EarlyJoinMainCases.CubicSingletons13.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons13.plan, Lower6960.EarlyJoinRescueData.CubicSingletons13.price, Lower6960.EarlyJoinRescueData.CubicSingletons13.sources, Lower6960.EarlyJoinRescueData.CubicSingletons13.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 221477409469418843 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons13

namespace Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons14
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4925,124,2959,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinMainCases.CubicSingletons14.plan Lower6960.EarlyJoinRescueData.CubicSingletons14.plan Lower6960.EarlyJoinRescueData.CubicSingletons14.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 18 18 385979 :=
  ⟨Lower6960.EarlyJoinMainCases.CubicSingletons14.plan, Lower6960.EarlyJoinMainCases.CubicSingletons14.price, Lower6960.EarlyJoinMainCases.CubicSingletons14.valid, Lower6960.EarlyJoinMainCases.CubicSingletons14.priced, Lower6960.EarlyJoinMainCases.CubicSingletons14.sources,
   Lower6960.EarlyJoinRescueData.CubicSingletons14.plan, Lower6960.EarlyJoinRescueData.CubicSingletons14.price, Lower6960.EarlyJoinRescueData.CubicSingletons14.sources, Lower6960.EarlyJoinRescueData.CubicSingletons14.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 220596687258116326 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinPrefix.NearSavedCubicSingletons14

end Merged_CP_EarlyJoinCases0

-- merge9 module CP_Batch_EarlyJoinMainPlans2_b11ed4821a3e15af
section Merged_CP_Batch_EarlyJoinMainPlans2_b11ed4821a3e15af

/- Transported from Checkpoint.EarlyJoinMainPlans2. -/
section PackedOriginalSource












set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.CubicSingletons16
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 10, 16, 21, 17, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank30 1953, bank40 2218, bank49 2815, bank58 2557, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank126 26574, bank153 6368, bank199 9241, bank212 10770, bank180 62680, bank170 227095] i
  head := src1405
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15261, 163651, 760176, 3569604],
    ![25417/2, 502623/4, 570587, 10015297/4],
    ![54680/9, 60830, 570587, 10015297/4],
    ![29433/8, 589767/16, 890014/3, 11853262/9],
    ![63824/25, 635113/25, 408177/2, 3814209/4],
    ![72196/49, 718857/49, 3240709/25, 14303882/25],
    ![40539/50, 859041/100, 188605/2, 7924225/16],
    ![95180/121, 886120/121, 3986092/49, 16490093/49],
    ![95180/121, 886120/121, 1336459/18, 16490093/49],
    ![63754/121, 3013886/441, 543881/8, 16490093/49],
    ![63754/121, 3013886/441, 543881/8, 20978597/72],
    ![63754/121, 727796/121, 252225/4, 3043928/15],
    ![1355575/3362, 727796/121, 252225/4, 3043928/15],
    ![1355575/3362, 8818744/1681, 2448496/49, 3043928/15],
    ![1355575/3362, 6430930/1323, 10525499/242, 119190418/675],
    ![1355575/3362, 25772341/5476, 115758405/2704, 119190418/675],
    ![25627/74, 25772341/5476, 115758405/2704, 119190418/675],
    ![920087/2738, 25772341/5476, 115758405/2704, 119190418/675]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 20 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6449, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1405⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_30_1953
    · exact Checkpoint.EarlyJoinFreeRows.free_6_40_2218
    · exact Checkpoint.EarlyJoinFreeRows.free_9_49_2815
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_153_6368
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [326166011, 324504981, 324962073, 325053453, 324364184, 324320725, 325971420, 149887715, 149848535, 149998889, 149969457, 71363635, 67763067, 85519325, 96077909, 96049701, 149422269, 232363520], [1056756, 1065256, 1062917, 1062449, 1065976, 1066199, 1057752, 2569454, 2570106, 2567605, 2568095, 5619283, 5928894, 4655528, 4121322, 4122513, 2577195, 1593642],
  ![123343203686400, 1608785285320, 209127168000, 4904436250], 176856814812274559⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons16


namespace Lower6960.EarlyJoinMainCases.CubicSingletons17
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank149 6281, bank199 9241, bank212 10770, bank180 62680, bank170 227095] i
  head := src1406
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 163103, 758640, 3591228],
    ![25417/2, 124888, 567101, 4943199/2],
    ![54680/9, 544150/9, 567101, 4943199/2],
    ![29433/8, 293099/8, 2653940/9, 3900236/3],
    ![63052/25, 628756/25, 205504, 976144],
    ![5710/3, 111445/6, 189363, 6560163/8],
    ![18775/16, 189915/16, 396682/3, 15335694/25],
    ![89110/121, 882140/121, 3998464/49, 17538330/49],
    ![89110/121, 882140/121, 3998464/49, 17538330/49],
    ![63754/121, 428492/63, 543881/8, 17538330/49],
    ![63754/121, 428492/63, 543881/8, 3292283/12],
    ![63754/121, 722484/121, 252225/4, 1001584/5],
    ![1355575/3362, 722484/121, 252225/4, 1001584/5],
    ![1355575/3362, 267953/50, 4814899/98, 1001584/5],
    ![1355575/3362, 6388600/1323, 10525499/242, 85396081/484],
    ![1355575/3362, 12802797/2738, 4423755/104, 85396081/484],
    ![25627/74, 12802797/2738, 4423755/104, 85396081/484],
    ![920087/2738, 12802797/2738, 4423755/104, 85396081/484]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 21 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6366, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1406⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [324034594, 323819061, 322550678, 322929581, 322940475, 322263040, 322342300, 146144852, 146034675, 144604037, 143594103, 71257922, 67523490, 84871996, 95685823, 95595376, 148967944, 232016961], [1067663, 1068766, 1075256, 1073317, 1073262, 1076728, 1076323, 2635943, 2638360, 2669735, 2691883, 5627687, 5950611, 4693977, 4137875, 4141694, 2584751, 1596492],
  ![123159243238020, 1609159491744, 208815264900, 4927254500], 175589475473981138⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons17


namespace Lower6960.EarlyJoinMainCases.CubicSingletons18
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 16, 23, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank65 3612, bank95 3103, bank92 5432, bank137 3540, bank126 26574, bank149 6281, bank199 9241, bank180 62680, bank212 10770, bank170 227095] i
  head := src1407
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15294, 162728, 756735, 3491428],
    ![25417/2, 496555/4, 563699, 9760605/4],
    ![54680/9, 540910/9, 563699, 9760605/4],
    ![29433/8, 582715/16, 2638226/9, 3850610/3],
    ![63052/25, 125006/5, 205504, 976144],
    ![5710/3, 55385/3, 1505751/8, 12953385/16],
    ![18775/16, 755205/64, 396682/3, 3028113/5],
    ![89110/121, 876875/121, 3974650/49, 17315175/49],
    ![89110/121, 876875/121, 3974650/49, 17315175/49],
    ![89110/121, 876875/121, 673351/9, 6500785/24],
    ![21715/32, 876875/121, 145985/2, 6500785/24],
    ![21715/32, 717300/121, 252225/4, 197768],
    ![1355575/3362, 717300/121, 252225/4, 197768],
    ![1355575/3362, 425987/80, 9568967/196, 197768],
    ![1355575/3362, 6347290/1323, 10525499/242, 85396081/484],
    ![25627/74, 6347290/1323, 10525499/242, 85396081/484],
    ![25627/74, 18585/4, 114294705/2704, 236913075/1352],
    ![920087/2738, 18585/4, 114294705/2704, 236913075/1352]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 22 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6285, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1407⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [322729996, 321350307, 321600264, 322182507, 321551057, 321074936, 321472927, 161704338, 161777745, 103682379, 78611255, 75186064, 67289685, 84235857, 97247799, 97825452, 148524566, 231678753], [1074339, 1081399, 1080120, 1077140, 1080372, 1082808, 1080771, 2372933, 2371712, 3800286, 5083205, 5319824, 5971805, 4731761, 4071933, 4047547, 2592125, 1599273],
  ![122979715667460, 1609525027092, 208510877700, 4844262710], 174779705778311773⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 11, 14, 14, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons18


namespace Lower6960.EarlyJoinMainCases.CubicSingletons19
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 40, 65, 76, 76, 76] i
  bank i := ![bank5 1462, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank35 2061, bank44 2409, bank54 2755, bank65 3612, bank84 5564, bank95 3103, bank137 3540, bank126 26574, bank149 6281, bank199 9241, bank180 62680, bank212 10770, bank170 227095] i
  head := src1408
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15218, 162617, 755886, 3565308],
    ![25417/2, 246779/2, 560297, 2411809],
    ![54680/9, 537670/9, 560297, 2411809],
    ![29433/8, 36202, 2622512/9, 3800984/3],
    ![63052/25, 621304/25, 205504, 976144],
    ![5710/3, 110095/6, 748299/4, 3196611/4],
    ![18775/16, 375375/32, 396682/3, 14945436/25],
    ![89110/121, 871610/121, 3950836/49, 17092020/49],
    ![89110/121, 871610/121, 3950836/49, 17092020/49],
    ![63754/121, 2971256/441, 543881/8, 17092020/49],
    ![63754/121, 2971256/441, 543881/8, 9628609/36],
    ![63754/121, 712116/121, 252225/4, 783225/4],
    ![1355575/3362, 712116/121, 252225/4, 783225/4],
    ![1355575/3362, 1058123/200, 2377034/49, 783225/4],
    ![1355575/3362, 6305980/1323, 10525499/242, 85396081/484],
    ![25627/74, 6305980/1323, 10525499/242, 85396081/484],
    ![25627/74, 6320034/1369, 28392945/676, 58464945/338],
    ![920087/2738, 6320034/1369, 28392945/676, 58464945/338]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 23 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6204, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1408⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_5_1462
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_40_149_6281
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_180_62680
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [320808526, 318844981, 318799168, 319158437, 320259467, 319677881, 319549375, 147094230, 147166767, 147105875, 147389078, 71051590, 67055881, 83599718, 97116219, 97457600, 148081189, 231340544], [1084171, 1094219, 1094454, 1092615, 1086981, 1089957, 1090615, 2615912, 2614706, 2615719, 2611009, 5644091, 5992999, 4769545, 4077488, 4063076, 2599498, 1602055],
  ![122800187566080, 1609890028336, 208206489600, 4863593580], 173624127141911124⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 16, 13, 11, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons19


namespace Lower6960.EarlyJoinMainCases.CubicSingletons2
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank144 4704, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1391
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 169818, 790364, 4145142],
    ![12303, 138284, 625120, 3124576],
    ![53398/9, 599344/9, 619520, 3097600],
    ![29433/8, 160847/4, 2911960/9, 14145248/9],
    ![16211/9, 41279/2, 846559/4, 1078883],
    ![24292/27, 916018/81, 1040561/9, 5750836/9],
    ![73478/121, 1189424/121, 5368880/49, 5750836/9],
    ![73478/121, 1189424/121, 5368880/49, 4775368/9],
    ![73478/121, 977536/121, 4382032/49, 19517056/49],
    ![63754/121, 65936/9, 543881/8, 19517056/49],
    ![63754/121, 65936/9, 543881/8, 44682976/121],
    ![61324/121, 65936/9, 543881/8, 44682976/121],
    ![61324/121, 782402/121, 13525856/225, 57196672/225],
    ![61324/121, 782402/121, 1249904/21, 27151488/121],
    ![61324/121, 9634056/1681, 43366416/841, 27151488/121],
    ![667406/1681, 9634056/1681, 43366416/841, 27151488/121],
    ![667406/1681, 1007152/189, 31708288/675, 10627600/49],
    ![667406/1681, 7054250/1369, 126978544/2809, 7612081/36],
    ![954471/2738, 7054250/1369, 126978544/2809, 7612081/36],
    ![462882/1369, 7054250/1369, 126978544/2809, 7612081/36],
    ![459151/1369, 7054250/1369, 126978544/2809, 7612081/36]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 6 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7696, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1391⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [348553724, 347815214, 348197040, 348082630, 347231566, 346510877, 347483542, 346787961, 166902763, 166983885, 167637295, 167617990, 115999940, 74774265, 67242944, 91630721, 106576509, 106547194, 127364696, 174395108, 235638249], [991499, 993524, 992477, 992791, 995124, 997099, 994433, 996340, 2286479, 2285130, 2274263, 2274584, 3376256, 5348272, 5976042, 4334295, 3697883, 3698901, 3058477, 2179870, 1566710],
  ![125081495334180, 1605247166856, 212074424100, 4419759960], 192081318078907126⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 9, 14, 16, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons2


namespace Lower6960.EarlyJoinMainCases.CubicSingletons20
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 17, 21, 41, 40, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank29 1976, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank129 24535, bank151 6174, bank212 10770, bank186 46700, bank175 125592, bank169 292467] i
  head := src1409
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15511, 162079, 750488, 3444900],
    ![25417/2, 245299/2, 556937, 2411809],
    ![54680/9, 534470/9, 556937, 2411809],
    ![29433/8, 35987, 2606992/9, 11255912/9],
    ![63052/25, 617624/25, 205504, 976144],
    ![17323/9, 329477/18, 185266, 3121709/4],
    ![18775/16, 373175/32, 396682/3, 14752716/25],
    ![89110/121, 866410/121, 3927316/49, 16871620/49],
    ![89110/121, 866410/121, 1336459/18, 16871620/49],
    ![63754/121, 2957336/441, 543881/8, 16871620/49],
    ![63754/121, 2957336/441, 543881/8, 4980343/18],
    ![63754/121, 706996/121, 252225/4, 783225/4],
    ![33263/82, 706996/121, 252225/4, 783225/4],
    ![33263/82, 525727/100, 2362797/49, 194481],
    ![33263/82, 6279854/1369, 28214445/676, 28998225/169],
    ![481425/1369, 6279854/1369, 28214445/676, 28998225/169],
    ![929061/2738, 6279854/1369, 28214445/676, 28998225/169],
    ![459151/1369, 6279854/1369, 28214445/676, 28998225/169]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 25, 25, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 24 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 6124, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1409⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_29_1976
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_17_98_3253
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_40_151_6174
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [320143882, 319861335, 320154543, 319392088, 317845377, 319089361, 318341639, 146815879, 146915063, 146867026, 146923616, 69875364, 69805957, 96925597, 96937676, 113163740, 168238037, 230660451], [1087572, 1089018, 1087518, 1091420, 1099334, 1092969, 1096795, 2621227, 2619052, 2620105, 2618864, 5737600, 5743711, 4085536, 4085026, 3469150, 2264272, 1607648],
  ![122439180599820, 1610624948364, 207594405900, 4860445520], 172605521390087188⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 16, 11, 11, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons20

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinMainPlans4. -/
section PackedOriginalSource












set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.CubicSingletons27
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank115 3521, bank168 4492, bank130 22726, bank161 6246, bank212 10770, bank186 46700, bank175 125592, bank169 292467] i
  head := src1416
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15525, 161062, 744355, 3359197],
    ![25417/2, 235605/2, 534929, 2411809],
    ![54680/9, 171170/3, 534929, 2384200],
    ![29433/8, 138315/4, 835112/3, 10292800/9],
    ![64334/25, 23618, 204050, 3705625/4],
    ![17323/9, 316115/18, 711327/4, 713650],
    ![18775/16, 358765/32, 3242948/25, 539616],
    ![89110/121, 832350/121, 3773260/49, 2204000/7],
    ![89110/121, 832350/121, 1336459/18, 2204000/7],
    ![63754/121, 2866160/441, 3242504/49, 2204000/7],
    ![63754/121, 118340/21, 398158/7, 201200],
    ![63754/121, 118340/21, 398158/7, 3593600/21],
    ![33463/82, 118340/21, 398158/7, 3593600/21],
    ![33463/82, 8212080/1681, 2307278/49, 3593600/21],
    ![33463/82, 6016675/1369, 6865875/169, 140728000/867],
    ![481425/1369, 6016675/1369, 6865875/169, 140728000/867],
    ![929061/2738, 6016675/1369, 6865875/169, 140728000/867],
    ![459151/1369, 6016675/1369, 6865875/169, 140728000/867]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 0, 0, 1, 8, 0, 0, 0, 7, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 0, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 31 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5600, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1416⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_16_74_3583
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_175_125592
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [310439674, 310156179, 310344758, 309746105, 309388479, 309969212, 308245210, 133093846, 133435236, 133260852, 103399239, 64222020, 61388972, 92617221, 92600980, 111031703, 166106000, 229029350], [1137231, 1138682, 1137717, 1140780, 1142610, 1139638, 1148460, 2922163, 2914676, 2918500, 3812239, 6265777, 6560914, 4284535, 4285354, 3543182, 2299730, 1621062],
  ![121573359567000, 1612386708880, 206126415000, 5098163490], 167099948394005872⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 11, 17, 18, 12, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons27


namespace Lower6960.EarlyJoinMainCases.CubicSingletons28
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 20, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank77 5503, bank82 2965, bank75 5459, bank104 3359, bank137 3540, bank144 4704, bank129 24535, bank161 6246, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1417
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15088, 161831, 749096, 3619466],
    ![25417/2, 117155, 531989, 2411809],
    ![54680/9, 510710/9, 531989, 4708795/2],
    ![29433/8, 275125/8, 2491756/9, 10164140/9],
    ![16211/9, 53435/3, 1460273/8, 6201895/8],
    ![24292/27, 801220/81, 1820119/18, 8934121/16],
    ![73478/121, 1072460/121, 4846874/49, 8934121/16],
    ![73478/121, 1072460/121, 282257/3, 1540081/4],
    ![73478/121, 821790/121, 3699364/49, 2020030/7],
    ![78398/147, 2888054/441, 1051073/16, 2020030/7],
    ![78398/147, 2888054/441, 1051073/16, 2020030/7],
    ![3719/7, 45681/7, 2058043/32, 2020030/7],
    ![3719/7, 2292300/361, 3090280/49, 11282881/49],
    ![3719/7, 668980/121, 2942490/49, 783225/4],
    ![3719/7, 32473/6, 6256320/121, 22127616/121],
    ![33263/82, 32473/6, 6256320/121, 22127616/121],
    ![33263/82, 8162520/1681, 4587011/98, 1233585/7],
    ![33263/82, 11963035/2738, 6865875/169, 138968900/867],
    ![954471/2738, 11963035/2738, 6865875/169, 138968900/867],
    ![462882/1369, 11963035/2738, 6865875/169, 138968900/867],
    ![459151/1369, 11963035/2738, 6865875/169, 138968900/867]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 6, 6, 0, 0, 8, 7, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 32 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5530, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1417⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_77_5503
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_20_75_5459
    · exact Checkpoint.EarlyJoinFreeRows.free_18_104_3359
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_129_24535
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [308205222, 307788017, 308007106, 308049519, 308217248, 307803044, 311505554, 311291929, 155763541, 156718848, 156417023, 156572094, 156999023, 105414303, 71746476, 77178426, 91864131, 91934712, 118615190, 165645602, 228945013], [1148665, 1150800, 1149679, 1149462, 1148603, 1150723, 1131776, 1132870, 2471734, 2455846, 2460866, 2458287, 2451187, 3738240, 5588848, 5182188, 4322521, 4318961, 3303129, 2307387, 1621756],
  ![121528591800660, 1612478135252, 206050511700, 5142380320], 166780919224110372⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 10, 15, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons28


namespace Lower6960.EarlyJoinMainCases.CubicSingletons29
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 20, 17, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank58 2557, bank81 5502, bank82 2965, bank75 5459, bank99 3235, bank127 3592, bank144 4704, bank126 26574, bank161 6246, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1418
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15089, 161731, 748531, 3615157],
    ![25417/2, 116526, 529133, 2411809],
    ![54680/9, 169330/3, 529133, 4650893/2],
    ![29433/8, 273663/8, 275396, 10039156/9],
    ![16211/9, 159506/9, 1452963/8, 6125633/8],
    ![24292/27, 88624/9, 201325/2, 8934121/16],
    ![73478/121, 1068788/121, 4830486/49, 8934121/16],
    ![73478/121, 1068788/121, 842249/9, 1540081/4],
    ![73478/121, 817030/121, 3678148/49, 13966334/49],
    ![235552/441, 2876408/441, 1053633/16, 13966334/49],
    ![235552/441, 2876408/441, 1053633/16, 13966334/49],
    ![3719/7, 136499/21, 2058043/32, 13966334/49],
    ![3719/7, 136499/21, 2058043/32, 8834785/36],
    ![3719/7, 658258/121, 2866714/49, 9809752/49],
    ![3719/7, 806759/150, 6256320/121, 22127616/121],
    ![1355575/3362, 806759/150, 6256320/121, 22127616/121],
    ![1355575/3362, 8114376/1681, 4560253/98, 8528913/49],
    ![1355575/3362, 11894729/2738, 6865875/169, 12888100/81],
    ![954471/2738, 11894729/2738, 6865875/169, 12888100/81],
    ![462882/1369, 11894729/2738, 6865875/169, 12888100/81],
    ![459151/1369, 11894729/2738, 6865875/169, 12888100/81]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 33 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5462, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1418⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_20_81_5502
    · exact Checkpoint.EarlyJoinFreeRows.free_14_82_2965
    · exact Checkpoint.EarlyJoinFreeRows.free_20_75_5459
    · exact Checkpoint.EarlyJoinFreeRows.free_17_99_3235
    · exact Checkpoint.EarlyJoinFreeRows.free_21_127_3592
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_161_6246
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [307028450, 305521052, 305348989, 305899360, 304640487, 306295994, 308929757, 308309384, 154553315, 155235980, 154986133, 155349518, 155188396, 107939685, 66625567, 77178426, 91132091, 91004130, 118510061, 165540474, 228863086], [1154687, 1162400, 1163281, 1160464, 1166906, 1158435, 1144957, 1148132, 2491861, 2480508, 2484663, 2478620, 2481299, 3650549, 6032005, 5182188, 4359446, 4365900, 3306068, 2309135, 1622429],
  ![121485103310520, 1612566328844, 205976777400, 5193987050], 166199992996235052⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 10, 16, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons29


namespace Lower6960.EarlyJoinMainCases.CubicSingletons3
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank144 4704, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1392
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 169536, 788860, 4130948],
    ![12303, 137438, 621313, 3086412],
    ![53398/9, 595678/9, 619520, 3086412],
    ![29433/8, 319673/8, 2893724/9, 4657492/3],
    ![16211/9, 184651/9, 1683013/8, 8525643/8],
    ![24292/27, 911036/81, 2069795/18, 3787063/6],
    ![73478/121, 9788, 5346226/49, 3787063/6],
    ![73478/121, 9788, 5346226/49, 1572347/3],
    ![73478/121, 970862/121, 4352422/49, 2754096/7],
    ![63754/121, 3214508/441, 543881/8, 2754096/7],
    ![63754/121, 3214508/441, 543881/8, 44137212/121],
    ![61324/121, 3214508/441, 543881/8, 44137212/121],
    ![61324/121, 777044/121, 13430728/225, 18832688/75],
    ![61324/121, 777044/121, 59094, 26819856/121],
    ![61324/121, 9570512/1681, 43082536/841, 26819856/121],
    ![667406/1681, 9570512/1681, 43082536/841, 26819856/121],
    ![667406/1681, 2334856/441, 1166868/25, 10627600/49],
    ![667406/1681, 7008190/1369, 126156044/2809, 587269704/2809],
    ![954471/2738, 7008190/1369, 126156044/2809, 587269704/2809],
    ![462882/1369, 7008190/1369, 126156044/2809, 587269704/2809],
    ![459151/1369, 7008190/1369, 126156044/2809, 587269704/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 7 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7602, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1392⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [346760768, 344984529, 346203362, 344815872, 345166996, 344260515, 345165402, 346509342, 170172458, 170501411, 170626914, 170566878, 115552091, 74211083, 66922384, 90925957, 104957189, 105015799, 126874474, 173904886, 235264231], [996414, 1001284, 997942, 1001746, 1000784, 1003269, 1000788, 997104, 2232101, 2226835, 2225322, 2226046, 3388778, 5392913, 6005100, 4369844, 3754112, 3752077, 3072184, 2185783, 1569786],
  ![124882959099420, 1605651694064, 211737807900, 4466160440], 190904576804972406⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 7, 6, 6, 6, 9, 15, 16, 12, 10, 10, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons3


namespace Lower6960.EarlyJoinMainCases.CubicSingletons30
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 25, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank115 3521, bank92 5432, bank140 3997, bank130 22726, bank164 6138, bank212 10770, bank186 46700, bank174 148759, bank169 292467] i
  head := src1419
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15471, 160609, 738157, 3373585],
    ![25417/2, 463625/4, 526319, 2411809],
    ![54680/9, 505310/9, 526319, 9187685/4],
    ![29433/8, 544445/16, 2465566/9, 9916010/9],
    ![5710/3, 155030/9, 1405181/8, 11119095/16],
    ![18775/16, 706255/64, 3192313/25, 2599311/5],
    ![86808/121, 833350/121, 3748592/49, 8242641/25],
    ![73478/121, 833350/121, 3748592/49, 8242641/25],
    ![73478/121, 74015/11, 3657217/49, 13681720/49],
    ![73478/121, 74015/11, 3446640/49, 13681720/49],
    ![73478/121, 74015/11, 3446640/49, 13681720/49],
    ![73478/121, 74015/11, 3446640/49, 9628609/36],
    ![73478/121, 2437990/441, 897855/16, 2713685/14],
    ![73478/121, 2437990/441, 897855/16, 2713685/14],
    ![73478/121, 2437990/441, 897855/16, 2713685/14],
    ![33463/82, 2437990/441, 897855/16, 2713685/14],
    ![33463/82, 8079820/1681, 324147/7, 16557255/98],
    ![33463/82, 23654855/5476, 6865875/169, 12888100/81],
    ![481425/1369, 23654855/5476, 6865875/169, 12888100/81],
    ![462882/1369, 23654855/5476, 6865875/169, 12888100/81],
    ![459151/1369, 23654855/5476, 6865875/169, 12888100/81]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 34 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5395, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1419⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_115_3521
    · exact Checkpoint.EarlyJoinFreeRows.free_23_92_5432
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_212_10770
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [305639353, 304352756, 305081892, 305275379, 305617694, 305533518, 305018361, 304833414, 164085349, 163905416, 163881040, 164100723, 81970807, 54398749, 71911720, 79295524, 91517762, 91580920, 118861721, 165436891, 228782363], [1161795, 1168379, 1164648, 1163658, 1161906, 1162337, 1164973, 1165919, 2333335, 2336327, 2336733, 2333079, 4866296, 7432089, 5575711, 5035934, 4339992, 4336807, 3296235, 2310858, 1623093],
  ![121442253927660, 1612653698992, 205904126700, 5163164860], 164552414849461763⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 20, 15, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons30


namespace Lower6960.EarlyJoinMainCases.CubicSingletons31
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank112 3547, bank138 3813, bank144 4704, bank126 26574, bank164 6138, bank214 10456, bank183 54742, bank174 148759, bank169 292467] i
  head := src1420
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 160067, 736018, 3347104],
    ![25417/2, 461183/4, 523547, 2411809],
    ![54680/9, 502670/9, 523547, 9075287/4],
    ![29433/8, 541607/16, 2452762/9, 9794702/9],
    ![5710/3, 154205/9, 1397723/8, 10983069/16],
    ![18775/16, 702625/64, 3176011/25, 12837561/25],
    ![86808/121, 829126/121, 3729848/49, 8242641/25],
    ![73478/121, 829126/121, 3729848/49, 8242641/25],
    ![73478/121, 73589/11, 3636427/49, 13514344/49],
    ![73478/121, 73589/11, 3446640/49, 13514344/49],
    ![73478/121, 73589/11, 3446640/49, 13514344/49],
    ![73478/121, 73589/11, 3446640/49, 9628609/36],
    ![73478/121, 2410334/441, 897391/16, 12581209/64],
    ![73478/121, 2410334/441, 897391/16, 12581209/64],
    ![73478/121, 1593701/300, 6256320/121, 22127616/121],
    ![1355575/3362, 1593701/300, 6256320/121, 22127616/121],
    ![1355575/3362, 8032036/1681, 2255763/49, 4186116/25],
    ![1355575/3362, 5871082/1369, 105632275/2601, 109327936/729],
    ![954471/2738, 5871082/1369, 105632275/2601, 109327936/729],
    ![462882/1369, 5871082/1369, 105632275/2601, 109327936/729],
    ![459151/1369, 5871082/1369, 105632275/2601, 109327936/729]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 35 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5329, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1420⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_20_112_3547
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_126_26574
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [305329880, 305130587, 303980832, 303996140, 304332651, 303611047, 304023379, 304833414, 162801398, 162822377, 162678016, 162772102, 81615105, 81625947, 65406030, 78780736, 92893096, 92791505, 118258233, 165288645, 228667226], [1163379, 1164398, 1170282, 1170204, 1168482, 1172174, 1170064, 1165919, 2354688, 2354339, 2356740, 2355175, 4887423, 4886780, 6144385, 5071497, 4270619, 4275744, 3313110, 2313323, 1624040],
  ![121381136905320, 1612778275624, 205800503400, 5086729970], 164032591466627136⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons31

end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinMainPlans5. -/
section PackedOriginalSource












set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinMainCases.CubicSingletons32
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 14, 20, 21, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank65 3612, bank88 2848, bank87 4698, bank127 3592, bank130 22726, bank166 6058, bank199 9241, bank181 61748, bank214 10456, bank170 227095] i
  head := src1421
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15875, 159232, 733726, 3240780],
    ![25417/2, 458815/4, 521808, 2411809],
    ![54680/9, 500110/9, 521808, 8966295/4],
    ![29433/8, 538855/16, 2440346/9, 1075230],
    ![64334/25, 114941/5, 204050, 3705625/4],
    ![17323/9, 615145/36, 2769263/16, 10735335/16],
    ![18775/16, 699105/64, 3160203/25, 2536677/5],
    ![89110/121, 810575/121, 3674770/49, 303601],
    ![89110/121, 810575/121, 3674770/49, 303601],
    ![89110/121, 810575/121, 3674770/49, 1499472/5],
    ![27452/49, 288522/49, 467451/8, 3805380/13],
    ![27452/49, 646241/121, 2813327/49, 9455940/49],
    ![33463/82, 646241/121, 2813327/49, 9455940/49],
    ![33463/82, 8015540/1681, 4491773/98, 36699364/225],
    ![33463/82, 5827090/1323, 3581151/88, 291923190/1849],
    ![474397/1369, 5827090/1323, 3581151/88, 291923190/1849],
    ![474397/1369, 5837930/1369, 105042259/2601, 109327936/729],
    ![920087/2738, 5837930/1369, 105042259/2601, 109327936/729]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 36 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5265, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1421⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_14_88_2848
    · exact Checkpoint.EarlyJoinFreeRows.free_20_87_4698
    · exact Checkpoint.EarlyJoinFreeRows.free_21_127_3592
    · exact Checkpoint.EarlyJoinFreeRows.free_41_130_22726
    · exact Checkpoint.EarlyJoinFreeRows.free_41_166_6058
    · exact Checkpoint.EarlyJoinFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinFreeRows.free_76_181_61748
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_170_227095
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [304172959, 303976140, 303857172, 302531021, 303138924, 303940900, 302715267, 162056251, 162133770, 161874340, 161614392, 75075630, 75510088, 78840451, 92185745, 91758567, 144723433, 228729603], [1169299, 1170306, 1170915, 1177701, 1174590, 1170486, 1176758, 2367081, 2365791, 2370106, 2374429, 5327453, 5297440, 5067372, 4306299, 4327846, 2667116, 1623527],
  ![121414247864460, 1612710811032, 205856642700, 5167292460], 163164700579846684⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 14, 14, 14, 12, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons32


namespace Lower6960.EarlyJoinMainCases.CubicSingletons33
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 14, 20, 21, 30, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank65 3612, bank88 2848, bank87 4698, bank127 3592, bank94 16634, bank165 6130, bank190 37026, bank214 10456, bank176 98699, bank169 292467] i
  head := src1422
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15875, 158980, 732592, 3230511],
    ![25417/2, 114121, 521808, 2411809],
    ![54680/9, 497590/9, 521808, 4429503/2],
    ![29433/8, 268073/8, 2428124/9, 1062364],
    ![64334/25, 571744/25, 204050, 3705625/4],
    ![17323/9, 152983/9, 1377481/8, 5303439/8],
    ![18775/16, 86955/8, 3144642/25, 12531618/25],
    ![89110/121, 806480/121, 3656248/49, 303601],
    ![89110/121, 806480/121, 3656248/49, 303601],
    ![89110/121, 806480/121, 3656248/49, 7407648/25],
    ![27452/49, 287262/49, 467451/8, 48877992/169],
    ![27452/49, 642398/121, 2796254/49, 9342792/49],
    ![22029/50, 642398/121, 2796254/49, 9342792/49],
    ![22029/50, 7955456/1681, 2228692/49, 1503076/9],
    ![489643/1369, 7955456/1681, 2228692/49, 1503076/9],
    ![489643/1369, 5805296/1369, 104461462/2601, 109327936/729],
    ![466774/1369, 5805296/1369, 104461462/2601, 109327936/729],
    ![459151/1369, 5805296/1369, 104461462/2601, 109327936/729]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 0, 8, 8, 1, 0, 0, 0, 0, 1, 14, 14, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 37 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5202, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1422⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinFreeRows.free_14_88_2848
    · exact Checkpoint.EarlyJoinFreeRows.free_20_87_4698
    · exact Checkpoint.EarlyJoinFreeRows.free_21_127_3592
    · exact Checkpoint.EarlyJoinFreeRows.free_30_94_16634
    · exact Checkpoint.EarlyJoinFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinFreeRows.free_76_190_37026
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_176_98699
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [302828350, 302486800, 300750102, 300679872, 302436629, 300771346, 301650577, 162885923, 162947141, 162938890, 162879889, 98121618, 81911160, 90381357, 90896204, 100963602, 165381949, 228104291], [1176179, 1177927, 1186814, 1187174, 1178184, 1186706, 1182206, 2353282, 2352264, 2352402, 2353383, 4035044, 4869839, 4397314, 4371344, 3915064, 2311771, 1628670],
  ![121082319748620, 1613386232044, 205293861900, 5231359000], 162357643127190075⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 11, 13, 12, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons33


namespace Lower6960.EarlyJoinMainCases.CubicSingletons34
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 14, 13, 18, 17, 21, 20, 25, 41, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank64 3514, bank72 2841, bank76 4276, bank97 3273, bank116 3644, bank86 4712, bank140 3997, bank166 6058, bank191 35220, bank214 10456, bank174 148759] i
  head := src1423
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15869, 158001, 727626, 3206793],
    ![25417/2, 227095/2, 521808, 2411809],
    ![54680/9, 495110/9, 521808, 2188355],
    ![29433/8, 66685/2, 2416096/9, 9447320/9],
    ![64334/25, 113766/5, 204050, 3705625/4],
    ![17323/9, 304385/18, 342611/2, 2620115/4],
    ![18775/16, 346115/32, 3129328/25, 2476452/5],
    ![89110/121, 72950/11, 3638020/49, 303601],
    ![89110/121, 72950/11, 3638020/49, 303601],
    ![89110/121, 72950/11, 3638020/49, 303601],
    ![230520/361, 2327640/361, 3224104/49, 303601],
    ![230520/361, 2327640/361, 3224104/49, 1401935/6],
    ![230520/361, 636686/121, 2753264/49, 9365080/49],
    ![246184/441, 636686/121, 2753264/49, 9365080/49],
    ![246184/441, 636686/121, 2753264/49, 9365080/49],
    ![246184/441, 7923040/1681, 2220324/49, 36699364/225],
    ![491589/1369, 7923040/1681, 2220324/49, 36699364/225],
    ![491589/1369, 5773180/1369, 103889884/2601, 109327936/729],
    ![462882/1369, 5773180/1369, 103889884/2601, 109327936/729]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 14, 3, 0, 0, 0, 0, 3, 26, 26, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 38 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5140, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1423⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_4_31_1925
    · exact Checkpoint.EarlyJoinFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_54_2755
    · exact Checkpoint.EarlyJoinFreeRows.free_14_64_3514
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_18_76_4276
    · exact Checkpoint.EarlyJoinFreeRows.free_17_97_3273
    · exact Checkpoint.EarlyJoinFreeRows.free_21_116_3644
    · exact Checkpoint.EarlyJoinFreeRows.free_20_86_4712
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_166_6058
    · exact Checkpoint.EarlyJoinFreeRows.free_76_191_35220
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [300379682, 300201069, 299878460, 300022359, 299959754, 299907905, 299739632, 150219189, 150146358, 150169921, 150448250, 150344926, 48388627, 62568867, 81353410, 93869446, 94190277, 118719391, 229276141], [1188710, 1189624, 1191275, 1190538, 1190859, 1191124, 1191985, 2563941, 2565153, 2564761, 2560132, 2561850, 8378442, 6435269, 4902967, 4221371, 4205188, 3300215, 1619032],
  ![121704361165620, 1612120136744, 206348526900, 5022045140], 161421947747697086⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 22, 17, 13, 12, 12, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons34


namespace Lower6960.EarlyJoinMainCases.CubicSingletons35
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 21, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank61 2536, bank69 4787, bank72 2841, bank95 3103, bank113 3716, bank138 3813, bank144 4704, bank131 21237, bank164 6138, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1424
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 159089, 731554, 3309656],
    ![25417/2, 452007/4, 521808, 2411809],
    ![54680/9, 54750, 521808, 8652943/4],
    ![29433/8, 530943/16, 801550/3, 9338878/9],
    ![5710/3, 151105/9, 1369699/8, 10471941/16],
    ![18775/16, 688985/64, 622951/5, 12240129/25],
    ![86808/121, 813254/121, 3659416/49, 8242641/25],
    ![73478/121, 813254/121, 3659416/49, 8242641/25],
    ![73478/121, 791871/121, 3558307/49, 12885416/49],
    ![73478/121, 791871/121, 3446640/49, 12885416/49],
    ![73478/121, 791871/121, 3446640/49, 12885416/49],
    ![73478/121, 791871/121, 3446640/49, 31532686/121],
    ![73478/121, 57577/11, 2719869/49, 9440498/49],
    ![73478/121, 57577/11, 2719869/49, 9440498/49],
    ![73478/121, 1556749/300, 6256320/121, 4481442/25],
    ![688141/1681, 1556749/300, 6256320/121, 4481442/25],
    ![688141/1681, 191524/41, 2205915/49, 4186116/25],
    ![688141/1681, 5742618/1369, 103345963/2601, 92972138/625],
    ![481425/1369, 5742618/1369, 103345963/2601, 92972138/625],
    ![462882/1369, 5742618/1369, 103345963/2601, 92972138/625],
    ![459151/1369, 5742618/1369, 103345963/2601, 92972138/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 39 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5081, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1424⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_13_72_2841
    · exact Checkpoint.EarlyJoinFreeRows.free_16_95_3103
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_23_138_3813
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_164_6138
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [300080212, 298615597, 299924480, 298793822, 299785168, 298196344, 299827350, 303870521, 162037606, 162055162, 162159585, 162182314, 84853257, 84803697, 70449002, 70728502, 92038513, 92040086, 117272017, 163847188, 227567951], [1190242, 1197737, 1191039, 1196825, 1191752, 1199882, 1191536, 1170846, 2367391, 2367099, 2365362, 2364984, 4695090, 4698034, 5691996, 5669776, 4313725, 4313646, 3340686, 2337296, 1633081],
  ![120797619749820, 1613965807684, 204811155900, 5131915460], 160948666414008535⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 15, 15, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons35


namespace Lower6960.EarlyJoinMainCases.CubicSingletons36
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 12, 14, 18, 21, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank35 2061, bank44 2409, bank53 2871, bank42 4552, bank58 2557, bank69 4787, bank71 2671, bank88 2848, bank105 3304, bank137 3540, bank144 4704, bank131 21237, bank165 6130, bank214 10456, bank186 46700, bank174 148759, bank169 292467] i
  head := src1425
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 158862, 730578, 3301217],
    ![25417/2, 112456, 521808, 2411809],
    ![54680/9, 490390/9, 521808, 4276233/2],
    ![29433/8, 264203/8, 2393204/9, 1025604],
    ![5710/3, 33415/2, 170379, 5175171/8],
    ![18775/16, 171435/16, 3100182/25, 12097998/25],
    ![86808/121, 809478/121, 74340, 8242641/25],
    ![73478/121, 809478/121, 74340, 8242641/25],
    ![73478/121, 786230/121, 3540868/49, 12841254/49],
    ![73478/121, 786230/121, 3446640/49, 12841254/49],
    ![73478/121, 786230/121, 3446640/49, 12841254/49],
    ![73478/121, 786230/121, 3446640/49, 12841254/49],
    ![73478/121, 2198068/361, 447456/7, 222784],
    ![73478/121, 636468/121, 2797710/49, 8888940/49],
    ![73478/121, 257993/50, 6256320/121, 4429404/25],
    ![688141/1681, 257993/50, 6256320/121, 4429404/25],
    ![688141/1681, 7824416/1681, 313216/7, 1503076/9],
    ![688141/1681, 5712056/1369, 102802042/2601, 91892556/625],
    ![481425/1369, 5712056/1369, 102802042/2601, 91892556/625],
    ![462882/1369, 5712056/1369, 102802042/2601, 91892556/625],
    ![459151/1369, 5712056/1369, 102802042/2601, 91892556/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 8, 8, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 40 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 5022, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1425⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_6_1414
    · exact Checkpoint.EarlyJoinFreeRows.free_1_13_1553
    · exact Checkpoint.EarlyJoinFreeRows.free_2_18_1703
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_35_2061
    · exact Checkpoint.EarlyJoinFreeRows.free_7_44_2409
    · exact Checkpoint.EarlyJoinFreeRows.free_10_53_2871
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_10_58_2557
    · exact Checkpoint.EarlyJoinFreeRows.free_18_69_4787
    · exact Checkpoint.EarlyJoinFreeRows.free_12_71_2671
    · exact Checkpoint.EarlyJoinFreeRows.free_14_88_2848
    · exact Checkpoint.EarlyJoinFreeRows.free_18_105_3304
    · exact Checkpoint.EarlyJoinFreeRows.free_21_137_3540
    · exact Checkpoint.EarlyJoinFreeRows.free_30_144_4704
    · exact Checkpoint.EarlyJoinFreeRows.free_41_131_21237
    · exact Checkpoint.EarlyJoinFreeRows.free_41_165_6130
    · exact Checkpoint.EarlyJoinFreeRows.free_76_214_10456
    · exact Checkpoint.EarlyJoinFreeRows.free_76_186_46700
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [298849332, 297686968, 296729157, 298152266, 298738484, 297045943, 297534484, 301544676, 161410202, 161256956, 161425347, 161464292, 161493506, 94565103, 67841949, 67884706, 91459820, 91556563, 116929090, 163504260, 227306430], [1196541, 1202489, 1207390, 1200108, 1197108, 1205769, 1203269, 1182748, 2377825, 2380374, 2377573, 2376925, 2376440, 4186282, 5921743, 5917868, 4342915, 4338035, 3350275, 2342999, 1635231],
  ![120658799172600, 1614248235720, 204575787000, 5166642040], 160220747515583601⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 7, 12, 16, 16, 12, 12, 9, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons36


namespace Lower6960.EarlyJoinMainCases.CubicSingletons4
open Lower6960.EarlyJoinMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinPhysical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1393
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 169196, 787140, 4119443],
    ![12303, 136601, 1235093/2, 3048654],
    ![53398/9, 592051/9, 1235093/2, 3048654],
    ![29433/8, 635347/16, 2875682/9, 4600514/3],
    ![16211/9, 734233/36, 3346031/16, 16842687/16],
    ![24292/27, 906107/81, 4117177/36, 7481467/12],
    ![73478/121, 1179326/121, 5323813/49, 7481467/12],
    ![73478/121, 1179326/121, 5323813/49, 3106223/6],
    ![73478/121, 964259/121, 4323127/49, 19042824/49],
    ![63754/121, 3198326/441, 543881/8, 19042824/49],
    ![63754/121, 3198326/441, 543881/8, 43597254/121],
    ![61324/121, 3198326/441, 543881/8, 43597254/121],
    ![61324/121, 771743/121, 13336612/225, 18602296/75],
    ![61324/121, 771743/121, 13336612/225, 18602296/75],
    ![61324/121, 9507644/1681, 42801676/841, 195744612/841],
    ![667406/1681, 9507644/1681, 42801676/841, 195744612/841],
    ![667406/1681, 773284/147, 10434914/225, 10627600/49],
    ![667406/1681, 6962620/1369, 125342294/2809, 580085268/2809],
    ![954471/2738, 6962620/1369, 125342294/2809, 580085268/2809],
    ![462882/1369, 6962620/1369, 125342294/2809, 580085268/2809],
    ![459151/1369, 6962620/1369, 125342294/2809, 580085268/2809]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.EarlyJoinHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2334 (Band.near).last EarlyJoinHelper.helperBank 128659 3 8 385979 := by
  refine ⟨?_, Checkpoint.EarlyJoinRanks.rank154 7509, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1393⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinFreeRows.free_0_4_1470
    · exact Checkpoint.EarlyJoinFreeRows.free_1_9_1624
    · exact Checkpoint.EarlyJoinFreeRows.free_2_17_1760
    · exact Checkpoint.EarlyJoinFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinFreeRows.free_5_32_2243
    · exact Checkpoint.EarlyJoinFreeRows.free_8_41_2989
    · exact Checkpoint.EarlyJoinFreeRows.free_10_42_4552
    · exact Checkpoint.EarlyJoinFreeRows.free_8_48_2482
    · exact Checkpoint.EarlyJoinFreeRows.free_10_61_2536
    · exact Checkpoint.EarlyJoinFreeRows.free_21_84_5564
    · exact Checkpoint.EarlyJoinFreeRows.free_14_85_2903
    · exact Checkpoint.EarlyJoinFreeRows.free_21_74_6544
    · exact Checkpoint.EarlyJoinFreeRows.free_21_113_3716
    · exact Checkpoint.EarlyJoinFreeRows.free_25_140_3997
    · exact Checkpoint.EarlyJoinFreeRows.free_41_150_6517
    · exact Checkpoint.EarlyJoinFreeRows.free_41_120_36262
    · exact Checkpoint.EarlyJoinFreeRows.free_65_198_9780
    · exact Checkpoint.EarlyJoinFreeRows.free_76_210_11036
    · exact Checkpoint.EarlyJoinFreeRows.free_76_183_54742
    · exact Checkpoint.EarlyJoinFreeRows.free_76_174_148759
    · exact Checkpoint.EarlyJoinFreeRows.free_76_169_292467
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [344910724, 343543275, 343587378, 344813584, 343470304, 343956311, 343870609, 343751460, 170619178, 171284734, 171075623, 170652381, 82087383, 85661319, 66605234, 90228690, 103947573, 103747405, 126389466, 173419878, 234894192], [1001486, 1005235, 1005114, 1001752, 1005435, 1004102, 1004337, 1004664, 2225415, 2217387, 2219909, 2225014, 4859372, 4647095, 6033848, 4405014, 3789170, 3797541, 3085746, 2191633, 1572829],
  ![124686534997440, 1606051240428, 211404772800, 4517825480], 189742630878778164⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 13, 13, 16, 12, 10, 11, 9, 6, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinMainCases.CubicSingletons4

end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinMainPlans2_b11ed4821a3e15af

-- merge9 module CP_EarlyJoinRescuePlans2
section Merged_CP_EarlyJoinRescuePlans2

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinRescueData.CubicSingletons2
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,6⟩
  bank i := ![bank221 50764, bank227 57109, bank226 64247, bank226 72277, bank226 81311, bank245 102908, bank303 146522, bank315 208621, bank345 297039, bank299 422931, bank371 475797] i
  reserve i := ![0, 1, 2, 3, 4, 10, 20, 32, 50, 40, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 6

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank221 50764
    · exact Checkpoint.EarlyJoinRanks.rank227 57109
    · exact Checkpoint.EarlyJoinRanks.rank226 64247
    · exact Checkpoint.EarlyJoinRanks.rank226 72277
    · exact Checkpoint.EarlyJoinRanks.rank226 81311
    · exact Checkpoint.EarlyJoinRanks.rank245 102908
    · exact Checkpoint.EarlyJoinRanks.rank303 146522
    · exact Checkpoint.EarlyJoinRanks.rank315 208621
    · exact Checkpoint.EarlyJoinRanks.rank345 297039
    · exact Checkpoint.EarlyJoinRanks.rank299 422931
    · exact Checkpoint.EarlyJoinRanks.rank371 475797
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover687⟩
    · exact ⟨_, cover688⟩
    · exact ⟨_, cover689⟩
    · exact ⟨_, cover690⟩
    · exact ⟨_, cover691⟩
    · exact ⟨_, cover692⟩
    · exact ⟨_, cover693⟩
    · exact ⟨_, cover694⟩
    · exact ⟨_, cover696⟩
    · exact ⟨_, cover695⟩
    · exact ⟨_, cover697⟩

def price : EarlyPrice := ⟨3, 6, 10, 95/100, 80/100, ![1111348076517, 391667930784, 5834730978, 1944925314], 8745574488789721⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons2


namespace Lower6960.EarlyJoinRescueData.CubicSingletons20
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,24⟩
  bank i := ![bank203 13899, bank222 13899, bank221 15636, bank228 17590, bank237 22261, bank253 40111, bank346 91474, bank356 297039, bank383 146522, bank367 1545055, bank370 164837] i
  reserve i := ![0, 1, 2, 4, 8, 20, 65, 110, 110, 145, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 24

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank203 13899
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank221 15636
    · exact Checkpoint.EarlyJoinRanks.rank228 17590
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank253 40111
    · exact Checkpoint.EarlyJoinRanks.rank346 91474
    · exact Checkpoint.EarlyJoinRanks.rank356 297039
    · exact Checkpoint.EarlyJoinRanks.rank383 146522
    · exact Checkpoint.EarlyJoinRanks.rank367 1545055
    · exact Checkpoint.EarlyJoinRanks.rank370 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover904⟩
    · exact ⟨_, cover905⟩
    · exact ⟨_, cover906⟩
    · exact ⟨_, cover907⟩
    · exact ⟨_, cover908⟩
    · exact ⟨_, cover909⟩
    · exact ⟨_, cover914⟩
    · exact ⟨_, cover915⟩
    · exact ⟨_, cover917⟩
    · exact ⟨_, cover918⟩
    · exact ⟨_, cover916⟩

def price : EarlyPrice := ⟨3, 24, 10, 75/100, 70/100, ![14435495216650, 1287813063045, 28683102100, 2390280510], 6264264654455657⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons20


namespace Lower6960.EarlyJoinRescueData.CubicSingletons21
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,25⟩
  bank i := ![bank195 13899, bank203 13899, bank221 17590, bank228 22261, bank253 35655, bank313 72277, bank356 234698, bank383 130242, bank367 964572, bank383 130242, bank343 146522] i
  reserve i := ![0, 1, 4, 8, 20, 50, 110, 110, 145, 110, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 25

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank195 13899
    · exact Checkpoint.EarlyJoinRanks.rank203 13899
    · exact Checkpoint.EarlyJoinRanks.rank221 17590
    · exact Checkpoint.EarlyJoinRanks.rank228 22261
    · exact Checkpoint.EarlyJoinRanks.rank253 35655
    · exact Checkpoint.EarlyJoinRanks.rank313 72277
    · exact Checkpoint.EarlyJoinRanks.rank356 234698
    · exact Checkpoint.EarlyJoinRanks.rank383 130242
    · exact Checkpoint.EarlyJoinRanks.rank367 964572
    · exact Checkpoint.EarlyJoinRanks.rank383 130242
    · exact Checkpoint.EarlyJoinRanks.rank343 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover919⟩
    · exact ⟨_, cover920⟩
    · exact ⟨_, cover921⟩
    · exact ⟨_, cover922⟩
    · exact ⟨_, cover923⟩
    · exact ⟨_, cover926⟩
    · exact ⟨_, cover928⟩
    · exact ⟨_, cover929⟩
    · exact ⟨_, cover930⟩
    · exact ⟨_, cover929⟩
    · exact ⟨_, cover927⟩

def price : EarlyPrice := ⟨3, 25, 10, 80/100, 80/100, ![9387526260756, 839388232359, 29878231610, 2390280510], 4434597957437146⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons21


namespace Lower6960.EarlyJoinRescueData.CubicSingletons22
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,26⟩
  bank i := ![bank196 10983, bank203 12355, bank204 13899, bank221 13899, bank221 15636, bank222 19788, bank228 19788, bank253 31694, bank329 81311, bank368 475797, bank380 164837] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 20, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 26

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 10983
    · exact Checkpoint.EarlyJoinRanks.rank203 12355
    · exact Checkpoint.EarlyJoinRanks.rank204 13899
    · exact Checkpoint.EarlyJoinRanks.rank221 13899
    · exact Checkpoint.EarlyJoinRanks.rank221 15636
    · exact Checkpoint.EarlyJoinRanks.rank222 19788
    · exact Checkpoint.EarlyJoinRanks.rank228 19788
    · exact Checkpoint.EarlyJoinRanks.rank253 31694
    · exact Checkpoint.EarlyJoinRanks.rank329 81311
    · exact Checkpoint.EarlyJoinRanks.rank368 475797
    · exact Checkpoint.EarlyJoinRanks.rank380 164837
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover931⟩
    · exact ⟨_, cover932⟩
    · exact ⟨_, cover933⟩
    · exact ⟨_, cover934⟩
    · exact ⟨_, cover935⟩
    · exact ⟨_, cover936⟩
    · exact ⟨_, cover937⟩
    · exact ⟨_, cover938⟩
    · exact ⟨_, cover941⟩
    · exact ⟨_, cover942⟩
    · exact ⟨_, cover943⟩

def price : EarlyPrice := ⟨3, 26, 10, 75/100, 70/100, ![4815834527952, 461860527717, 31073361120, 2390280510], 2915973526065461⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons22


namespace Lower6960.EarlyJoinRescueData.CubicSingletons23
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,27⟩
  bank i := ![bank196 9763, bank203 10983, bank203 12355, bank221 13899, bank222 17590, bank228 17590, bank237 22261, bank266 45124, bank329 72277, bank368 264035, bank380 146522] i
  reserve i := ![0, 1, 2, 4, 6, 8, 13, 32, 65, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 27

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 9763
    · exact Checkpoint.EarlyJoinRanks.rank203 10983
    · exact Checkpoint.EarlyJoinRanks.rank203 12355
    · exact Checkpoint.EarlyJoinRanks.rank221 13899
    · exact Checkpoint.EarlyJoinRanks.rank222 17590
    · exact Checkpoint.EarlyJoinRanks.rank228 17590
    · exact Checkpoint.EarlyJoinRanks.rank237 22261
    · exact Checkpoint.EarlyJoinRanks.rank266 45124
    · exact Checkpoint.EarlyJoinRanks.rank329 72277
    · exact Checkpoint.EarlyJoinRanks.rank368 264035
    · exact Checkpoint.EarlyJoinRanks.rank380 146522
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover944⟩
    · exact ⟨_, cover945⟩
    · exact ⟨_, cover946⟩
    · exact ⟨_, cover947⟩
    · exact ⟨_, cover948⟩
    · exact ⟨_, cover949⟩
    · exact ⟨_, cover950⟩
    · exact ⟨_, cover951⟩
    · exact ⟨_, cover954⟩
    · exact ⟨_, cover955⟩
    · exact ⟨_, cover956⟩

def price : EarlyPrice := ⟨3, 27, 10, 75/100, 70/100, ![2775247593780, 300499812903, 32268487560, 2390280510], 2158612057926483⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons23


namespace Lower6960.EarlyJoinRescueData.CubicSingletons24
open Checkpoint.EarlyJoinPhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinRescue
open Lower6960.EarlyJoinMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,28⟩
  bank i := ![bank196 8679, bank204 9763, bank203 10983, bank204 12355, bank204 13899, bank222 13899, bank228 15636, bank237 19788, bank267 35655, bank368 185441, bank380 130242] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 32, 145, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385979
  seedFloor := 28

theorem sources : plan.Sources 2334 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinRanks.rank196 8679
    · exact Checkpoint.EarlyJoinRanks.rank204 9763
    · exact Checkpoint.EarlyJoinRanks.rank203 10983
    · exact Checkpoint.EarlyJoinRanks.rank204 12355
    · exact Checkpoint.EarlyJoinRanks.rank204 13899
    · exact Checkpoint.EarlyJoinRanks.rank222 13899
    · exact Checkpoint.EarlyJoinRanks.rank228 15636
    · exact Checkpoint.EarlyJoinRanks.rank237 19788
    · exact Checkpoint.EarlyJoinRanks.rank267 35655
    · exact Checkpoint.EarlyJoinRanks.rank368 185441
    · exact Checkpoint.EarlyJoinRanks.rank380 130242
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover957⟩
    · exact ⟨_, cover958⟩
    · exact ⟨_, cover959⟩
    · exact ⟨_, cover960⟩
    · exact ⟨_, cover961⟩
    · exact ⟨_, cover962⟩
    · exact ⟨_, cover963⟩
    · exact ⟨_, cover964⟩
    · exact ⟨_, cover965⟩
    · exact ⟨_, cover968⟩
    · exact ⟨_, cover969⟩

def price : EarlyPrice := ⟨3, 28, 10, 75/100, 70/100, ![2021344173641, 242822779744, 33463617070, 2390280510], 1871142752099872⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinRescueData.CubicSingletons24

end Merged_CP_EarlyJoinRescuePlans2
