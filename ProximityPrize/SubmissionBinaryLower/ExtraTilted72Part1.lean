import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def slice45_0can:Plan:=⟨(631/50),(411/32),2,10,10,10,11,12,1,96287355,13467636,903936378,1000000000,3524099995392,(910440266477/121324286911709184),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem slice45_0can_ok68 : Valid slice45_0can ∧ Priced slice45_0can :=
  tested68_sound slice45_0can (by decide +kernel) (fastPoints68 slice45_0can ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem slice45_0can_cover:Covers 10 10 11 12 1 (631/50) (411/32):=
  cover_leaf slice45_0can slice45_0can_ok68.1 slice45_0can_ok68.2
def slice45_1can:Plan:=⟨(411/32),(209/16),2,10,10,10,11,12,1,95828605,13697011,900594651,1000000000,3524099995392,(2726102518181/362627303718518784),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem slice45_1can_ok68 : Valid slice45_1can ∧ Priced slice45_1can :=
  tested68_sound slice45_1can (by decide +kernel) (fastPoints68 slice45_1can ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem slice45_1can_cover:Covers 10 10 11 12 1 (411/32) (209/16):=
  cover_leaf slice45_1can slice45_1can_ok68.1 slice45_1can_ok68.2
def slice45_2can:Plan:=⟨(209/16),(425/32),2,10,10,10,11,12,1,95369853,13926387,897277541,1000000000,3524099995392,(4072757038613/541937488223010816),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem slice45_2can_ok68 : Valid slice45_2can ∧ Priced slice45_2can :=
  tested68_sound slice45_2can (by decide +kernel) (fastPoints68 slice45_2can ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem slice45_2can_cover:Covers 10 10 11 12 1 (209/16) (425/32):=
  cover_leaf slice45_2can slice45_2can_ok68.1 slice45_2can_ok68.2
def slice45_3can:Plan:=⟨(425/32),(229637897/16777200),0,6,10,10,11,12,1,70902719,14352369,1070817086,1000000000,1823636362752,(271124052699/143722636386500608),⟨262073864,29119319,29119319,0,0,107007576,0,8917298⟩⟩
private theorem slice45_3can_ok68 : Valid slice45_3can ∧ Priced slice45_3can :=
  tested68_sound slice45_3can (by decide +kernel) (fastPoints68 slice45_3can ⟨0,0,107007576,0,0⟩ ⟨29119319,0,107007576,0,0⟩ (by decide +kernel))
theorem slice45_3can_cover:Covers 10 10 11 12 1 (425/32) (229637897/16777200):=
  cover_leaf slice45_3can slice45_3can_ok68.1 slice45_3can_ok68.2
theorem coverX45_cover:Covers 10 10 11 12 1 (631/50) (229637897/16777200):= (join (join slice45_0can_cover slice45_1can_cover) (join slice45_2can_cover slice45_3can_cover))
