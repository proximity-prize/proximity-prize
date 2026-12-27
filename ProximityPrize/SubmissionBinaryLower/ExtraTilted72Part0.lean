import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false

set_option linter.all false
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
def slice44_0can:Plan:=⟨(577/50),(6019/512),2,10,8,6,10,11,0,98562265,12326901,917383738,1000000000,3524558815680,(2077391554297/277040612291641344),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem slice44_0can_ok68 : Valid slice44_0can ∧ Priced slice44_0can :=
  tested68_sound slice44_0can (by decide +kernel) (fastPoints68 slice44_0can ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem slice44_0can_cover:Covers 8 6 10 11 0 (577/50) (6019/512):=
  cover_leaf slice44_0can slice44_0can_ok68.1 slice44_0can_ok68.2
def slice44_1can:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98246877,12484595,917383738,1000000000,3524558815680,(4149158873237/554081224583282688),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem slice44_1can_ok68 : Valid slice44_1can ∧ Priced slice44_1can :=
  tested68_sound slice44_1can (by decide +kernel) (fastPoints68 slice44_1can ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem slice44_1can_cover:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  cover_leaf slice44_1can slice44_1can_ok68.1 slice44_1can_ok68.2
theorem coverX44_cover:Covers 8 6 10 11 0 (577/50) (26633801/2236960):= (join slice44_0can_cover slice44_1can_cover)
