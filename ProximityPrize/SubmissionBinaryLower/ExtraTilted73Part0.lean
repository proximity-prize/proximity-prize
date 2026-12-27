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
def slice47_0can:Plan:=⟨(71/10),(465/64),2,8,4,4,6,7,0,96162481,7618553,1084923896,12672,34731648,(6815399618707/1310544183366254592),⟨0,0,0,0,0,0,553,79⟩⟩
private theorem slice47_0can_ok68 : Valid slice47_0can ∧ Priced slice47_0can :=
  tested68_sound slice47_0can (by decide +kernel) (fastPoints68 slice47_0can ⟨0,0,0,553,0⟩ ⟨0,0,0,553,0⟩ (by decide +kernel))
theorem slice47_0can_cover:Covers 4 4 6 7 0 (71/10) (465/64):=
  cover_leaf slice47_0can slice47_0can_ok68.1 slice47_0can_ok68.2
def slice47_1can:Plan:=⟨(465/64),(1979/100),0,6,4,4,6,7,0,70898879,20751300,880887428,12672,18170496,(271116248539/118230709209923584),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem slice47_1can_ok68 : Valid slice47_1can ∧ Priced slice47_1can :=
  tested68_sound slice47_1can (by decide +kernel) (fastPoints68 slice47_1can ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem slice47_1can_cover:Covers 4 4 6 7 0 (465/64) (1979/100):=
  cover_leaf slice47_1can slice47_1can_ok68.1 slice47_1can_ok68.2
theorem coverX47_cover:Covers 4 4 6 7 0 (71/10) (1979/100):= (join slice47_0can_cover slice47_1can_cover)
