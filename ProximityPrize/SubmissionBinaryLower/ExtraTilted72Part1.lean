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
def slice45_0can:Plan:=⟨(631/50),(1645/128),2,10,10,10,11,12,1,96264411,13475828,903767641,1000000000,3524099995392,(130050467211/17328805630705664),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem slice45_0can_ok68 : Valid slice45_0can ∧ Priced slice45_0can :=
  tested68_sound slice45_0can (by decide +kernel) (fastPoints68 slice45_0can ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem slice45_0can_cover:Covers 10 10 11 12 1 (631/50) (1645/128):=
  cover_leaf slice45_0can slice45_0can_ok68.1 slice45_0can_ok68.2
def slice45_1can:Plan:=⟨(1645/128),(6697/512),2,10,10,10,11,12,1,95785181,13715443,900426538,1000000000,3524099995392,(2725608570181/362559612483796992),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem slice45_1can_ok68 : Valid slice45_1can ∧ Priced slice45_1can :=
  tested68_sound slice45_1can (by decide +kernel) (fastPoints68 slice45_1can ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem slice45_1can_cover:Covers 10 10 11 12 1 (1645/128) (6697/512):=
  cover_leaf slice45_1can slice45_1can_ok68.1 slice45_1can_ok68.2
def slice45_2can:Plan:=⟨(6697/512),(6809/512),2,10,10,10,11,12,1,95326429,13944819,897110047,1000000000,3524099995392,(4072032074933/541836325234409472),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem slice45_2can_ok68 : Valid slice45_2can ∧ Priced slice45_2can :=
  tested68_sound slice45_2can (by decide +kernel) (fastPoints68 slice45_2can ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem slice45_2can_cover:Covers 10 10 11 12 1 (6697/512) (6809/512):=
  cover_leaf slice45_2can slice45_2can_ok68.1 slice45_2can_ok68.2
def slice45_3can:Plan:=⟨(6809/512),(229637897/16777200),0,6,10,10,11,12,1,70898879,14352369,1070617197,1000000000,1823636362752,(271116248539/143695807739068416),⟨262073864,29119319,29119319,0,0,107007576,0,8917298⟩⟩
private theorem slice45_3can_ok68 : Valid slice45_3can ∧ Priced slice45_3can :=
  tested68_sound slice45_3can (by decide +kernel) (fastPoints68 slice45_3can ⟨0,0,107007576,0,0⟩ ⟨29119319,0,107007576,0,0⟩ (by decide +kernel))
theorem slice45_3can_cover:Covers 10 10 11 12 1 (6809/512) (229637897/16777200):=
  cover_leaf slice45_3can slice45_3can_ok68.1 slice45_3can_ok68.2
theorem coverX45_cover:Covers 10 10 11 12 1 (631/50) (229637897/16777200):= (join (join slice45_0can_cover slice45_1can_cover) (join slice45_2can_cover slice45_3can_cover))
