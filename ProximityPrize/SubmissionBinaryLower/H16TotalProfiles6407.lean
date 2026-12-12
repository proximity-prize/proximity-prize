import ProximityPrize.SubmissionBinaryLower.NativeNonescapeProtocol6407
import ProximityPrize.SubmissionBinaryLower.MixedTotalInterpolation6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedCapture6407
set_option Elab.async false

-- merged module MixedTotalProfiles6407
section Merged_MixedTotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ ¬ exceptional f i

noncomputable def three {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=3

noncomputable def weight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(2891*A+234*(regular f).card+1484*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  2891+(if i∈regular f then 234 else 0)+(if i∈three f then 1484 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 234 else 0

/-- The dimension inequality for the native mixed total-degree ticket. -/
def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 54110776*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 646 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3125 646 234 8339 (T+646*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 645 q (T-H) 8334) <
    Fintype.card (TotalSlots wY (weight f) 646 q T 8339)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 645 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal

end Merged_MixedTotalProfiles6407

-- merged module H16TotalProfiles6407
section Merged_H16TotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407HybridP64 (A linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

open B6407MixedTotal (regular three)

noncomputable def weight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(3000*A+80*(regular f).card+1050*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000+(if i∈regular f then 80 else 0)+(if i∈three f then 1050 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 80 else 0

/-- The dimension inequality for the native mixed total-degree ticket (P64 64.08). -/
def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 1000000000*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 520 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3080 520 80 8600 (T+520*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 519 q (T-H) 8595) <
    Fintype.card (TotalSlots wY (weight f) 520 q T 8600)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 519 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6407H16Total

end Merged_H16TotalProfiles6407
