import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
section Merged_H16TotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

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
  2*(13606*A+236*(regular f).card+3416*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  13606+(if i∈regular f then 236 else 0)+(if i∈three f then 3416 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 236 else 0

/-- The dimension inequality for the native mixed total-degree ticket (P64 64.8). -/
def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 1061143704*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3164 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 13842 3164 236 39284 (T+3164*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 3163 q (T-H) 39279) <
    Fintype.card (TotalSlots wY (weight f) 3164 q T 39284)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3163 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

end Merged_H16TotalProfiles6407
