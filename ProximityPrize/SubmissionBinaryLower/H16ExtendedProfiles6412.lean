import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
section Merged_H16TotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412H16Total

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
  2*(16000*A+280*(regular f).card+5800*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  16000+(if i∈regular f then 280 else 0)+(if i∈three f then 5800 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 280 else 0

/-- The dimension inequality for the native mixed total-degree ticket (P64 64.8). -/
def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 983000000*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 4100 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 16280 4100 280 46200 (T+4100*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 4099 q (T-H) 46195) <
    Fintype.card (TotalSlots wY (weight f) 4100 q T 46200)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4099 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6412H16Total

end Merged_H16TotalProfiles6407
