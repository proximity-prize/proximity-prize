import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
section Merged_H16TotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412FlatH16Total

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
  2*(21751*A+204*(regular f).card+8444*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  21751+(if i∈regular f then 204 else 0)+(if i∈three f then 8444 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 204 else 0

/-- The dimension inequality for the native mixed total-degree ticket (P64 64.8). -/
def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 2202317541*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 1801 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 21955 1801 204 62080 (T+1801*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 1800 q (T-H) 62075) <
    Fintype.card (TotalSlots wY (weight f) 1801 q T 62080)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1800 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6412FlatH16Total

end Merged_H16TotalProfiles6407
