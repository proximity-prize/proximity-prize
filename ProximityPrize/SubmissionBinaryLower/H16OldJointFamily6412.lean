import ProximityPrize.SubmissionBinaryLower.H16TotalFamily6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HybridP64 (A BadOn6407)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407MixedTotal
open B6401FactorBound (G_val cLiftZ)
open B6407NativeLabelAssembly B6407HardScalarResidual

open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem old_wide_family6412 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (cap : ∀ i, f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<27000) :
    FamilyPayment u₀ u₁ q S P Az (5299500000500000000*q) ∨ Failed f := by
  classical
  by_cases fail : Failed f
  · exact Or.inr fail
  left
  by_cases nonempty : S.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    obtain ⟨d⟩ := native z hz
    exact wide_payment6412 hq f height cap hi n3 S P Az native gap _ (by omega)
      (surplus_of_passes_general hq f height d cap fail)
  · have h : S=∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,by simp [h]⟩

#print axioms old_wide_family6412

end ProximityPrize.SubmissionBinaryLower.B6407H16Total
