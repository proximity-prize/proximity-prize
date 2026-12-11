import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.H16ExtendedDecision6412
import ProximityPrize.SubmissionBinaryLower.H16FlatDecision6412
import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.H16FlatFailure6412
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def EncodedPass (wf n₀ n₁ n₃ e : ℤ) : Prop :=
  B6412H16Total.EncodedPass wf n₀ n₁ n₃ e ∨ B6412FlatH16Total.EncodedPass wf n₀ n₁ n₃ e

def Failed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  B6412H16Total.Failed f ∧ B6412FlatH16Total.Failed f

theorem either_payment_or_failed_with_reserve {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q) ∨ Failed f := by
  rcases B6412H16Total.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with paid|h
  · exact Or.inl paid
  rcases B6412FlatH16Total.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with paid|hh
  · exact Or.inl paid
  exact Or.inr ⟨h, hh⟩
theorem failed_at_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D) := by
  exact fun h => h.elim (B6412H16Total.failed_at_native d low failed.1) (B6412FlatH16Total.failed_at_native d low failed.2)
#print axioms either_payment_or_failed_with_reserve
end ProximityPrize.SubmissionBinaryLower.B6410H16Total
