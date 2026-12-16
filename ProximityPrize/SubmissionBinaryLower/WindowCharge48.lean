import ProximityPrize.SubmissionBinaryLower.TailPayer47
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

abbrev coreBudget6430 (q : ℕ) :=
  5640000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q

variable {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {z : K}

theorem window_charge6430 (window : ResidualWindow f) :
    exceptionalCount f + 3 * (three f).card ≤ 183617 := by
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (B6407LabelFibre.exceptional f)
  have e : B.filter (B6407LabelFibre.exceptional f) = B6407LabelAlphabet.exceptions f := by
    unfold B B6407LabelAlphabet.exceptions
    rw [Finset.filter_filter]
  have r : B.filter (fun i => ¬ B6407LabelFibre.exceptional f i) = regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  rw [e,r] at eq
  have he : exceptionalCount f = B.card - (regular f).card := rfl
  have h := window.charge
  change (B6407LabelAlphabet.exceptions f).card + 3 * (three f).card < 183618 at h
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
