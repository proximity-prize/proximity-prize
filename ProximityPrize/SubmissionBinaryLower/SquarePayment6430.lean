import ProximityPrize.SubmissionBinaryLower.SquareProjection6430
import ProximityPrize.SubmissionBinaryLower.CrossPayment6430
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
open B6407TerminalResultant (planeMap planeValue)
open B6430ExteriorJetCap1
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

open BetaDirect6430.PayerHle2

private theorem square_pass (q : ℕ) (hq : q = 1 ∨ q = 2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht0 : 0 ≤ t) (hthi : t ≤ 357126)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hn3 : 0 ≤ n₃) (hE : 0 ≤ E) (htau0 : 0 ≤ tau)
    (h01 : n₀ + n₁ ≤ 220000) (hEn3 : E + n₃ ≤ 118000) (htau_le : tau ≤ t)
    (hineq : 261568000 < 1000*t+2208*n₀+1103*n₁-1077*n₃-112*tau) :
    AffinePass q t n₀ n₁ n₃ E f tau := by
  by_contra hfail
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · have hc := conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau0 h0
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]
  · have hc := conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau0 h1
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]
  · have hc := conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau0 h2
    linarith only [hc, hineq, hn0, hn1, hn3, hE, htau0]



variable {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {z : K}

theorem payment_of_square_beta6430 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 428582)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<60001)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (row : Square6430.BetaObjective d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  unfold Square6430.BetaObjective at row
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
  have height := window.height.le.trans (Nat.mul_le_mul_right _ (by decide : 41≤106))
  have ht := window.lower
  have eq : (three f).card = count f.k 3 := rfl
  have hpass : AffinePassFor f den.natDegree false :=
    square_pass q hq (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) row
  exact payment_6430_of_surplus hq f window.lower window.weightCap height den red cap (by omega)
    S P Az native gap (surplus_of_affine hq f window.lower height cap den red hpass)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
