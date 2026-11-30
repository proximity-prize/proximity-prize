import ProximityPrize.SubmissionBinaryLower.BetaMarkedFamily6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly B6407GradedShear
open B6407MixedTotal (three)
open B6401FactorBound (G_val)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev ordinateCap : ℕ := 20000
abbrev auxSeed (q : ℕ) : ℕ := 895180430*q
abbrev priceSeed (q : ℕ) : ℕ := 895705448*q

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base (ordinateCap+4*slopeCap) priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

def NativeSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (marks : Bool := true) : Prop :=
  SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks

noncomputable def marginAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (tau h : ℕ) (marks : Bool := true) : ℤ :=
  B6407BetaMarked.marginAtWith f tau h ordinateCap (auxSeed q) marks

theorem surplus_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) : NativeSurplus f d marks ↔ 0<marginAt f d.natDegree (seedDegree d) marks :=
  surplus_at_iff_positive f d ordinateCap (auxSeed q)

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5538540) (n3 : (three f).card≤9999)
    (nFinite : (finiteOnes f marks).card≤59999)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  exact payment_of_surplus_at f window den red cap hi n3 nFinite S P Az native gap
    ordinateCap (auxSeed q) (priceSeed q) (by decide)
    (Nat.mul_le_mul_right q (by decide)) (by simp only [auxSeed,priceSeed,slopeCap]; omega)
    (priced_check q hq) surplus

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000
