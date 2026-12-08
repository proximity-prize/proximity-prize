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

abbrev ordinateCap : ℕ := B6407BetaMarked.ordinateCap
abbrev auxSeed (q : ℕ) : ℕ := B6407BetaMarked.auxSeed q
abbrev priceSeed (q : ℕ) : ℕ := B6407BetaMarked.priceSeed q

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base (ordinateCap+4*slopeCap) priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true :=
  B6407BetaMarked.priced_check q hq

def NativeSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (marks : Bool := true) : Prop :=
  B6407BetaMarked.NativeSurplus f d marks

noncomputable def marginAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (tau h : ℕ) (marks : Bool := true) : ℤ :=
  B6407BetaMarked.marginAt f tau h marks

theorem surplus_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) : NativeSurplus f d marks ↔ 0<marginAt f d.natDegree (seedDegree d) marks :=
  B6407BetaMarked.surplus_iff_positive f d

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤10999)
    (nFinite : (finiteOnes f marks).card≤65399)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) :=
  B6407BetaMarked.payment_of_native_surplus hq f window den red cap hi n3 nFinite S P Az native gap surplus

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked.J20000
