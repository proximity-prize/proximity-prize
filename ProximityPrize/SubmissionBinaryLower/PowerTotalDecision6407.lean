import ProximityPrize.SubmissionBinaryLower.PowerTotalEligibility6407
import ProximityPrize.SubmissionBinaryLower.PowerTotalFamily6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6417PowerTotal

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

attribute [local irreducible] Failed Surplus

private theorem pay_or_fail {pay fails : Prop} (h : ¬fails → pay) : pay ∨ fails :=
  (Classical.em fails).elim Or.inr (fun n => Or.inl (h n))


theorem either_payment_or_failed_with_reserve {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q) ∨ Failed f := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5545500 := d.weight ▸ low.degreeHi
  have n3 : (three f).card≤22423 := by
    change count f.k 3≤22423
    rw [←(same_counts d cap).2.2.2]
    exact low.n3Cap
  exact pay_or_fail (pay:=FamilyPayment u₀ u₁ q S P Az
    (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q)) (fails:=Failed f)
    (fun ok => payment_with_denominator_reserve hq f (window.height.le.trans (by omega)) cap hi n3 S P Az native gap (surplus_of_passes hq f window d low ok))

end ProximityPrize.SubmissionBinaryLower.B6417PowerTotal
