import ProximityPrize.SubmissionBinaryLower.BetaMarkedNativeAffine6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedFamily6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly B6407GradedShear
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6401FactorBound (G_val)
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem regular_only_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (paid : AffinePassFor f den.natDegree false) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
  have n3 : (three f).card≤10999 := by
    change count f.k 3≤10999
    rw [←(same_counts d cap).2.2.2]
    exact low.n3Cap
  have empty : (finiteOnes f false).card≤65399 := by simp [finiteOnes]
  exact payment_of_native_surplus (marks:=false) hq f window den red cap hi n3 empty S P Az native gap
    (surplus_of_affine hq f window d cap den red paid)

theorem regular_only_pass_iff {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) :
    AffinePassFor f tau false ↔
      AffinePass ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
        (B6407H16Total.exceptionalCount f) 0 tau := by
  simp only [AffinePassFor,finiteOnes,Bool.false_eq_true,ite_false,Finset.card_empty,Nat.cast_zero]

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
