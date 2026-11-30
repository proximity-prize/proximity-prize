import ProximityPrize.SubmissionBinaryLower.ZeroMiddleFinalFiveSupply6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridNativeAffine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6407GradedShear
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The clean zero-middle representative pays by one of the two genuine
hybrid tickets. Native Table 4A and the checked nine arithmetic sums exclude
failure of both, without a geometry coverage premise. -/
theorem payment_of_middle_zero {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤20999)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤59999)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  let a := nativeProfile d den.natDegree
  have k (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have mzero := d.generic_middle_zero clean mid
  by_cases pass13 : LowerPass false a
  · exact plan13_payment hq f window mzero den red S P Az native (surplus_of_lower false hq f window d k den red pass13)
  by_cases pass16 : LowerPass true a
  · exact plan16_payment hq f window mzero den red S P Az native (surplus_of_lower true hq f window d k den red pass16)
  obtain ⟨w,rem⟩ := remaining_of_middle_zero d window low s mid unpaid
  have phys : rationalize a=physicalProfile d.D := by
    simp only [rationalize,a,nativeProfile,physicalProfile,stable,exceptional,finiteOnes,Int.cast_natCast]
  have one := fail13 a pass13
  have two := fail16 a pass16
  rw [phys] at one two
  exact (impossible (physicalProfile d.D) w.point
    (common_of_witness d low geom mid s w rem tangent alphabet) one two).elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
