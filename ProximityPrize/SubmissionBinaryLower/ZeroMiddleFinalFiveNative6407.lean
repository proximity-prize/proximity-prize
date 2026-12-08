import ProximityPrize.SubmissionBinaryLower.ZeroMiddleFinalFiveSupply6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridNativeAffine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6407GradedShear B6407MixedTotal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem alphabet_to_model {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤65399) :
    (ex1 f).card+2*(ex2 f).card+6*(three f).card≤65399 := by
  have h1 : (ex1 f).card=finiteOnes d.D := by
    have b : B6407BetaMarked.finiteOnes f=ex1 f := by simp only [B6407BetaMarked.finiteOnes,ex1,ite_true]
    exact (congrArg Finset.card (b.symm.trans (native_representative_marker_sites d).1.symm))
  have h2 : (ex2 f).card=exceptional d.D := by
    have c4 := (class_counts f cap).2.2.2.2.1
    have eqEx := B6407H16Total.exceptional_eq_native d
    have e2eq : ex2 f=classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := cap i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass,h,e]
    rw [e2eq]
    exact c4.trans eqEx
  have h3 : (three f).card=d.D.n3 := by
    change B6407GateOrdinary.count f.k 3=d.D.n3
    exact (B6407GateOrdinary.same_counts d cap).2.2.2.symm
  rw [h1,h2,h3]
  exact alphabet

/-- The clean zero-middle representative pays by the P64 hybrid ticket.
Native Table 4A and the checked arithmetic sums exclude failure without
a geometry coverage premise. -/
theorem payment_of_middle_zero {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤23699)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤65399)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  let a := nativeProfile d den.natDegree
  have k (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
  have mzero := d.generic_middle_zero clean mid
  by_cases pass13 : LowerPass false a
  · exact plan13_payment hq f window mzero den red k hi (alphabet_to_model d k alphabet) S P Az native gap
      (surplus_of_lower false hq f window d k den red pass13)
  by_cases pass16 : LowerPass true a
  · exact plan16_payment hq f window mzero den red k hi (alphabet_to_model d k alphabet) S P Az native gap
      (surplus_of_lower true hq f window d k den red pass16)
  obtain ⟨w,rem⟩ := remaining_of_middle_zero d window low s mid unpaid
  have phys : rationalize a=physicalProfile d.D := by
    simp only [rationalize,a,nativeProfile,physicalProfile,stable,exceptional,finiteOnes,Int.cast_natCast]
  have one := fail13 a pass13
  have two := fail16 a pass16
  rw [phys] at one two
  exact (impossible (physicalProfile d.D) w.point
    (common_of_witness d low geom mid s w rem tangent alphabet) one two).elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
