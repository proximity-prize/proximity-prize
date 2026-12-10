import ProximityPrize.SubmissionBinaryLower.ExteriorNativePackage6411
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeDispatch6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6407GradedShear B6407MixedTotal
open B6401QuotInterp B6401ContactKerD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem small_exterior_payment6411 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→K[X]} {Az : K→Finset I} (small : S.card≤1000000) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  refine ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,?_⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  exact small.trans (by rcases hq with rfl|rfl <;> decide)

attribute [local irreducible] NativeExteriorFactor6411 NativeExteriorSurplus6411 FamilyPayment

theorem payment_of_middle_zero_package6411 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1=0) (clean : MiddleStable f z)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D=den.natDegree)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤31829)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤88841)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (package : 1000000<S.card → NativeExteriorPackage6411 f den S P d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  by_cases large : 1000000<S.card
  · obtain ⟨rho,pn,away,supply,bad,badCard,units,factor⟩ := package large
    exact payment_of_middle_zero_exterior6411 hq f window geom S P Az native gap d low s mid clean den red
      stable tangent alphabet unpaid rho pn away supply bad badCard units factor
  · exact small_exterior_payment6411 hq (by omega)

#print axioms payment_of_middle_zero_package6411
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
