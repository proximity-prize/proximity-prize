import ProximityPrize.SubmissionBinaryLower.ExteriorDispatchBounds6411
import ProximityPrize.SubmissionBinaryLower.ExteriorWitnessRows6411
import ProximityPrize.SubmissionBinaryLower.ExteriorFamilyPayment6411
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

attribute [local irreducible] NativeExteriorFactor6411 NativeExteriorSurplus6411 FamilyPayment

theorem payment_of_middle_zero_exterior6411 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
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
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (supply : tax d.D≤rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+
      (d.D.W_F-wY+1-B6407P0Profile.fitLoad d.D))
    (bad : Finset K) (badCard : bad.card≤10000000000000000*q)
    (units : ∀ t∈S,t∉bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
    (factor : ∀ tag, NativeExteriorFactor6411 (selectedPlan tag) f den rho) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  let a := nativeProfile d den.natDegree
  have k (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
  have mzero := d.generic_middle_zero clean mid
  obtain ⟨w, rem⟩ := remaining_of_middle_zero d window low s mid unpaid
  have rows : ExteriorProfileRows6411 a rho.natDegree w.point w.s2e := by
    dsimp only [a]
    rw [←stable]
    exact native_exterior_rows6411 d low geom mid s w rem tangent alphabet rho.natDegree supply
  by_cases hhi : ∃ t∈S,11500 < G_val f.WF f.k (Az t)
  · obtain ⟨t,ht,hgt⟩ := hhi
    obtain ⟨d₀⟩ := native t ht
    have qgap  := exterior_hi_gap_bound6411 d d₀ k hgt
    have igap : (5506159:ℤ)≤(d.D.W_F:ℤ)+4*d.D.n0+2*d.D.n1 := by exact_mod_cast qgap
    have pass := plan16_exterior_lower6411 a rho.natDegree w.point w.s2e rows igap
    have fac := factor true
    have rank := surplus_of_exterior_lower6411 true hq f window d k den red rho pass
    rw [show selectedPlan true=plan16 from rfl] at fac rank
    exact plan16_exterior_payment6411 hq f window mzero den red k hi (exterior_alphabet_to_model6411 d k alphabet)
      S P Az native gap rho pn away bad badCard units fac rank
  · have gap13 : ∀ t∈S,G_val f.WF f.k (Az t)≤11500 := by
      intro t ht
      by_contra hlt
      exact hhi ⟨t,ht,by omega⟩
    have pass := plan13_exterior_lower6411 a rho.natDegree w.point w.s2e rows
    have fac := factor false
    have rank := surplus_of_exterior_lower6411 false hq f window d k den red rho pass
    rw [show selectedPlan false=plan13 from rfl] at fac rank
    exact plan13_exterior_payment6411 hq f window mzero den red k hi (exterior_alphabet_to_model6411 d k alphabet)
      S P Az native gap13 rho pn away bad badCard units fac rank

#print axioms payment_of_middle_zero_exterior6411
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
