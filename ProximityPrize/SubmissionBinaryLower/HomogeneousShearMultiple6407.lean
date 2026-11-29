import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "PP" R => Polynomial (Polynomial R)
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def changedOrdinate (r : RatFunc K) : (ContactPoly K)→+*(PP (RatFunc K)) :=
  (Polynomial.Bivariate.swap.toRingHom).comp ((shift r).comp localize)

theorem changedOrdinate_injective (r : RatFunc K) : Function.Injective (changedOrdinate r) := by
  apply Polynomial.Bivariate.swap.injective.comp
  change Function.Injective ((shift r).comp localize)
  exact (taylorEquiv _).injective.comp
    (Polynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective _ _)))

attribute [local irreducible] changedOrdinate

theorem changedOrdinate_product (r : RatFunc K) {F H : ContactPoly K}
    (f : F≠0) (h : H≠0) :
    (changedOrdinate r (F*H)).natDegree=(changedOrdinate r F).natDegree+
      (changedOrdinate r H).natDegree := by
  have ne (P : ContactPoly K) (nP : P≠0) : changedOrdinate r P≠0 := by
    intro e
    apply nP
    apply changedOrdinate_injective r
    exact e.trans (map_zero (changedOrdinate r)).symm
  rw [map_mul,natDegree_mul (ne F f) (ne H h)]

/-- Any native nonzero cofactor of a sheared source satisfies all three
reduced caps as soon as the factor has the indicated changed ordinate degree. -/
theorem bounded_native_multiple (r : RatFunc K) (w W s J : ℕ)
    {F G H : ContactPoly K} (fn : F≠0) (hn : H≠0) (prod : G=F*H)
    (fi : contactDeriv F=0) (gi : contactDeriv G=0)
    (gs : G.natDegree≤s) (gw : wdeg w G≤W)
    (fy : (changedOrdinate r F).natDegree=4)
    (gy : (changedOrdinate r G).natDegree≤J) :
    contactDeriv H=0 ∧ H.natDegree≤s-F.natDegree ∧ wdeg w H≤W-wdeg w F ∧
      (changedOrdinate r H).natDegree≤J-4 := by
  subst G
  rw [contactDeriv_mul,fi,zero_mul,zero_add] at gi
  rw [natDegree_mul fn hn] at gs
  rw [wdeg_mul w fn hn] at gw
  rw [changedOrdinate_product r fn hn,fy] at gy
  exact ⟨(mul_eq_zero.mp gi).resolve_left fn,by omega,by omega,by omega⟩

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
