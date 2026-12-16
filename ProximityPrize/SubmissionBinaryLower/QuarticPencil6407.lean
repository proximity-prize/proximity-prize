import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorRootCount6407
import Mathlib.RingTheory.EuclideanDomain
set_option Elab.async false

-- merged module ZeroMiddleDenominator6407
section Merged_ZeroMiddleDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

/-- The received congruences kill the second-order operator globally. -/
theorem operator_zero {I : Type*} [Fintype I] (x : I↪K) (y : I→ K)
    (a c M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (kDeg : κ.natDegree≤0)
    (localCube : ∀ i,(X-C (x i))^3∣a*(C (y i))^4+c)
    (dom : ∀ i,M.eval (x i)=0)
    (degree : 2*a.natDegree+M.natDegree+c.natDegree<4*Fintype.card I) :
    op a κ (M*c)=0 := by
  classical
  let u (i : I) := X-C (x i)
  have atNode (i : I) : (u i)^4∣op a κ (M*c) := by
    have Md : u i∣M := dvd_iff_isRoot.mpr (dom i)
    have mult : (u i)^4∣M*(a*(C (y i))^4+c) := by
      rw [show (u i)^4=u i*(u i)^3 by ring]
      exact mul_dvd_mul Md (localCube i)
    have kill := op_fourth_dvd a κ (u i) _ mult
    rw [show M*(a*(C (y i))^4+c)=(C (y i))^4*(a*M)+M*c by ring,
      op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ hκ,
      mul_zero,zero_add] at kill
    exact kill
  have prod : (∏ i : I,(u i)^4)∣op a κ (M*c) := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ diff
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => diff (x.injective e))))).pow
    · intro i _
      exact atNode i
  by_contra nonzero
  have dg := natDegree_le_of_dvd prod nonzero
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at dg
  simp only [u,natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at dg
  have bd := op_degree a κ (M*c) _ (M.natDegree+c.natDegree) le_rfl kDeg natDegree_mul_le
  omega




end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

end Merged_ZeroMiddleDenominator6407

-- merged module QuarticPencil6407
section Merged_QuarticPencil6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

noncomputable def numerator (a b c d p : R[X]) : R[X] := a*p^4+b*p^2*d^2+c*d^4




private theorem derivative_sq (p : R[X]) : (p^2).derivative=0 := by
  rw [pow_two,derivative_mul,mul_comm p p.derivative]
  exact CharTwo.add_self_eq_zero _

private theorem derivative_four (p : R[X]) : (p^4).derivative=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,derivative_sq]



end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

end Merged_QuarticPencil6407
