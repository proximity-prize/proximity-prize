import ProximityPrize.SubmissionBinaryLower.FourthRoofOdd49
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]

theorem power49 (T R V a b c:K[X]) (W w e d:ℕ)
    (tn:T≠0) (td:T.natDegree=d) (rd:R.natDegree≤ d)
    (vn:V≠0) (vd:V.natDegree=d+w+e)
    (wh:4*(w+e)≤ W)
    (p0:(T^4*(T*V*c).derivative).natDegree≤6*d+W)
    (p1:(T^2*(V^2*(T*V*b).derivative)).natDegree≤6*d+W)
    (p2:(V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative).natDegree≤6*d+W) :
    (T*V*c).derivative.natDegree≤2*d+W ∧
    (T*V*b).derivative.natDegree+2*(w+e)≤2*d+W ∧
    (T*V*a).derivative.natDegree+4*(w+e)≤2*d+W:=by
  have b0:(T*V*c).derivative.natDegree≤2*d+W:=by
    by_cases h : (T*V*c).derivative=0
    · simp [h]
    rw [natDegree_mul (pow_ne_zero _ tn) h,natDegree_pow] at p0
    omega
  have b1:(T*V*b).derivative.natDegree+2*(w+e)≤2*d+W:=by
    by_cases h : (T*V*b).derivative=0
    · rw [h,natDegree_zero];omega
    rw [natDegree_mul (pow_ne_zero _ tn) (mul_ne_zero (pow_ne_zero _ vn) h),
      natDegree_mul (pow_ne_zero _ vn) h,natDegree_pow,natDegree_pow] at p1
    omega
  refine ⟨b0,b1,?_⟩
  have rb:(R^2*(V^2*(T*V*b).derivative)).natDegree≤6*d+W:=by
    have l:=natDegree_mul_le (p:=R^2) (q:=V^2*(T*V*b).derivative)
    have h:=natDegree_mul_le (p:=V^2) (q:=(T*V*b).derivative)
    rw [natDegree_pow] at l h
    omega
  have rc:(R^4*(T*V*c).derivative).natDegree≤6*d+W:=by
    have l:=natDegree_mul_le (p:=R^4) (q:=(T*V*c).derivative)
    rw [natDegree_pow] at l
    omega
  have keep (x y:K[X]) (xy:(x+y).natDegree≤6*d+W) (hy:y.natDegree≤6*d+W):x.natDegree≤6*d+W:=by
    conv_lhs=>rw [←add_sub_cancel_right x y]
    exact (natDegree_sub_le _ _).trans (max_le xy hy)
  have last:=keep _ _ (keep _ _ p2 rc) rb
  by_cases h:(T*V*a).derivative=0
  · rw [h,natDegree_zero];omega
  rw [natDegree_mul (pow_ne_zero _ vn) h,natDegree_pow] at last
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
