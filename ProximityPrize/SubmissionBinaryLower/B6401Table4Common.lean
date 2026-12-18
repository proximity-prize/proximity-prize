import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
/-! Coefficient lemmas for substitution of X² from the original Table 4 proof. -/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Table4Common
open Polynomial
local notation (priority := high) "X" => Polynomial.X
lemma comp_X_sq_coeff_even {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw [add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw [monomial_comp, ← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   ·subst h;simp
   ·have h2:2*m≠2*n:=by omega
    simp [h,h2]
lemma comp_X_sq_coeff_odd {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw [add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw [monomial_comp, ← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
   have h:2*m≠2*n+1:=by omega
   simp [h]
lemma comp_X_sq_eq_zero_iff {R:Type*} [CommRing R] (p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 ·intro h;ext n
  have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
  rw [comp_X_sq_coeff_even,coeff_zero] at this
  exact this
 ·rintro rfl;simp
end B6401Table4Common
end ProximityPrize.SubmissionBinaryLower
