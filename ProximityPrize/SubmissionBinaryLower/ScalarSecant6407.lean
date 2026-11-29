import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.P64Frobenius
import Mathlib.Algebra.Polynomial.Taylor
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarSecant

open Polynomial B6401ContactKerD B6401QuotInterp

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [CharP K 2]

theorem eval_linear (F : ContactPoly K) (linear : F.natDegree≤1) (P : K[X]) :
    evalContact F P=(F.coeff 0).eval P + (F.coeff 1).eval P*P.derivative := by
  have e : F=C (F.coeff 0)+C (F.coeff 1)*(Polynomial.X : ContactPoly K) := by
    ext i
    rcases i with _|(_|i)
    · simp [coeff_mul_X]
    · simp [coeff_mul_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i+2)]
      simp [coeff_mul_X]
  conv => lhs; rw [e]
  simp [evalContact]

theorem contact_coefficients (F : ContactPoly K) (linear : F.natDegree≤1)
    (inv : contactDeriv F=0) :
    (F.coeff 1).derivative=0 ∧ (F.coeff 0).derivative=dXPoly (F.coeff 1) := by
  have one := congrArg (fun f : ContactPoly K => f.coeff 1) inv
  have two := congrArg (fun f : ContactPoly K => f.coeff 2) inv
  rw [coeff_contactDeriv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < 2)] at two
  have hz : (F.coeff 1).derivative=0 := by
    simpa [B6401ContactKerD.dXBi] using two
  refine ⟨hz,?_⟩
  rw [coeff_contactDeriv,coeff_zero] at one
  have same : dXBi (F.coeff 1)=dXPoly (F.coeff 1) := by
    ext j
    rw [coeff_dXBi,coeff_dXPoly]
  simp only [one_ne_zero,if_false,Nat.sub_self,same] at one
  have neg_two (p : BiPoly K) : -p=p := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [←two_mul]
    have hz : (2 : BiPoly K)=0 := CharP.cast_eq_zero (BiPoly K) 2
    rw [hz,zero_mul]
  calc
    (F.coeff 0).derivative = -dXPoly (F.coeff 1) := by linear_combination one
    _ = dXPoly (F.coeff 1) := neg_two _








end ProximityPrize.SubmissionBinaryLower.B6407ScalarSecant
