import ProximityPrize.SubmissionBinaryLower.NativeReceiverPencil6411
import Mathlib.LinearAlgebra.Lagrange
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T : Type*} [Field F] [Field T]

/-- A common X-divisor observed on enough labels persists at every label, including exceptional labels. -/
theorem divisor_interpolate (ι : F →+* T) (A : F[X][X]) (g : T[X]) (s : Finset F)
    (short : ∀ n : ℕ, (A.coeff n).natDegree<s.card)
    (good : ∀ z∈s, g ∣ (A.map (evalRingHom z)).map ι) (t : F) :
    g ∣ (A.map (evalRingHom t)).map ι := by
  classical
  have interp (n:ℕ) := Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short n))
  have e : (A.map (evalRingHom t)).map ι =
      ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι := by
    ext n
    have h := congrArg (fun p:F[X] => ι (p.eval t)) (interp n)
    simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
    simp only [Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
    simpa only [mul_comm] using h
  rw [e]
  apply Finset.dvd_sum
  intro z hz
  exact dvd_mul_of_dvd_right (good z hz) _

/-- A cubical divisor excludes two copies from the degree available to the logarithmic denominator. -/
theorem cubic_den_log_budget [CharP F 2] [CharP T 2] (ι : F →+* T) (a : F[X])
    (an : a≠0) (d : T[X]) (cube : d^3∣a.map ι) :
    2*d.natDegree+(B6407ScaledShearPullback.denominator a).natDegree ≤ a.natDegree := by
  let g := EuclideanDomain.gcd a a.derivative
  have ag : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun eg => an (by simpa [eg] using ag)
  have τn := (B6407ScaledShearPullback.denominator_nonzero_and_relation a an).1
  have dg : g*B6407ScaledShearPullback.denominator a=a := EuclideanDomain.mul_div_cancel' gn ag
  obtain ⟨r,div⟩ := cube
  have qa : d^2 ∣ a.map ι := ⟨d*r,by rw [div]; ring⟩
  have qd : d^2 ∣ (a.map ι).derivative := by
    rw [div,derivative_mul,derivative_pow]
    exact ⟨C (3:T)*d.derivative*r+d*r.derivative,by ring⟩
  have e := congrArg (Polynomial.map ι) (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
  simp only [Polynomial.map_add, Polynomial.map_mul, ←derivative_map] at e
  change g.map ι=_ at e
  have sq : d^2 ∣ g.map ι := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left qd _)
  have bd := natDegree_le_of_dvd sq ((Polynomial.map_ne_zero_iff ι.injective).mpr gn)
  rw [natDegree_pow,natDegree_map] at bd
  have gs := congrArg natDegree dg
  rw [natDegree_mul gn τn] at gs
  omega

#print axioms divisor_interpolate
#print axioms cubic_den_log_budget
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
