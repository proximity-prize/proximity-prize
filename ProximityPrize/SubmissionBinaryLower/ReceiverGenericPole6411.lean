import ProximityPrize.SubmissionBinaryLower.NativeReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

/-- Spatial divisibility at enough distinct labels over F descends to the polynomial family itself,
with the seed an indeterminate over L. -/
theorem generic_divisor_interpolate6411 {F L : Type*} [Field F] [Field L]
    (ι : F→+*L) (A : F[X][X]) (g : L[X]) (s : Finset F)
    (short : ∀ i : ℕ, (A.coeff i).natDegree<s.card)
    (good : ∀ z∈s,g ∣ (A.map (evalRingHom z)).map ι) :
    g.map (C : L→+*L[X]) ∣ A.map (Polynomial.mapRingHom ι) := by
  classical
  let B (z:F) := ((A.map (evalRingHom z)).map ι).map (C : L→+*L[X])
  let w (z:F) := (Lagrange.basis s id z).map ι
  have identity : A.map (Polynomial.mapRingHom ι) = ∑ z∈s, C (w z)*B z := by
    apply Polynomial.ext
    intro i
    have h := congrArg (Polynomial.map ι)
      (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
        (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short i)))
    simp only [Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
    simp only [Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
      B,w,Polynomial.coe_evalRingHom]
    simpa only [mul_comm] using h
  rw [identity]
  apply Finset.dvd_sum
  intro z hz
  exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C : L→+*L[X])) (good z hz)) _

/-- An odd unreduced multiplicity of a polynomial family forces every logarithmic denominator
satisfying the derivative relation to vanish at that spatial point. -/
theorem log_relation_at_odd6411 {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    (a d r : R[X]) (x:R) (m:ℕ) (odd:m%2=1)
    (ar:a=(X-C x)^m*r) (rx:r.eval x≠0)
    (relation:d*a.derivative=d.derivative*a) : d.eval x=0 := by
  have n : m=m-1+1:=by omega
  let t : R[X] := X-C x
  have dt : t.derivative=1 := by simp [t,derivative_sub]
  have tz : t.eval x=0:=by simp [t]
  have tn : t≠0:= X_sub_C_ne_zero x
  have cast : (m:R[X])=1 := by rw [CharP.cast_eq_mod _ 2,odd,Nat.cast_one]
  change a=t^m*r at ar
  have fact : t^m=t^(m-1)*t := by rw [←pow_succ];congr 1
  have da : a.derivative=t^(m-1)*(r+t*r.derivative) := by
    rw [ar,derivative_mul,derivative_pow,dt,mul_one,map_natCast,cast,one_mul,fact]
    ring
  rw [da,ar,fact] at relation
  have short : d*(r+t*r.derivative)=d.derivative*(t*r) := by
    apply mul_left_cancel₀ (pow_ne_zero (m-1) tn)
    linear_combination relation
  have e := congrArg (Polynomial.eval x) short
  simp only [eval_mul,eval_add,tz,zero_mul,add_zero,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_right rx

#print axioms generic_divisor_interpolate6411
#print axioms log_relation_at_odd6411
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
