import ProximityPrize.SubmissionBinaryLower.ReceiverExterior6411
import ProximityPrize.SubmissionBinaryLower.NativePlaceDerivative6407
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L : Type*} [Field L] [CharP L 2]

private theorem ordPower (x:L) (p:L[X]) (pn:p≠0) (k:ℕ) :
    (p^k).rootMultiplicity x=k*(p.rootMultiplicity x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]

/-- Every odd exterior pole with nonvanishing slope constant is a pole of the shared receiver.
The exact order of the unreduced receiver numerator is also determined. -/
theorem receiver_odd_exterior_pole (a c N b d u : L[X]) (μ x : L) (hn : μ≠0)
    (an : a≠0) (dn : d≠0) (hx : N.eval x≠0) (cx : c.eval x≠0)
    (odd : a.rootMultiplicity x%2=1)
    (m : C μ*b^4=(a^3*(N*c)).derivative) (rep : u*a=d*b) :
    d.eval x=0 ∧ 4*b.rootMultiplicity x+1=3*a.rootMultiplicity x := by
  have cn : c≠0 := fun hz => cx (by simp [hz])
  have Nn : N≠0 := fun hz => hx (by simp [hz])
  let Q := a^3*(N*c)
  have Qn : Q≠0 := mul_ne_zero (pow_ne_zero _ an) (mul_ne_zero Nn cn)
  have od : Q.rootMultiplicity x=3*a.rootMultiplicity x := by
    dsimp only [Q]
    rw [rootMultiplicity_mul Qn,rootMultiplicity_mul (mul_ne_zero Nn cn),ordPower _ _ an,
      rootMultiplicity_eq_zero cx,rootMultiplicity_eq_zero hx,zero_add,add_zero]
  obtain ⟨neq,dord⟩ := (derivative_local_orders x Q Qn).1 (by rw [od]; omega)
  have bn : b≠0 := fun hz => neq (by rw [←m,hz,zero_pow (by decide),mul_zero])
  have un : u≠0 := by
    intro hz
    rw [hz,zero_mul] at rep
    exact mul_ne_zero dn bn rep.symm
  have h := congrArg (Polynomial.rootMultiplicity x) m
  change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)),
      rootMultiplicity_C,zero_add,ordPower _ _ bn,dord,od] at h
  have count := congrArg (Polynomial.rootMultiplicity x) rep
  rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bn)] at count
  constructor
  · by_contra none
    rw [rootMultiplicity_eq_zero none] at count
    omega
  · omega

#print axioms receiver_odd_exterior_pole
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
