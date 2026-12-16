import ProximityPrize.SubmissionBinaryLower.ReceiverExteriorCount6411
import ProximityPrize.SubmissionBinaryLower.NativeReceiverPencilFull6411
import ProximityPrize.SubmissionBinaryLower.NativeReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L : Type*} [Field L] [CharP L 2]

private lemma mul_orders (x:L) (p:L[X]) (pn:p≠0) (k:ℕ) :
    (p^k).rootMultiplicity x=k*p.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]

private theorem order_derivative (x:L) (p:L[X]) (dn:p.derivative≠0) :
    p.rootMultiplicity x≤p.derivative.rootMultiplicity x+1 := by
  have pn : p≠0 := fun eq => dn (by simp [eq])
  by_cases h : p.rootMultiplicity x%2=1
  · have d := (derivative_local_orders x p pn).1 h; omega
  · have d := (derivative_local_orders x p pn).2 (by omega)
    have e := (le_rootMultiplicity_iff dn).mpr d
    omega

/-- At a root of the fixed denominator, a label with no cancellation has a prescribed lower
valuation even when the free native coefficient vanishes. -/
theorem generic_pole_order6411 (a c N b d u : L[X]) (μ x : L) (hn : μ≠0)
    (an : a≠0) (dn : d≠0) (dx : d.eval x=0) (cop : IsCoprime d u)
    (der : C μ*b^4=(a^3*(N*c)).derivative) (rep : u*a=d*b) :
    4*d.rootMultiplicity x ≤ a.rootMultiplicity x+1 := by
  have ux : u.eval x≠0 := by
    intro v
    obtain ⟨r,s,h⟩:=cop
    have e := congrArg (eval x) h
    simp only [eval_add,eval_mul,eval_one,dx,v,mul_zero,zero_add] at e
    exact zero_ne_one e
  have un:u≠0:=fun z => ux (by simp [z])
  have bn:b≠0:=by
    intro z
    apply mul_ne_zero un an
    rw [rep,z,mul_zero]
  have cd : C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)
  have Qd : (a^3*(N*c)).derivative≠0 := der ▸ cd
  have Qn : a^3*(N*c)≠0 := fun hz => Qd (by rw [hz,derivative_zero])
  have dh := order_derivative x _ Qd
  have e := congrArg (Polynomial.rootMultiplicity x) der
  rw [rootMultiplicity_mul cd,rootMultiplicity_C,zero_add,mul_orders _ _ bn] at e
  rw [rootMultiplicity_mul Qn,mul_orders _ _ an] at dh
  have re := congrArg (Polynomial.rootMultiplicity x) rep
  rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_eq_zero ux,zero_add,
    rootMultiplicity_mul (mul_ne_zero dn bn)] at re
  omega

/-- A single exterior anchor with odd order forces the same multiplicity lower bound at
every cancellation-free label, independent of any zeros of the ordinate there. -/
theorem anchor_pole_persists6411 (a c N b d u a' c' b' u' : L[X]) (μ x : L)
    (hn : μ≠0) (an : a≠0) (dn : d≠0) (hx : N.eval x≠0) (cx : c.eval x≠0)
    (odd : a.rootMultiplicity x%2=1) (der : C μ*b^4=(a^3*(N*c)).derivative)
    (rep : u*a=d*b) (an' : a'≠0) (cop : IsCoprime d u')
    (der' : C μ*b'^4=(a'^3*(N*c')).derivative) (rep' : u'*a'=d*b') :
    (X-C x)^a.rootMultiplicity x ∣ a' := by
  obtain ⟨dx,eq⟩ := receiver_odd_exterior_pole a c N b d u μ x hn an dn hx cx odd der rep
  have bo : b≠0:=by
    intro bz
    rw [bz,rootMultiplicity_zero] at eq
    omega
  have un : u≠0 := by
    intro uz
    rw [uz,zero_mul] at rep
    exact mul_ne_zero dn bo rep.symm
  have eq' := congrArg (Polynomial.rootMultiplicity x) rep
  rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bo)] at eq'
  have p := generic_pole_order6411 a' c' N b' d u' μ x hn an' dn dx cop der' rep'
  apply (le_rootMultiplicity_iff an').mp
  omega

#print axioms generic_pole_order6411
#print axioms anchor_pole_persists6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
