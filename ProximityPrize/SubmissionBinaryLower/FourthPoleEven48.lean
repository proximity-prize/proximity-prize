import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Two
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
namespace Fixed
theorem dd (P:K[X]):P.derivative.derivative=0:=by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
theorem even_pow (t:K[X]) (n:ℕ):(t^(2*n)).derivative=0:=by
  rw [derivative_pow,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,
    map_zero,zero_mul,zero_mul]
theorem mod_flat (P T:K[X]) (monic:Monic T) (pd:P.derivative=0) (td:T.derivative=0):
    (P%ₘT).derivative=0:=by
  by_contra rn
  have E:T∣(P%ₘT).derivative:=by
    rw [modByMonic_eq_sub_mul_div,derivative_sub,pd,derivative_mul,td,zero_mul,zero_add,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have dn:P%ₘT≠0:=fun e=>rn (by rw [e,derivative_zero])
  have ord:=degree_modByMonic_lt P monic
  rw [degree_eq_natDegree dn,degree_eq_natDegree monic.ne_zero,Nat.cast_lt] at ord
  exact ord.not_ge ((natDegree_le_of_dvd E rn).trans
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))
def span (e:K[X]) (P:K[X]):=P+e*P.derivative
theorem span_flat (e P:K[X]) (de:e.derivative=1):(span e P).derivative=0:=by
  rw [span,derivative_add,derivative_mul,dd,de,one_mul,mul_zero,add_zero,CharTwo.add_self_eq_zero]
theorem span_dvd (e P t:K[X]) (l:ℕ) (d:t^(2*l)∣P):t^(2*l)∣span e P:=by
  obtain ⟨Q,rfl⟩:=d
  rw [span,derivative_mul,even_pow,zero_mul,zero_add]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem slice_cancel (e P t:K[X]) (l n:ℕ) (de:e.derivative=1)
    (dl:t^(2*l)∣P) (monic:Monic t)
    (test:∀i:Fin ((n-l)*t.natDegree),
      ((span e P)%ₘ(t^(2*n))).coeff (2*(l*t.natDegree+i))=0):
    t^(2*n)∣span e P:=by
  by_cases le:n≤ l
  · exact (pow_dvd_pow _ (by omega:2*n≤2*l)).trans (span_dvd e P t l dl)
  have hd:=span_dvd e P t l dl
  let R:=(span e P)%ₘ(t^(2*n))
  have mon:=monic.pow (2*n)
  have flat:R.derivative=0:=mod_flat _ _ mon (span_flat _ _ de) (even_pow _ _)
  apply (modByMonic_eq_zero_iff_dvd mon).mp
  change R=0
  by_contra rn
  have div:t^(2*l)∣R:=by
    unfold R
    rw [modByMonic_eq_sub_mul_div]
    exact dvd_sub hd (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have low:=natDegree_le_of_dvd div rn
  have high:degree R< degree (t^(2*n)):=degree_modByMonic_lt _ mon
  rw [degree_eq_natDegree rn,degree_eq_natDegree mon.ne_zero,Nat.cast_lt,natDegree_pow] at high
  rw [natDegree_pow] at low
  have eq:R.coeff R.natDegree=0:=by
    rcases (show ∃m:ℕ,R.natDegree=2*m∨R.natDegree=2*m+1 from ⟨R.natDegree/2,by omega⟩)
       with ⟨m,hm|hm⟩
    · rw [mul_assoc] at low high
      have h:m-l*t.natDegree<(n-l)*t.natDegree:=by rw [Nat.sub_mul];omega
      have e:=test ⟨_,h⟩
      change R.coeff (2*(l*t.natDegree+(m-l*t.natDegree)))=0 at e
      rwa [show 2*(l*t.natDegree+(m-l*t.natDegree))=R.natDegree by omega] at e
    · have h:=congrArg (fun Q:K[X]=>Q.coeff (2*m)) flat
      simp only [coeff_derivative,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,
        CharTwo.two_eq_zero (R:=K),zero_mul,zero_add,mul_one] at h
      rwa [hm]
  exact leadingCoeff_ne_zero.mpr rn eq
end Fixed
end
end ProximityPrize.SubmissionBinaryLower.Pole48
