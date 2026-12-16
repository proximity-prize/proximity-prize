import ProximityPrize.SubmissionBinaryLower.FourthRoofEven49
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]


open B6407ExteriorHasse

private theorem drop49 (x y:K[X]) (k:ℕ) (sm:(x+y).natDegree≤ k) (sy:y.natDegree≤ k) :
    x.natDegree≤ k:=by
  conv_lhs=>rw [←add_sub_cancel_right x y]
  exact (natDegree_sub_le _ _).trans (max_le sm sy)

private theorem shrink49 (T A:K[X]) (tn:T≠0) (k n m:ℕ) (ge:m≤ k)
    (bound:(T^n*A).natDegree+m≤ n*T.natDegree+k) : A.natDegree+m≤ k:=by
  by_cases z:A=0
  · rw [z,natDegree_zero];omega
  rw [natDegree_mul (pow_ne_zero _ tn) z,natDegree_pow] at bound
  omega

theorem mirror49 (T R V M₀ M₁ M₂ a b c:K[X]) (W w d:ℕ)
    (tn:T≠0) (td:T.natDegree=d) (rd:R.natDegree≤ d)
    (vn:V≠0) (vd:V.natDegree=d+w)
    (wh:4*w≤ W) (m0:M₀.natDegree≤ W)
    (p0:(T^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)).natDegree≤6*d+W)
    (p1:(R^4*(T^2*M₀)+T^2*(V^2*(M₂*V^2+(R*V*b).derivative))).natDegree≤6*d+W)
    (p2:(R^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)+R^2*(V^2*(M₂*V^2+(R*V*b).derivative))+V^4*(R*V*a).derivative).natDegree≤6*d+W) :
    (M₁*V^2+(R*V*c).derivative).natDegree≤2*d+W ∧
    (M₂*V^2+(R*V*b).derivative).natDegree+2*w≤2*d+W ∧
    (R*V*a).derivative.natDegree+4*w≤2*d+W:=by
  have a1:(R^2*M₀+M₁*V^2+(R*V*c).derivative).natDegree≤2*d+W:=by
    exact shrink49 T _ tn _ 4 0 (by omega) (by rw [td];omega)
  have a2:(V^2*(M₂*V^2+(R*V*b).derivative)).natDegree≤4*d+W:=by
    have e:(R^4*(T^2*M₀)).natDegree≤6*d+W:=by
      have l:=natDegree_mul_le (p:=R^4) (q:=T^2*M₀)
      have t:=natDegree_mul_le (p:=T^2) (q:=M₀)
      rw [natDegree_pow] at l t
      omega
    rw [add_comm] at p1
    have b2:=drop49 _ _ _ p1 e
    exact shrink49 T _ tn _ 2 0 (by omega) (by rw [td];omega)
  have a3:(V^4*(R*V*a).derivative).natDegree≤6*d+W:=by
    rw [add_comm] at p2
    apply drop49 _ _ _ p2
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
    exact natDegree_mul_le.trans (by rw [natDegree_pow];omega)
  refine ⟨?_,?_,?_⟩
  · rw [add_assoc,add_comm] at a1
    exact drop49 _ _ _ a1 (natDegree_mul_le.trans (by rw [natDegree_pow];omega))
  · by_cases z:(M₂*V^2+(R*V*b).derivative)=0
    · rw [z,natDegree_zero];omega
    rw [natDegree_mul (pow_ne_zero _ vn) z,natDegree_pow] at a2
    omega
  by_cases z:(R*V*a).derivative=0
  · rw [z,natDegree_zero];omega
  rw [natDegree_mul (pow_ne_zero _ vn) z,natDegree_pow] at a3
  omega

theorem mirror_grade49 (T R V M a b:K[X]) (W w e d L s:ℕ)
    (tn:T≠0) (td:T.natDegree=d) (rd:R.natDegree≤ d)
    (vn:V≠0) (vd:V.natDegree=d+w+e)
    (an:a≠0) (ad:a.natDegree+4*(w+e)+w+s≤ W+1) (bd:b.natDegree+L+w+s≤ W+1)
    (low:L+2*(w+e)≤ W)
    (tl:(T*V*b).derivative.natDegree+L≤2*d+W)
    (tz:(T*V*a).derivative.natDegree+4*(w+e)≤2*d+W)
    (rz:(R*V*a).derivative.natDegree+4*(w+e)≤2*d+W)
    (rl:(M*V^2+(R*V*b).derivative).natDegree+L≤2*d+W) :
    M.natDegree+L+2*(w+e)+a.natDegree+4*(w+e)+w+s≤2*W+1:=by
  by_cases h:M=0
  · rw [h,natDegree_zero];omega
  have id:T*a*(M*V^2)=T*a*(M*V^2+(R*V*b).derivative)+
      T*b*(R*V*a).derivative+R*a*(T*V*b).derivative+R*b*(T*V*a).derivative:=by
    simp only [derivative_mul]
    linear_combination -(T*a*b*R.derivative*V+T*a*b*R*V.derivative+
      T*a*R*V*b.derivative+T*b*R*V*a.derivative+R*a*b*T.derivative*V+
      R*a*b*T*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
  have up:(T*a*(M*V^2)).natDegree+L+4*(w+e)+w+s≤3*d+2*W+1:=by
    rw [id]
    have tt (q p r:K[X]):(q*p*r).natDegree≤ q.natDegree+p.natDegree+r.natDegree:=
      natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
    have l:=(natDegree_add_le (T*a*(M*V^2+(R*V*b).derivative)+
      T*b*(R*V*a).derivative+R*a*(T*V*b).derivative) (R*b*(T*V*a).derivative)).trans
      (max_le_max ((natDegree_add_le _ _).trans
        (max_le_max ((natDegree_add_le _ _).trans
          (max_le_max (tt _ _ _) (tt _ _ _))) (tt _ _ _))) (tt _ _ _))
    omega
  rw [natDegree_mul (mul_ne_zero tn an) (mul_ne_zero h (pow_ne_zero _ vn)),
    natDegree_mul tn an,natDegree_mul h (pow_ne_zero _ vn),natDegree_pow] at up
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
