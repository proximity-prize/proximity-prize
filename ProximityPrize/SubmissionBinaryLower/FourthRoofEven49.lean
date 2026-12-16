import ProximityPrize.SubmissionBinaryLower.FourthRoofExtra49
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]

include K in
theorem evenSix49 (V:Finset K) (card:7≤ V.card) (H:ℕ)
    (a b c d e f g:K[X])
    (small:∀z∈V,(a+C z*b+C (z^2)*c+C (z^3)*d+C (z^4)*e+C (z^5)*f+C (z^6)*g).natDegree≤ H):
    c.natDegree≤ H ∧ e.natDegree≤ H ∧ g.natDegree≤ H:=by
  suffices hh : ∀j,H< j→ c.coeff j=0 ∧ e.coeff j=0 ∧ g.coeff j=0 by
    exact ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).1,
      natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.1,
      natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.2⟩
  intro j hj
  let p:=C (a.coeff j)+C (b.coeff j)*X+C (c.coeff j)*X^2+C (d.coeff j)*X^3+
    C (e.coeff j)*X^4+C (f.coeff j)*X^5+C (g.coeff j)*X^6
  have cap:p.natDegree≤6:=by
    unfold p
    repeat first | apply (natDegree_add_le _ _).trans | apply max_le
    · rw [natDegree_C];decide
    all_goals exact (natDegree_C_mul_le _ _).trans (by simp)
  have pz:p=0:=by
    by_contra pn
    have sub:V⊆p.roots.toFinset:=by
      intro z hz
      rw [Multiset.mem_toFinset,mem_roots pn]
      have h:=coeff_eq_zero_of_natDegree_lt ((small z hz).trans_lt hj)
      simp only [coeff_add,coeff_C_mul] at h
      simpa only [IsRoot,p,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_comm (b.coeff j),
        mul_comm (c.coeff j),mul_comm (d.coeff j),mul_comm (e.coeff j),mul_comm (f.coeff j),mul_comm (g.coeff j)] using h
    have c:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap))
    omega
  have atj (j:ℕ) : p.coeff j=0:=by rw [pz,coeff_zero]
  have h1:=atj 2
  have h3:=atj 4
  have h5:=atj 6
  norm_num [p,coeff_add,coeff_C_mul,coeff_X_pow] at h1 h3 h5
  exact ⟨h1,h3,h5⟩

open B6407ExteriorHasse
private theorem splitE49 (M₀ M₁ M₂ a b c P Q:K[X]) :
    class49 M₀ M₁ M₂ a b c P Q =
    Q^4*(Q^2*M₀+M₁*P^2+(Q*P*c).derivative)+
    Q^2*P^2*(M₂*P^2+(Q*P*b).derivative)+P^4*(Q*P*a).derivative:=by
  unfold class49
  rw [show Q*P*(a*P^4+b*P^2*Q^2+c*Q^4) =
      (Q*P*a)*P^4+(Q*P*b)*(P*Q)^2+(Q*P*c)*Q^4 by ring,
      derivative_add,derivative_add,derivative_mul (f:=Q*P*a),
      derivative_mul (f:=Q*P*b),derivative_mul (f:=Q*P*c),
      derivative_square,derivative_fourth,derivative_fourth]
  ring

private theorem splitE49d (T R V a:K[X]) (z:K) :
    ((T+C z*R)*(C z*V)*a).derivative=
    C z*(T*V*a).derivative+C z^2*(R*V*a).derivative:=by
  rw [show (T+C z*R)*(C z*V)*a=C z*(T*V*a)+C (z^2)*(R*V*a) by rw [map_pow];ring,
      derivative_add,derivative_mul (f:=C z),derivative_mul (f:=C (z^2)),derivative_C,derivative_C,map_pow]
  ring

theorem even49 (U:Finset K) (card:7≤ U.card)
    (M₀ M₁ M₂ a b c T R V:K[X]) (H:ℕ)
    (small:∀z∈U,(class49 M₀ M₁ M₂ a b c (C z*V) (T+C z*R)).natDegree≤ H):
    (T^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)).natDegree≤ H ∧
    (R^4*(T^2*M₀)+T^2*(V^2*(M₂*V^2+(R*V*b).derivative))).natDegree≤ H ∧
    (R^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)+R^2*(V^2*(M₂*V^2+(R*V*b).derivative))+V^4*(R*V*a).derivative).natDegree≤ H:=by
  let W₀:=T^2*M₀
  let W₁:=R^2*M₀+M₁*V^2+(R*V*c).derivative
  let W₂:=V^2*(M₂*V^2+(R*V*b).derivative)
  let W₃:=V^4*(R*V*a).derivative
  refine evenSix49 U card H (T^4*W₀) (T^4*(T*V*c).derivative) (T^4*W₁)
    (T^2*(V^2*(T*V*b).derivative)) (R^4*W₀+T^2*W₂)
    (V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative)
    (R^4*W₁+R^2*W₂+W₃) ?_
  intro z hz
  have two : (T+C z*R)^2=T^2+C z^2*R^2:=by rw [add_pow_char _ _ 2,mul_pow]
  have four : (T+C z*R)^4=T^4+C z^4*R^4:=by
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
  refine Eq.trans_le (congrArg natDegree ?_) (small z hz)
  rw [splitE49,splitE49d,splitE49d,splitE49d,four,two]
  unfold W₀ W₁ W₂ W₃
  simp only [map_pow]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
