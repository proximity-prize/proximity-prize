import ProximityPrize.SubmissionBinaryLower.FourthRoofSeven49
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

noncomputable def class49 (M₀ M₁ M₂ a b c P Q:K[X]) :=
    Q^6*M₀+Q^4*M₁*P^2+Q^2*M₂*P^4+(Q*P*(a*P^4+b*P^2*Q^2+c*Q^4)).derivative

private theorem split49 (M₀ M₁ M₂ a b c P Q:K[X]) :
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

private theorem split49d (T R V a:K[X]) (z:K) :
    ((T+C z*R)*(C z*V)*a).derivative=
    C z*(T*V*a).derivative+C z^2*(R*V*a).derivative:=by
  rw [show (T+C z*R)*(C z*V)*a=C z*(T*V*a)+C (z^2)*(R*V*a) by rw [map_pow];ring,
      derivative_add,derivative_mul (f:=C z),derivative_mul (f:=C (z^2)),derivative_C,derivative_C,map_pow]
  ring

theorem odd49 (U:Finset K) (card:7≤ U.card)
    (M₀ M₁ M₂ a b c T R V:K[X]) (H:ℕ)
    (small:∀z∈U,(class49 M₀ M₁ M₂ a b c (C z*V) (T+C z*R)).natDegree≤ H):
    (T^4*(T*V*c).derivative).natDegree≤ H ∧
    (T^2*(V^2*(T*V*b).derivative)).natDegree≤ H ∧
    (V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative).natDegree≤ H:=by
  let W₀:=T^2*M₀
  let W₁:=R^2*M₀+M₁*V^2+(R*V*c).derivative
  let W₂:=V^2*(M₂*V^2+(R*V*b).derivative)
  let W₃:=V^4*(R*V*a).derivative
  refine six49 U card H (T^4*W₀) _ (T^4*W₁) _ (R^4*W₀+T^2*W₂) _ (R^4*W₁+R^2*W₂+W₃) ?_
  intro z hz
  have two : (T+C z*R)^2=T^2+C z^2*R^2:=by rw [add_pow_char _ _ 2,mul_pow]
  have four : (T+C z*R)^4=T^4+C z^4*R^4:=by
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
  refine Eq.trans_le (congrArg natDegree ?_) (small z hz)
  rw [split49,split49d,split49d,split49d,four,two]
  unfold W₀ W₁ W₂ W₃
  simp only [map_pow]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
