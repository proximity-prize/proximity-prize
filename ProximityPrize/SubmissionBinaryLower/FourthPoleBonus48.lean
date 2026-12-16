import ProximityPrize.SubmissionBinaryLower.FourthPoleAuto48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Cone
variable {s : ℕ} {μ r:K[X]} {H Q:K[X][X]} (c:Cone s μ r H Q)
include c

theorem clip_eval (a:ℕ) (ha:a≤ s) (all:∀i,r^(5*a)∣Q.coeff i)
    (P b:K[X]) (br:b∣r) (bp:b∣P-μ) :
    r^(5*a)*b^(4*(s-a))∣Q.eval P := by
  have E : (taylor μ Q).eval (P-μ)=Q.eval P := by
    rw [taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
  rw [←E,eval_eq_sum_range]
  refine Finset.dvd_sum fun i _=>?_
  by_cases hi:4*(s-a) ≤ i
  · have t := tail_change Q μ (r^(5*a)) i (fun j _=>all j)
    exact mul_dvd_mul ((dvd_sub_left (all i)).mp t)
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd bp i))
  have h := (C_dvd_iff_dvd_coeff _ _).mp (c.deep a ha all) i
  unfold pull at h
  rw [comp_C_mul_X_coeff,
    show 4*s+a=(5*a+(4*(s-a)-i))+i by omega,pow_add _ _ i] at h
  have t := (mul_dvd_mul_iff_right (pow_ne_zero _ c.rn)).mp h
  rw [pow_add] at t
  rw [show b^(4*(s-a))=b^(4*(s-a)-i)*b^i by rw [←pow_add,Nat.sub_add_cancel (by omega)],
    ←mul_assoc]
  exact mul_dvd_mul ((mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd br _)).trans t)
    (pow_dvd_pow_of_dvd bp _)

theorem boost (a:ℕ) (ha:a≤ s) (all:∀i,r^(5*a)∣Q.coeff i)
    (P b e h G:K[X]) (br:r=b*e) (bp:b∣P-μ)
    (ch:IsCoprime r h) (eq:Q.eval P=(b^4*h)^s*G) :
    r^a*e^(4*a) ∣ G := by
  have rb:b∣r:=⟨e,br⟩
  have re:e∣r:=⟨b,by rw [br,mul_comm]⟩
  have t := c.clip_eval a ha all P b rb bp
  have ee : r^(5*a)*b^(4*(s-a))=b^(4*s)*(r^a*e^(4*a)) := by
    rw [show 5*a=a+4*a by omega,pow_add r a,
      show 4*s=4*a+4*(s-a) by omega,pow_add b (4*a),
      show r^(4*a)=b^(4*a)*e^(4*a) by rw [←mul_pow,←br]]
    ring
  rw [ee,eq,mul_pow,←pow_mul,mul_assoc] at t
  have bn:b≠0:=ne_zero_of_dvd_ne_zero c.rn rb
  have cop : IsCoprime (r^a*e^(4*a)) (h^s) :=
    ch.pow.mul_left (ch.of_isCoprime_of_dvd_left re).pow
  exact cop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero _ bn)).mp t)
end Cone


end
end ProximityPrize.SubmissionBinaryLower.Pole48
