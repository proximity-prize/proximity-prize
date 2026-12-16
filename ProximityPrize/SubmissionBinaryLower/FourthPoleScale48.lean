import ProximityPrize.SubmissionBinaryLower.FourthPoleShifted48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Mandatory
def scale (Q:BiPoly K) (B:K[X]) (J:ℕ) : BiPoly K :=
  C (B^(J-Q.natDegree))*Q.scaleRoots B

theorem scale_coeff (Q:BiPoly K) (B:K[X]) (J k:ℕ) (qd:Q.natDegree≤ J) :
    (scale Q B J).coeff k=Q.coeff k*B^(J-k) := by
  rw [scale,coeff_C_mul,coeff_scaleRoots]
  by_cases h:k≤ Q.natDegree
  · rw [mul_left_comm,←pow_add,show J-Q.natDegree+(Q.natDegree-k)=J-k by omega]
  rw [coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),zero_mul,mul_zero,zero_mul]

theorem scale_shift (Q:BiPoly K) (B P:K[X]) (J:ℕ) (qd:Q.natDegree≤ J) (bn:B≠0) :
    scale (taylor P Q) B J=taylor (B*P) (scale Q B J) := by
  apply eq_of_infinite_eval_eq
  have inj:Function.Injective (fun b:K[X]=>B*b):=fun _ _ h=>mul_left_cancel₀ bn h
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨b,rfl⟩
  change (scale (taylor P Q) B J).eval (B*b)=(taylor (B*P) (scale Q B J)).eval (B*b)
  rw [taylor_apply (B*P),eval_comp,eval_add,eval_X,eval_C,←mul_add,
    scale,scale,eval_mul,eval_mul,eval_C,eval_C,
    scaleRoots_eval_mul,scaleRoots_eval_mul,natDegree_taylor,
    taylor_apply,eval_comp,eval_add,eval_X,eval_C]

theorem translate_sum (Q:BiPoly K) (A:K[X]) (J k:ℕ) (qd:Q.natDegree≤ J) :
    (taylor A Q).coeff k=∑i∈Finset.range (J+1), (i.choose k:K[X])*Q.coeff i*A^(i-k) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le qd)]
  simp only [map_sum,finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial]

theorem translate (Q:BiPoly K) (A R:K[X]) (n:ℕ) (dv:R∣A) (ord:Order R Q n) :
    Order R (taylor A Q) n := by
  intro k
  rw [translate_sum _ _ _ _ le_rfl]
  refine Finset.dvd_sum fun i _=>?_
  have h:=mul_dvd_mul (dvd_mul_of_dvd_right (ord i) (i.choose k:K[X])) (pow_dvd_pow_of_dvd dv (i-k))
  rw [←pow_add] at h
  exact (pow_dvd_pow _ (by omega : n-k≤ n-i+(i-k))).trans h

theorem transport (Q:BiPoly K) (A B R P:K[X]) (J n:ℕ) (qd:Q.natDegree≤ J)
    (cop:IsCoprime R B) (dv:R∣A-B*P) :
    Order R (taylor P Q) n ↔ Order R (taylor A (scale Q B J)) n := by
  by_cases bn:B=0
  · have u:IsUnit R:=cop.isUnit_of_dvd (by rw [bn];exact dvd_zero _)
    exact ⟨fun _ k=>(u.pow _).dvd,fun _ k=>(u.pow _).dvd⟩
  have cap:(taylor P Q).natDegree≤ J:=by rwa [natDegree_taylor]
  constructor
  · intro h
    have H:Order R (scale (taylor P Q) B J) n := by
      intro k
      rw [scale_coeff _ _ _ _ cap]
      exact dvd_mul_of_dvd_left (h k) _
    rw [scale_shift _ _ _ _ qd bn] at H
    simpa only [taylor_taylor,sub_add_cancel] using translate _ _ _ _ dv H
  intro h
  have H:=translate _ _ _ _ (dvd_sub_comm.mp dv) h
  rw [taylor_taylor,sub_add_cancel,←scale_shift _ _ _ _ qd bn] at H
  intro k
  have e:=H k
  rw [scale_coeff _ _ _ _ cap] at e
  exact cop.pow.dvd_of_dvd_mul_right e
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48
