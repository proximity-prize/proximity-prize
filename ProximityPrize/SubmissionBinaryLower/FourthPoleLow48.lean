import ProximityPrize.SubmissionBinaryLower.FourthPoleStrip48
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
def Order (R:K[X]) (P:BiPoly K) (n:ℕ) := ∀k,R^(n-k)∣P.coeff k

theorem low_dvd (P Q:K[X][X]) (d k:ℕ) (r:K[X]) (pl:∀i,i < d → P.coeff i=0)
    (lo:∀i,i < k → r∣Q.coeff i) :
    r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k := by
  have mem : (d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k) := _root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul,←Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ => P.coeff i.1*Q.coeff i.2) mem]
  apply Finset.dvd_sum
  intro i e
  obtain ⟨ne,en⟩:=Finset.mem_erase.mp e
  have eq:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
  by_cases h : i.1 < d
  · rw [pl _ h,zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply lo
  by_contra! h2
  exact ne (Prod.ext (by omega) (by omega))

theorem flow_order (H F V:BiPoly K) (R:K[X]) (n k:ℕ)
    (fl:H*dXBi V=F*V.derivative) (fz:F.coeff 0=0)
    (F1:F.coeff 1=(H.coeff 0).derivative)
    (low:∀i,i < k → R^(n-i)∣V.coeff i) :
    R^(n-k)∣(H.coeff 0)*(V.coeff k).derivative-
      (H.coeff 0).derivative*(V.coeff k*k) := by
  have hh:=low_dvd H (dXBi V) 0 k (R^(n-k)) (by simp) (fun i ei=>by
    obtain ⟨U,hu⟩:=low i ei
    rw [coeff_dXBi,hu,derivative_mul,derivative_pow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by omega : n-k≤ n-i-1)) _) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))
  have ff:=low_dvd F (X*V.derivative) 1 k (R^(n-k)) (fun i hi=>by rwa [show i=0 by omega])
    (fun i ei=>by
      rw [euler_Y]
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : n-k≤ n-i)).trans (low i ei)) _)
  rw [zero_add,coeff_dXBi,fl] at hh
  rw [show F*(X*V.derivative)=X*(F*V.derivative) by ring,
    show 1+k=k+1 by omega,coeff_X_mul,euler_Y,F1] at ff
  have e:=dvd_sub ff hh
  rw [sub_sub_sub_cancel_left] at e
  exact e

theorem odd_step (R B v:K[X]) (j k:ℕ) (rn:R≠0)
    (cop:IsCoprime R (R*B).derivative)
    (fl:R^(j+1)∣(R*B)*v.derivative-(R*B).derivative*(v*k))
    (prior:R^j∣v) (odd:j%2≠k%2) : R^(j+1)∣v := by
  obtain ⟨w,rfl⟩:=prior
  have e : R*(R^j).derivative=(j:K[X])*R^j*R.derivative := by
    cases j with
    | zero => simp
    | succ i =>
      rw [derivative_pow,Nat.succ_sub_one,pow_succ,map_natCast]
      ring
  have h : (R*B)*(R^j*w).derivative-(R*B).derivative*(R^j*w*k)=
      R^j*(R*(B*w.derivative-(j:K[X])*B.derivative*w)+
        (R*B).derivative*w*((j:K[X])-k)) := by
    rw [derivative_mul (f:=R^j),derivative_mul (f:=R)]
    linear_combination B*w*e
  rw [h,pow_succ] at fl
  have div:=(mul_dvd_mul_iff_left (pow_ne_zero _ rn)).mp fl
  have d:=(dvd_add_right (dvd_mul_right _ _)).mp div
  rw [CharTwo.natCast_eq_mod j,CharTwo.natCast_eq_mod k] at d
  have eq: ((j%2:ℕ):K[X])-((k%2:ℕ):K[X])=1 := by
    rcases (show (j%2=1 ∧ k%2=0) ∨ (j%2=0 ∧ k%2=1) by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] <;> simp [CharTwo.neg_eq]
  rw [eq,mul_one] at d
  rw [pow_succ]
  exact mul_dvd_mul (dvd_refl _) (cop.dvd_of_dvd_mul_left d)
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48
