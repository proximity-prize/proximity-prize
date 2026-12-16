import ProximityPrize.SubmissionBinaryLower.FourthPoleGate48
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
namespace Fixed
open B6402MissedFibres

theorem dd (P:K[X]) : P.derivative.derivative=0 := by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0 ∨ (n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

theorem dxx (Q:BiPoly K) : dXBi (dXBi Q)=0 := by
  apply Polynomial.ext
  intro k
  rw [coeff_dXBi,coeff_dXBi,dd,coeff_zero]

theorem dxy (Q:BiPoly K) : dXBi Q.derivative=(dXBi Q).derivative := by
  apply Polynomial.ext
  intro k
  rw [coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
    derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]

def projection (e:K[X]) (Q:BiPoly K) := Q+C e*dXBi Q

theorem recover (t e:K[X]) (h f Q:BiPoly K) (fl:flow f h Q=0)
    (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
    (p:ℕ) (pr:C (t^p)∣projection e Q) :
    C (t^p)∣Q := by
  have E : h*dXBi Q=f*Q.derivative := by
    unfold flow at fl
    exact (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
  have D := congrArg dXBi E
  rw [dXBi_mul,dXBi_mul,fx,dxx,dxy,zero_mul,mul_zero,zero_add,add_zero] at D
  have H : projection e h*dXBi Q=f*(projection e Q).derivative := by
    rw [projection,projection,derivative_add,derivative_C_mul]
    linear_combination E+C e*D
  have dp:C (t^p)∣(projection e Q).derivative := by
    obtain ⟨U,hu⟩:=pr
    rw [hu,derivative_C_mul]
    exact dvd_mul_right _ _
  have cp:IsCoprime (C (t^p)) (projection e h) := by
    rw [map_pow]
    exact cop.pow_left
  have dq:=cp.dvd_of_dvd_mul_left (H.symm ▸ (dvd_mul_of_dvd_right dp f))
  exact (dvd_add_left (dvd_mul_of_dvd_right dq (C e))).mp pr

theorem proj_coeff (e:K[X]) (Q:BiPoly K) (k:ℕ) :
    (projection e Q).coeff k=Q.coeff k+e*(Q.coeff k).derivative := by
  rw [projection,coeff_add,coeff_C_mul,coeff_dXBi]

theorem proj_coprime (e t:K[X]) (h:BiPoly K)
    (high:∀k:ℕ,k≠0→ t^2∣h.coeff k)
    (cop:IsCoprime t (h.coeff 0+e*(h.coeff 0).derivative)) :
    IsCoprime (C t) (projection e h) := by
  let c:=h.coeff 0+e*(h.coeff 0).derivative
  have dv:C t∣projection e h-C c := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
    intro k
    rw [coeff_sub,proj_coeff]
    by_cases hk:k=0
    · simp [c,hk]
    rw [coeff_C_of_ne_zero hk,sub_zero]
    obtain ⟨A,eq⟩:=high k hk
    rw [eq,derivative_mul,derivative_pow, Nat.cast_ofNat, CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,
      zero_mul,zero_mul,zero_add]
    have vt:t∣t^2:=dvd_pow (dvd_refl _) (by decide)
    exact dvd_add (dvd_mul_of_dvd_left vt _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left vt _) _)
  obtain ⟨U,eq⟩:=dv
  rw [sub_eq_iff_eq_add.mp eq,add_comm,mul_comm (C t)]
  exact (cop.map C).add_mul_right_right U
end Fixed


end
end ProximityPrize.SubmissionBinaryLower.Pole48
