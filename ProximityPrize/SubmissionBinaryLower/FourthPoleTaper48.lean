import ProximityPrize.SubmissionBinaryLower.FourthPoleSample48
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
def Taper (t:K[X]) (P:BiPoly K) (m:ℕ) := ∀k,t^(k-m)∣P.coeff k
namespace Taper
variable {t:K[X]} {P Q:BiPoly K} {d e:ℕ}
theorem small (pd:P.natDegree≤ d) : Taper t P d := by
  intro k
  by_cases h:k≤ d
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact one_dvd _
  rw [coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< k)]
  exact dvd_zero _

theorem mul (p:Taper t P d) (q:Taper t Q e) : Taper t (P*Q) (d+e) := by
  intro k
  rw [coeff_mul]
  refine Finset.dvd_sum fun u hu=>?_
  have h:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  have H:=mul_dvd_mul (p u.1) (q u.2)
  rw [←pow_add] at H
  exact (pow_dvd_pow _ (by omega : k-(d+e)≤ u.1-d+(u.2-e))).trans H

theorem pow (n:ℕ) (p:Taper t P d) : Taper t (P^n) (n*d) := by
  induction n with
  | zero => rw [pow_zero];exact small (by simp)
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact ih.mul p

theorem res (F G:ContactPoly K) (s J:ℕ) (sj:s≤ J)
    (h:Taper t (F.coeff 1) 0) (f:Taper t (F.coeff 0) 1)
    (td:∀j,(G.coeff j).natDegree≤ J-j) :
    Taper t (F.resultant G 1 s) J := by
  rw [resultant_deg1_char2]
  intro k
  rw [finset_sum_coeff]
  refine Finset.dvd_sum fun j hj=>?_
  have bound:=Finset.mem_range.mp hj
  have H:=((small (td j)).mul (f.pow j)).mul (h.pow (s-j))
  rw [show J-j+j*1+(s-j)*0=J by omega] at H
  exact H k
end Taper

open B6402MissedFibres
theorem tests (e t:K[X]) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
    (h f Q:BiPoly K) (fl:flow f h Q=0)
    (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
    (qd:Q.natDegree≤ J+4*s) (tap:Taper t Q J)
    (zero:equations e t s J Q=0) :
    C (t^(4*s))∣Q := by
  apply recover t e h f Q fl fx cop
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro k
  rw [proj_coeff]
  by_cases kn:k≤ J+4*s
  · rw [show 4*s=2*(2*s) by omega]
    refine slice_cancel e (Q.coeff k) t ((k-J)/2) (2*s) de
      ((pow_dvd_pow _ (by omega:2*((k-J)/2)≤ k-J)).trans (tap k)) monic ?_
    intro i
    rw [show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le kn⟩,i⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,add_zero]
  exact dvd_zero _
end Fixed


end
end ProximityPrize.SubmissionBinaryLower.Pole48
