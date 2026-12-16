import ProximityPrize.SubmissionBinaryLower.FourthPoleCone48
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
def free (s a k:ℕ) := min (5*a) ((5*(4*s-k)+3)/4)
namespace Cone
variable {s : ℕ} {μ r:K[X]} {H Q:K[X][X]} (c:Cone s μ r H Q)
include c

theorem improve (j k p:ℕ) (cap:k<4*(s+1-j)) (room:4*s+j≤ p+k+1)
    (hi:∀i,k < i → r^p∣Q.coeff i) :
    C (r^(4*s+j))∣pull μ r Q := by
  obtain ⟨U,hu⟩:=c.all j
  apply top_kill (H^(s+1-j)) _ U _ k _ _ hu
  · intro i e
    unfold pull
    rw [comp_C_mul_X_coeff]
    have h := tail_change Q μ (r^p) i (fun n hn=>hi n (by omega))
    have v := (dvd_sub_left (hi i e)).mp h
    exact (pow_dvd_pow _ (by omega : 4*s+j≤ p+i)).trans (by
      rw [pow_add]
      exact mul_dvd_mul v (dvd_refl _))
  · rw [leadingCoeff_pow]
    exact c.cop.pow
  · rw [natDegree_pow,c.deg,mul_comm]
    exact cap

theorem initial (a k:ℕ) (hi:∀i,k < i → r^(5*a)∣Q.coeff i) :
    r^(free s a k)∣Q.coeff k := by
  by_cases hk : 4*s≤ k
  · simp [free,Nat.sub_eq_zero_of_le hk]
  let p:=free s a k
  let j:=p+k-4*s
  have cap:k<4*(s+1-j) := by unfold j p free;omega
  have big : C (r^(4*s+j))∣pull μ r Q := by
    by_cases v:5*a+k<4*s
    · have h:j=0 := by unfold j p free;omega
      rw [h,add_zero]
      exact c.base
    exact c.improve j k (5*a) cap (by unfold j p free;omega) hi
  have dvd := (C_dvd_iff_dvd_coeff _ _).mp big k
  unfold pull at dvd
  rw [comp_C_mul_X_coeff] at dvd
  have e : r^p*r^k∣(taylor μ Q).coeff k*r^k := by
    rw [←pow_add]
    exact (pow_dvd_pow _ (by unfold j;omega : p+k≤4*s+j)).trans dvd
  have t := (mul_dvd_mul_iff_right (pow_ne_zero _ c.rn)).mp e
  have u := tail_change Q μ (r^p) k (fun i h=> (pow_dvd_pow _
    (show p≤5*a from min_le_left _ _)).trans (hi i h))
  exact (dvd_sub_right t).mp u

theorem deep (a:ℕ) (ha:a≤ s) (all:∀i,r^(5*a)∣Q.coeff i) :
    C (r^(4*s+a))∣pull μ r Q :=
  c.improve a (4*(s-a)) (5*a) (by omega) (by omega) (fun i _=>all i)
end Cone


end
end ProximityPrize.SubmissionBinaryLower.Pole48
