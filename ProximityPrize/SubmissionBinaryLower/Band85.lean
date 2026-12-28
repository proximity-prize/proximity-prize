import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uib
variable {H t L d e y : ℤ}
theorem low (hy : d*H+e*min 0 (4*t)<=y) (h : 4*t<=0) :
    4*t<=0 /\ d*H+e*(4*t)<=y := by
  rw [min_eq_right h] at hy
  exact ⟨h,hy⟩
theorem one (hy : d*H+e*min 0 (4*t)<=y) (h : 4*t=H) (hp : 0<H) :
    0<=4*t /\ 4*t<=H /\ d*H<=y := by
  have hn : 0<=4*t := h.symm ▸ hp.le
  rw [min_eq_left hn, mul_zero, add_zero] at hy
  exact ⟨hn,h.le,hy⟩
theorem middle (hy : d*H+e*min 0 (4*t)<=y) (h : 2*H<=4*t) (hp : 0<H)
    (b : 4*t<=H \/ (4*t=2*H /\ 0<=L) \/ 3*H<=4*t) :
    (4*t=2*H /\ 0<=L /\ d*H<=y) \/ (3*H<=4*t /\ d*H<=y) := by
  rw [min_eq_left (by omega : 0<=4*t), mul_zero, add_zero] at hy
  rcases b with h'|⟨j,k⟩|j
  · omega
  · exact .inl ⟨j,k,hy⟩
  · exact .inr ⟨j,hy⟩
theorem high {n : ℤ} (hy : d*H+e*min 0 (4*t)<=y) (h : n*H<=4*t) (hp : 0<H) (hn : 3<=n) :
    3*H<=4*t /\ d*H<=y := by
  have hz := (mul_le_mul_of_nonneg_right hn hp.le).trans h
  rw [min_eq_left (by omega : 0<=4*t), mul_zero, add_zero] at hy
  exact ⟨hz,hy⟩
end ProximityPrize.SubmissionBinaryLower.uib
