import ProximityPrize.SubmissionLower.BookRectRoofShape7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Koala7054.Roof

variable {D w a b e f t q : ℚ}

/-- The width constraint becomes redundant above twice the degree. -/
def clipped (a b : ℚ) := volume a (min (2*a) b)

/-- The two changes of polynomial occur at b = a and b = 2a. -/
private lemma clipped_eq (ha : 0 ≤ a) (b : ℚ) :
    clipped a b = 3*b^2*(2*a-b) + 4*(max 0 (b-a))^3 - (max 0 (b-2*a))^3 := by
  unfold clipped volume
  rcases le_or_gt b a with h|h
  · rw [min_eq_right (by linarith : b ≤ 2*a),if_pos h,
      max_eq_left (sub_nonpos.mpr h),max_eq_left (by linarith : b-2*a ≤ 0)]
    ring
  rw [max_eq_right (sub_nonneg.mpr h.le)]
  rcases le_or_gt b (2*a) with h₂|h₂
  · rw [min_eq_right h₂,if_neg (not_le.mpr h),max_eq_left (sub_nonpos.mpr h₂)]
    ring
  rw [min_eq_left h₂.le,max_eq_right (sub_nonneg.mpr h₂.le)]
  split
  · rw [show a = 0 by linarith]
    ring
  · ring

/-- The cubic charge minus the change of the first polynomial has an
    exact square remainder. The parameter q is the residual share in
    units of the original volume, before clipping the residual width. -/
private lemma square_remainder (hw : 0 < w) (hD : w ≤ D)
    (hq : volume D w * q = share D w a b) (t : ℚ) :
    (2*D-w) * (volume D w * ((q+t)^3-q^3) -
      (3*(b+t*w)^2*(2*(a+t*D)-(b+t*w)) - 3*b^2*(2*a-b))) =
        4*t*(D*b-w*a)^2 := by
  have h : 3*w*(2*D-w)*q = 2*w*a+(4*D-3*w)*b := by
    apply mul_left_cancel₀ hw.ne'
    calc
      _ = volume D w * q := by rw [volume,if_pos hD]; ring
      _ = share D w a b := hq
      _ = _ := by simp only [share,Roof.slope,rise,if_pos hD]; ring
  calc
    _ = t*(3*w*(2*D-w)*q)^2 + 3*w*(2*D-w)*t^2*(3*w*(2*D-w)*q) +
        (2*D-w) * (volume D w * t^3 -
          (3*(b+t*w)^2*(2*(a+t*D)-(b+t*w)) - 3*b^2*(2*a-b))) := by
      rw [volume,if_pos hD]
      ring
    _ = _ := by rw [h,volume,if_pos hD]; ring

/-- In the saturated case, the square pays for clipping the inner width.
    The outer width is still at most twice its degree. -/
private lemma clip_cost (hw : 0 < w) (hD : w ≤ D) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hf : b+t*w ≤ 2*(a+t*D)) :
    (2*D-w) * (max 0 (b-2*a))^3 ≤ 4*t*(D*b-w*a)^2 := by
  have hc : 0 ≤ 2*D-w := by linarith
  rcases le_or_gt b (2*a) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),zero_pow (by decide : 3 ≠ 0),mul_zero]
    positivity
  have hb : 0 ≤ b := by linarith
  have h₁ : b-2*a ≤ t*(2*D-w) := by linarith only [hf]
  have h₂ : (2*D-w)*(b-2*a) ≤ 2*(D*b-w*a) := by
    linarith only [mul_nonneg hw.le hb,mul_nonneg (sub_nonneg.mpr hD) ha]
  rw [max_eq_right (sub_nonneg.mpr h.le)]
  calc
    _ = (2*D-w) * ((b-2*a)^2 * (b-2*a)) := by ring
    _ ≤ (2*D-w) * ((b-2*a)^2 * (t*(2*D-w))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) hc
    _ = t*((2*D-w)*(b-2*a))^2 := by ring
    _ ≤ t*(2*(D*b-w*a))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hc (sub_nonneg.mpr h.le)) h₂ 2) ht
    _ = _ := by ring

lemma advance (hw : 0 < w) (hD : w ≤ D) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hf : b+t*w ≤ 2*(a+t*D)) (hq : volume D w * q = share D w a b) :
    volume (a+t*D) (b+t*w) ≤ clipped a b + volume D w * ((q+t)^3-q^3) := by
  have he := square_remainder hw hD hq t
  have hs := clip_cost hw hD ha ht hf
  have hd : 0 < 2*D-w := by linarith
  have hu : (max 0 (b-2*a))^3 ≤ volume D w * ((q+t)^3-q^3) -
      (3*(b+t*w)^2*(2*(a+t*D)-(b+t*w)) - 3*b^2*(2*a-b)) :=
    le_of_mul_le_mul_left (hs.trans_eq he.symm) hd
  have hm : max 0 (b+t*w-(a+t*D)) ≤ max 0 (b-a) :=
    max_le_max le_rfl (by linarith only [mul_le_mul_of_nonneg_left hD ht])
  have hc : volume (a+t*D) (b+t*w) = clipped (a+t*D) (b+t*w) := by
    unfold clipped
    rw [min_eq_right hf]
  rw [hc,clipped_eq (add_nonneg ha (mul_nonneg ht (hw.le.trans hD))),
    clipped_eq ha,max_eq_left (sub_nonpos.mpr hf)]
  linarith only [hu,pow_le_pow_left₀ (le_max_left _ _) hm 3]

lemma clipped_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a ≤ e) (hf : b ≤ f) :
    clipped a b ≤ clipped e f := by
  have hi : 0 ≤ min (2*a) b := le_min (by linarith) hb
  have ho : 0 ≤ min (2*e) f := le_min (by linarith) (hb.trans hf)
  have hle : min (2*a) b ≤ min (2*e) f := min_le_min (by linarith) hf
  rcases ho.eq_or_lt with h|h
  · have hz := le_antisymm (hle.trans h.ge) hi
    unfold clipped
    rw [hz,←h]
    simp [volume,ha,ha.trans he]
  have hp := volume_pos h (min_le_left _ _)
  have hm := share_mono ho (min_le_left _ _) he hle
  have hn := share_nn ho (min_le_left _ _) ha hi
  have hj := share_large ho (min_le_left _ _) hi (min_le_left _ _)
  rw [←eq_share] at hm
  unfold clipped
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  exact (hj.trans (pow_le_pow_left₀ hn hm 3)).trans_eq (by ring)

/-- Stop the contraction at the first empty coordinate. -/
lemma stop_time (hD : 0 < D) (hw : 0 < w) (he : 0 ≤ e) (hf : 0 ≤ f) (ht : 0 ≤ t) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ t ∧ 0 ≤ e-r*D ∧ 0 ≤ f-r*w ∧
      (r = t ∨ e-r*D = 0 ∨ f-r*w = 0) := by
  let r := min t (min (e/D) (f/w))
  have hr : r ≤ min (e/D) (f/w) := min_le_right _ _
  refine ⟨r,le_min ht (le_min (div_nonneg he hD.le) (div_nonneg hf hw.le)),
    min_le_left _ _,sub_nonneg.mpr ((le_div_iff₀ hD).mp (hr.trans (min_le_left _ _))),
    sub_nonneg.mpr ((le_div_iff₀ hw).mp (hr.trans (min_le_right _ _))),?_⟩
  rcases min_choice t (min (e/D) (f/w)) with h|h
  · exact Or.inl h
  right
  rcases min_choice (e/D) (f/w) with h'|h'
  · left
    rw [show r = e/D from h.trans h',div_mul_cancel₀ _ hD.ne',sub_self]
  · right
    rw [show r = f/w from h.trans h',div_mul_cancel₀ _ hw.ne',sub_self]

end
end Koala7054.Layer.Persistent.Shell
