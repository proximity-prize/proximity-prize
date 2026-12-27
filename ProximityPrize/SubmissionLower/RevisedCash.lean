import ProximityPrize.SubmissionLower.QuinticScene
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor
namespace Settlement.Frame
variable {d : Frame} {cost : ℕ}
theorem start_pos : 0 < Settlement.last := by norm_num [Settlement.last]
theorem mid_pos : Settlement.last < Settlement.mid := by norm_num [Settlement.last,Settlement.mid]
theorem scale_pos : 0 < Settlement.scale := by norm_num [Settlement.scale]
theorem house_pos : 0 < Settlement.H := by norm_num [Settlement.H,Settlement.A,Settlement.B,Settlement.V]
theorem ordered (s : d.safe cost) :
    Settlement.last < d.cut ∧ d.cut < d.gate ∧ d.stop < d.gate ∧ 0 < d.stop ∧ 0 < d.gate := by
  obtain ⟨_,_,hm,hs,_⟩ := s
  unfold cut at *
  exact ⟨mid_pos.trans (hm.trans hs),by linarith,by linarith, start_pos.trans (mid_pos.trans hm),
    by linarith only [hm,hs,start_pos,mid_pos]⟩
theorem points_allow (s : d.safe cost) :
    H*d.slope^3/(Settlement.last*Settlement.start*Settlement.mid*d.gate) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hc := start_pos.trans h₁
  have he := s.1
  have hh := house_pos
  have ht : 0 < Settlement.last*Settlement.start*Settlement.mid :=
    by norm_num [Settlement.last,Settlement.start,Settlement.mid]
  have hm := mul_le_mul_of_nonneg_right (le_max_left d.points (2*d.curves)) scale_pos.le
  rw [points,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h₂.le ht.le)) hm
theorem curves_allow (s : d.safe cost) :
    2*(H*d.slope^2*710000000/(d.gate-Settlement.last)) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hh := house_pos
  have hm := mul_le_mul_of_nonneg_right (le_max_right d.points (2*d.curves)) scale_pos.le
  rw [curves,mul_assoc,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr h₁) (by linarith only [h₂])) (by norm_num)) hm
theorem reserve_allow (s : d.safe cost) :
    0 ≤ d.reserve ∧
    371882391*(H*d.slope) ≤ d.reserve*scale*(d.gate-d.stop) ∧
    6700000*(H*d.slope^2) ≤ d.reserve*scale*(d.gate-d.stop) := by
  have hg := sub_pos.mpr (ordered s).2.2.1
  have he := s.1
  have hs := scale_pos
  have hh := house_pos
  have hu : d.coeff*H*d.slope/scale/(d.gate-d.stop) ≤ d.reserve := le_max_left _ _
  have hc : 371882391 ≤ d.coeff := le_max_left _ _
  have hc' : 6700000*d.slope ≤ d.coeff := le_max_right _ _
  have hv : 0 < d.coeff := by linarith only [hc]
  refine ⟨le_trans (by positivity) hu,?_⟩
  have hw := (div_le_iff₀ hs).mp ((div_le_iff₀ hg).mp hu)
  constructor
  · linarith only [hw,mul_le_mul_of_nonneg_right hc (mul_pos hh he).le]
  linarith only [hw,mul_le_mul_of_nonneg_right hc' (mul_pos hh he).le]
theorem blend_first (s : d.safe cost) :
    d.j*scale*(1673/10000) ≤ d.j*d.blend 0*scale*(d.mass-d.gate+1673/10000*d.gate) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := (ordered s).2.2.2.2
  have hb : 0 < d.mass-d.gate+1673/10000*d.gate := by positivity
  unfold blend frac
  rw [sub_zero]
  exact le_of_eq (by field_simp)
theorem blend_second (s : d.safe cost) :
    d.reserve*(1673/10000) ≤ d.reserve*d.blend d.stop*
      (d.mass-d.gate+1673/10000*(d.gate-d.stop)) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := sub_pos.mpr (ordered s).2.2.1
  have hb : 0 < d.mass-d.gate+1673/10000*(d.gate-d.stop) := by positivity
  unfold blend frac
  exact le_of_eq (by rw [mul_assoc,div_mul_cancel₀ _ hb.ne'])
theorem mass_upper {M E : ℕ} {i j : Bin} (s : (mkFrame M E i j).safe cost) :
    (mkFrame M E i j).mass < value M := by
  have h := (ordered s).2.2.2.2.trans s.2.2.2.2.1
  cases M with
  | zero => norm_num [mkFrame,value,rat] at h
  | succ m => norm_num [mkFrame,value,rat];linarith
end Settlement.Frame
end Iris71.Certificate.Corridor
end
