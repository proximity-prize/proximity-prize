import ProximityPrize.SubmissionLower.Arc027
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section Facet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}

-- A fixed row break at one keeps the two lowest terms of the diagonal resultant.
theorem rampResult (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) (c : ℕ)
    (hc : τ≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*τ) := by
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]


theorem pulse_extra (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hL : 1 ≤ lift v μ z f) :
    Holds v (pulse f f)
      (f.natDegree*score v 0 f+f.natDegree*score v 0 f+μ*(2*(lift v μ z f-1))) := by
  have h₁ := price_shift hz hμ hf
  have h₂ := h₁.derivative_form hμ
  rw [max_eq_right (sub_nonneg.mpr hL)] at h₂
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine rampResult h₁ h₂ hμ.le 1 ?_
  have hn : 1 ≤ f.natDegree := by exact_mod_cast hL.trans h₁.high
  have hc := stairs_mono (lift v μ z f) (Nat.add_le_add hn hn)
  have he : stairs 0 f.natDegree=0 := by
    simpa [stairs] using (stairs_end (m:=0) (Nat.zero_le f.natDegree)).symm
  have hOne : stairs 1 f.natDegree=1 := by
    have h := (stairs_end hn).symm
    norm_num [stairs,sum_range_succ,ramp] at h
    exact h
  norm_num only [hOne,Nat.cast_one,sub_self,he,show (1:ℚ)+(lift v μ z f-1)=lift v μ z f by ring]
  norm_num [stairs,sum_range_succ,ramp,max_eq_right h₁.low,
    max_eq_right (sub_nonneg.mpr hL)] at hc ⊢
  linarith only [hc]

theorem pulse_plain (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) :
    Holds v (pulse f f) (f.natDegree*score v 0 f+f.natDegree*score v 0 f) := by
  have h₁ := price_shift hz hμ hf
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine (resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
  exact le_add_of_nonneg_right (mul_nonneg hμ.le (mul_nonneg h₁.low (le_max_left ..)))

-- The upper bound on what the diagonal can subtract is superadditive.
def taxCap (q x : ℚ) := min (x^2) (q^2+(x-q)^2)

theorem tax_add {q x y : ℚ} (_hq : 0≤q) (hx : 0≤x) (hy : 0≤y) :
    taxCap q x+taxCap q y≤taxCap q (x+y) := by
  unfold taxCap
  apply le_min
  · exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg hx hy])
  rcases le_total q x with h|h
  · exact (add_le_add (min_le_right ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hy])
  rcases le_total q y with h'|h'
  · exact (add_le_add (min_le_left ..) (min_le_right ..)).trans
      (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h')])
  exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])

theorem tax_sum {ι : Type} (I : Finset ι) (w : ι → ℚ) (q : ℚ) (hq : 0≤q)
    (hw : ∀ i ∈ I,0≤w i) :
    ∑ i ∈ I,taxCap q (w i) ≤ taxCap q (∑ i ∈ I,w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [taxCap,sq_nonneg]
  | @insert i I hi ih =>
    have ht : ∀ j ∈ I,0≤w j := fun j hj => hw _ (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl (ih ht)).trans
      (tax_add hq (hw _ (mem_insert_self ..)) (sum_nonneg ht))

end Aster71.Gauge
end
end Facet

section FacetPrice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}


-- Keep the ordinary product of pairwise resultants, but strengthen its diagonal.
theorem diagonalLift (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hc : 0 < lift v μ z f → m≤a) :
    Holds v (pulse f f^(m*m))
      (((m*m:ℕ):ℚ)*price v μ z f f+μ*((m:ℚ)*(m*lift v μ z f)-taxCap a (m*lift v μ z f))) := by
  let x := (m:ℚ)*lift v μ z f
  have ha : (0:ℚ)≤a := Nat.cast_nonneg _
  have hl := lift_nonneg hz hμ hf
  have hn := Nat.cast_nonneg (α:=ℚ) m
  rcases le_total x (a:ℚ) with h|h
  · have hc' : taxCap a x=x^2 := min_eq_left (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
    refine ((pulse_plain hz hμ hf).pow (m*m)).mono ?_
    rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
    unfold x
    push_cast
    exact le_of_eq (by ring)
  rcases hl.eq_or_lt with h₀|h₀
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono ?_
    rw [←h₀,mul_zero,mul_zero,taxCap]
    simp
  have hm : (m:ℚ)≤a := by exact_mod_cast hc h₀
  have hc' : taxCap a x=(a:ℚ)^2+(x-a)^2 :=
    min_eq_right (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
  rcases le_total ((a:ℚ)+m) x with hx|hx
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr ?_)))
    rw [show taxCap a (m*lift v μ z f)=_ from hc']
    change (m:ℚ)*x≤_
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
      mul_nonneg ha (sub_nonneg.mpr hm)]
  by_cases he : m=0
  · subst m
    refine ((pulse_price hz hμ hf hf).pow (0*0)).mono ?_
    simp [taxCap]
  have hL : 1≤lift v μ z f := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<m by positivity)
    rw [mul_one]
    exact hm.trans h
  refine ((pulse_extra hz hμ hf hL).pow (m*m)).mono ?_
  rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
  have hd := mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx))
  unfold x at hd ⊢
  push_cast
  linarith only [hd]

theorem compressed (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) :
    Holds v (collision h l)
      (2*l*score v 0 h+μ*(2*a*(lift v μ z h-a))) := by
  let wgt := fun f => (copies h f:ℚ)*lift v μ z f
  let adjFee := fun f => μ*(copies h f*wgt f-taxCap a (wgt f))
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        (if g=f then adjFee f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      exact diagonalLift hz hμ (good hh hf).1.ne_zero (ht f hf)
    rw [ite_eq_right he,add_zero]
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  have hdiag (f) (hf : f ∈ parts h) :
      (∑ g∈parts h,if g=f then adjFee f else 0)=adjFee f := by rw [sum_ite_eq',ite_eq_left hf]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hdiag,total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hx : (∑ f∈parts h,wgt f)=lift v μ z h := (lift_sum v μ z hh).symm
  have hd := tax_sum (parts h) wgt a (Nat.cast_nonneg _)
    (fun f hf => mul_nonneg (Nat.cast_nonneg _) (lift_nonneg hz hμ (good hh hf).1.ne_zero))
  rw [hx] at hd
  have h₁ := mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hμ.le
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  unfold adjFee wgt
  unfold wgt at h₁
  rw [←mul_sum,sum_sub_distrib]
  push_cast
  linarith only [h₁,h₂]

theorem strongRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) (hu : 0≤score v 0 h) (ha : (a:ℚ)≤τ) (hl' : τ≤l)
    (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*(2*a)*(τ-a)) := by
  refine (compressed ht hz hμ hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel];exact hs
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) a)
  have h₂ := mul_le_mul_of_nonneg_right (ha.trans hl') hu
  linarith only [h₁,h₂]

end Aster71.Gauge
end
end FacetPrice
