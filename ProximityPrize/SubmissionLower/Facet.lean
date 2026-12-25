import ProximityPrize.SubmissionLower.Arc027
set_option autoImplicit false
set_option Elab.async true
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
