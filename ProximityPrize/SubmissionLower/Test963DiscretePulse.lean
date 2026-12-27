import ProximityPrize.SubmissionLower.Test963Facet
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {Φ : Type} [Field Φ] {f g h : Polynomial Φ} {a b i k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {μ τ α β η : ℚ}

theorem jump_score (hf : f ≠ 0) {x : Φ} (hs : score v 0 f < v.val x) :
    score v 0 f + 1 ≤ v.val x := by
  obtain ⟨j,_,he,_⟩ := v.first 0 hf
  rw [zero_mul, add_zero] at he
  rw [←he] at hs ⊢
  exact v.jump hs

theorem discrete_shift (hz : Holds v z 0) (hμ : 0 < μ) (hf : f ≠ 0)
    (he : 0 ≤ η) (ht : η*lift v μ z f ≤ 1) :
    Prices v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f) := by
  have hp := price_shift hz hμ hf
  refine ⟨hp.low,hp.high,hp.plain,fun i hi => ?_⟩
  rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
  · linarith only [hp.plain i hi,mul_le_mul_of_nonneg_left h he]
  have hj := jump_score hf (show score v 0 f < v.val ((taylor z f).coeff i) by
    linarith only [hp.tilt i hi,mul_lt_mul_of_pos_left h hμ])
  linarith only [hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]

theorem lift_second (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/48)
    (hf : f ≠ 0) (h : 1 < lift v μ z f) : 2 ≤ lift v μ z f := by
  obtain ⟨i,hi,he,_⟩ := v.first μ (taylor_ne z hf)
  have he' := gain_eq hμ v z f
  rw [gain,←he] at he'
  have hv := (price_shift hz hμ hf).plain i hi
  by_cases hu : 2 ≤ i
  · apply le_of_mul_le_mul_left _ hμ
    have hu' : (2:ℚ) ≤ i := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
  have hi' : (i:ℚ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
  have hg := jump_score hf (show score v 0 f < v.val ((taylor z f).coeff i) by
    linarith only [mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
  apply le_of_mul_le_mul_left _ hμ
  linarith only [hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]

def smallPart (x : ℚ) : ℚ := if x ≤ 1 then x else 0

theorem small_limits (hx : 0 ≤ α) :
    0 ≤ smallPart α ∧ smallPart α ≤ α ∧ smallPart α ≤ 1 := by
  unfold smallPart
  split <;> exact ⟨by linarith,by linarith,by linarith⟩

-- The gain is tight at x = 48, μ = 1/48. After clearing the denominator
-- the residual is 47*(x-2)*(48-x) + 46*(48-x) + 2256*(1/48-μ)*x^2.
theorem diagonal48 {x μ : ℚ} (hl : 2 ≤ x) (ht : x ≤ 48) (hc : μ ≤ 1/48) :
    μ*(x*x-x) + μ*(x-x^2/48) ≤ x-1 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht),ht,
    mul_le_mul_of_nonneg_right hc (sq_nonneg x)]

theorem discrete_diag (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/48)
    (hf : f ≠ 0) :
    Holds v (pulse f f)
      (price v μ z f f + μ*(smallPart (lift v μ z f) * smallPart (lift v μ z f)) +
        μ*(lift v μ z f - 2*(smallPart (lift v μ z f))^2 -
          (lift v μ z f - smallPart (lift v μ z f))^2/48)) := by
  rcases le_or_gt (lift v μ z f) 1 with h|h
  · refine (pulse_plain hz hμ hf).mono ?_
    rw [smallPart,ite_eq_left h,price,ite_eq_left rfl]
    exact le_of_eq (by ring)
  rw [smallPart,ite_eq_right (not_le.mpr h)]
  rcases le_or_gt (lift v μ z f) 48 with ht|ht
  · have hl := lift_second hz hμ hc hf h
    have hl' := (lt_trans zero_lt_one h)
    have hp := discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
    have hd := hp.derivative_form (inv_pos.mpr hl')
    rw [max_eq_right (sub_nonneg.mpr h.le)] at hd
    rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
    refine (resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
    rw [price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
    linarith only [diagonal48 hl ht hc]
  refine (pulse_price hz hμ hf hf).mono ?_
  rw [zero_mul,mul_zero,add_zero]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]

theorem discrete_pair (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/48)
    (hf : f ≠ 0) (hg : g ≠ 0) (hne : g ≠ f) :
    Holds v (pulse f g)
      (price v μ z f g + μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))) := by
  by_cases hx : lift v μ z f ≤ 1
  · by_cases hy : lift v μ z g ≤ 1
    · have hp := discrete_shift hz hμ hf (zero_le_one : (0:ℚ) ≤ 1) (by simpa using hx)
      have hq := discrete_shift hz hμ hg (zero_le_one : (0:ℚ) ≤ 1) (by simpa using hy)
      rw [pulse,←resultant_shift f (partner_degree f g) z,partner,ite_eq_right (Ne.symm hne)]
      refine (resultant_price hp hq zero_le_one).mono ?_
      rw [price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
      have hn := mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
      linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
    simpa only [smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
  simpa only [smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg

end Aster71.Gauge
end
