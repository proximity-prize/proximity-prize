import ProximityPrize.SubmissionLower.DiscretePulse
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false

/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {Φ : Type} [Field Φ] {f g h : Polynomial Φ} {a b i k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {μ τ α β η : ℚ}

theorem small_loss {ι : Type} (I : Finset ι) (liftSum S : ι → ℚ) (q : ℚ)
    (h : ∀ i ∈ I, 0 ≤ S i ∧ S i ≤ liftSum i ∧ S i ≤ q) :
    (∑ i∈I, (2*(S i)^2 + (liftSum i - S i)^2/40)) - (∑ i∈I, S i)^2 ≤
      q^2 + ((∑ i∈I, liftSum i)-q)^2/39 := by
  classical
  let U := ∑ i∈I, S i
  let V := ∑ i∈I, (liftSum i - S i)
  have hv : V = (∑ i∈I, liftSum i) - U := sum_sub_distrib liftSum S
  have hn (i) (hi : i∈I) : 0 ≤ liftSum i - S i := sub_nonneg.mpr (h i hi).2.1
  have hs : (∑ i∈I, (2*(S i)^2 + (liftSum i - S i)^2/40)) ≤
      ∑ i∈I, (2*q*S i + V*(liftSum i-S i)/40) := by
    refine sum_le_sum fun i hi => ?_
    have h₁ := mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
    have h₂ := mul_le_mul_of_nonneg_right (show liftSum i - S i ≤ V from single_le_sum hn hi) (hn i hi)
    nlinarith only [h₁,h₂]
  conv_rhs at hs => rw [sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
  change _ ≤ 2*q*U+V*V/40 at hs
  have he : (∑ i∈I, liftSum i) = U+V := by linarith only [hv]
  rw [he]
  change _ - U^2 ≤ q^2 + (U+V-q)^2/39
  nlinarith only [hs,sq_nonneg (40*(U-q)+V)]

theorem discrete_base (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hc : μ ≤ 1/48) (hh : h≠0) (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h +
      μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)) := by
  let liftSum := fun f => (copies h f:ℚ)*lift v μ z f
  let S := fun f => (copies h f:ℚ)*smallPart (lift v μ z f)
  let T := fun f => 2*(S f)^2+(liftSum f-S f)^2/40
  let D := fun f => (copies h f:ℚ)*liftSum f-T f
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        μ*(S f*S g)+(if g=f then μ*D f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      refine ((discrete_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
      unfold D T S liftSum
      push_cast
      exact le_of_eq (by ring)
    rw [ite_eq_right he,add_zero]
    refine ((discrete_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
    unfold S
    push_cast
    exact le_of_eq (by ring)
  have hd (f) (hf : f∈parts h) :
      (∑ g∈parts h,if g=f then μ*D f else 0)=μ*D f := by rw [sum_ite_eq',ite_eq_left hf]
  have hS : (∑ f∈parts h,∑ g∈parts h,μ*(S f*S g)) = μ*(∑ f∈parts h,S f)^2 := by
    simp_rw [←mul_sum]
    rw [←sum_mul,pow_two]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
  have hD : (∑ f∈parts h,D f) = (∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
      (∑ f∈parts h,T f) := sum_sub_distrib (fun f => (copies h f:ℚ)*liftSum f) T
  rw [hD] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hT : (∑ f∈parts h,T f) - (∑ f∈parts h,S f)^2 ≤
      (a:ℚ)^2 + (lift v μ z h-a)^2/39 := by
    rw [lift_sum v μ z hh]
    apply small_loss (parts h) liftSum S a
    intro f hf
    have hx := lift_nonneg hz hμ (good hh hf).1.ne_zero
    obtain ⟨h₁,h₂,h₃⟩ := small_limits hx
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
    rcases hx.eq_or_lt with he|he
    · unfold S
      rw [←he,smallPart,ite_eq_left zero_le_one,mul_zero]
      positivity
    have ha : (copies h f:ℚ) ≤ a := by exact_mod_cast ht f hf he
    exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
      (by simpa using ha)
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hT hμ.le,h₂]

def discreteWidth (τ k : ℚ) := (38*τ+40*k)/39

theorem discreteRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hc : μ ≤ 1/48) (hh : h≠0) (hl : h.natDegree≤l) (hu : 0≤score v 0 h)
    (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*discreteWidth τ a*(τ-a)) := by
  refine (discrete_base ht hz hμ hc hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel]; exact hs
  have hn := (Nat.cast_nonneg (α:=ℚ) a).trans ha
  have h₁ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 76*τ+2*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show 76*τ+2*a ≤ 78*(l:ℚ) by linarith only [ha,hl']) hu
  have h₃ := mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
  unfold discreteWidth
  linarith only [h₁,h₂,h₃]

end Aster71.Gauge
end
