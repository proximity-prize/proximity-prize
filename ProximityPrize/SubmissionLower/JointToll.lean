import ProximityPrize.SubmissionLower.Arc028
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem moving_gain_exact (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) (hb : a≤copies h f) (he : coeffDer δ f≠0) :
    Holds v (moving δ h l a) ((a:ℚ)*copies h f) := by
  have step (g) (hg : g ∈ parts h) :
      Holds v (trial δ h g l^quota δ h a g)
        (l*(copies h g*score v 0 g)+(if g=f then ((a:ℚ)*copies h f) else 0)) := by
    by_cases hgf : g=f
    · subst g
      rw [quota,ite_eq_left ⟨hb,he⟩,ite_eq_left rfl]
      refine ((strong_trial hv hz hc hμ hu hh hf hl ha).pow a).mono ?_
      have h₁ : (a:ℚ)≤copies h f := by exact_mod_cast hb
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
        (monic_nonpos v (good hh hf).2.1)
      have h₄ := mul_le_mul_of_nonpos_right h₁ h₃
      linarith only [h₄]
    rw [ite_eq_right hgf,add_zero]
    refine ((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
    have h₁ : (quota δ h a g:ℚ)≤copies h g := by exact_mod_cast (quota_le δ h a g).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hg).2.1)
    rw [mul_left_comm (l:ℚ)]
    exact mul_le_mul_of_nonpos_right h₁ h₂
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Local.combined (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l (a+1)) ≤ y →
      collision h l ≠ 0 → moving δ h l (a+1) ≠ 0 →
      (a:ℚ) < τ → 1 ≤ x/(μ*τ*(τ-a)) + y/((a+1:ℚ)*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
  have h₂ : 0 < (a+1:ℚ)*τ := by positivity
  have h₃ := hv.sloped hz hh hu hs
  by_cases ht' : free v μ z h a
  · have hr := (retained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
    exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
  let F := (parts h).filter (fun f => 0 < lift v μ z f)
  have ha' : ∃ f ∈ F, a < copies h f := by
    unfold free at ht'
    push Not at ht'
    obtain ⟨f,hf,hg,hb⟩ := ht'
    exact ⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
  obtain ⟨g,hg,hb⟩ := ha'
  obtain ⟨f,hf,hmax⟩ := exists_max_image F (copies h) ⟨g,hg⟩
  have hb' := hb.trans_le (hmax g hg)
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have hfree : free v μ z h (copies h f) := fun j hj pos =>
    hmax j (mem_filter.mpr ⟨hj,pos⟩)
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
  have hm' := (moving_gain_exact hd hz hc hμ hu hh hf hl hg
    (show a+1≤copies h f from hb') hd' hn₂).trans hyx
  rw [Nat.cast_add,Nat.cast_one] at hm'
  have hz₁ : (copies h f:ℚ)/τ ≤ y/((a+1:ℚ)*τ) := by
    rw [le_div_iff₀ h₂]
    field_simp
    linarith only [hm']
  by_cases ht'' : (copies h f:ℚ)≤τ
  · have hc' := (retained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hz₂ : (τ-copies h f)/τ ≤ x/(μ*τ*(τ-a)) := by
      rw [le_div_iff₀ h₁]
      calc
        _ = μ*(τ-copies h f)*(τ-a) := by field_simp
        _ ≤ μ*(τ-copies h f)*τ := mul_le_mul_of_nonneg_left (by simp)
          (mul_nonneg hμ.le (sub_nonneg.mpr ht''))
        _ ≤ x := by linarith only [hc']
    refine le_trans ?_ (add_le_add hz₂ hz₁)
    rw [← add_div,sub_add_cancel,div_self ht.ne']
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le)
    (le_trans ((one_le_div ht).mpr (le_of_not_ge ht'')) hz₁)

end Aster71.Gauge
end
