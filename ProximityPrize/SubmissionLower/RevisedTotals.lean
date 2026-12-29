import ProximityPrize.SubmissionLower.RevisedStone
import ProximityPrize.SubmissionLower.RevisedRegister
import ProximityPrize.SubmissionLower.RevisedPrincipal
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable {h : ℕ}

theorem fixed_rate (x y : ℚ) (hx : 0 ≤ x) (hl : x < 110/10) (hy : 95/100 ≤ y) :
    trimRate 84129 * x^3 ≤ y * (1/20 * (444/100*x)) * Settlement.scale := by
  have h : 0 ≤ trimRate 84129 := by norm_num [trimRate,Dual.V]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
  have h₂ := mul_le_mul_of_nonneg_right hy hx
  norm_num [trimRate,Dual.V,Settlement.scale] at h₁ ⊢
  linarith only [h₁,h₂,hx]

theorem fixed_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (th : Bounded N (z*unitC C) G C) (hl : 0 < E) (hu : E ≤ 20)
    (sel : Assignment N C z g w Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ v ∈ Δ, cut v ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (y : ℚ) (hy : 95/100 ≤ y) :
    (Δ.card:ℚ)/Settlement.scale ≤ y * ∑ P ∈ A₀, divWeight E P := by
  have hx := stationary_sum hs he th
  rw [hs.total] at hx
  have hh₀ (P : Ideal R) (_ : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  have hy₀ : 0 ≤ y := by linarith
  have hb := fee_budget hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  rw [seed_sum hs,mul_sum,mul_sum,sum_mul,← fiber_sum Δ cut hm]
  refine sum_le_sum fun P hP => ?_
  have hz := hh₀ P hP
  have hsmall := (single_le_sum hh₀ hP).trans_lt hx
  have hin : φ P ∈ P := by
    have h : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
    rwa [←hs.span P hP] at h
  have hon : On g w P (fiber Δ cut P) := by
    intro v hv F hF
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    rw [←he] at hF
    exact sel.onMark v (hs₀ h) hF
  have hfit := static_tuned u hn hh (hs.prime P hP) (hf P hP) (hsmall.trans_le (by norm_num))
    (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv => hon v hv _ hin)
  refine (hfit.trans (fixed_rate _ y hz hsmall hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)) hy₀)
    (by norm_num [Settlement.scale])

def loadFour (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ P ∈ (divisors Γ cut).image cut, divWeight E P

theorem divisor_total (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht
end Iris71.Certificate.Corridor.Section
end
end
