import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedPayment
import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.RevisedCut
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox Settlement
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C M : ℕ} {E z : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor

def ceilingFee (d : Settlement.Frame) :=
  max d.trim (max (Settlement.Frame.four 6 - 2435/1000*d.pay)
    (Settlement.Frame.four 7 - 2499/1000*d.pay))

theorem fee_valid (d : Settlement.Frame) (u : ℚ) (h : 0 ≤ d.pay) (hl : d.trim ≤ u)
    (hb : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F →
      6 ≤ wt (seedF slots 1) F → ceilingFee d ≤ u) :
    Available F (d.pay*Settlement.scale) (u*Settlement.scale) := by
  unfold Settlement.Frame.trim at hl
  obtain ⟨ht,hl⟩ := max_le_iff.mp hl
  obtain ⟨h5,h4⟩ := max_le_iff.mp hl
  refine ⟨mul_nonneg h (by norm_num [Settlement.scale]),?_,?_,?_,?_,?_⟩
  · unfold Settlement.scale;linarith only [ht]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h4 ⊢
    linarith only [h4]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h5 ⊢
    linarith only [h5]
  · intro hx hy h₆
    have h6 := (max_le_iff.mp (max_le_iff.mp (hb hx hy h₆)).2).1
    norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h6 ⊢
    linarith only [h6]
  intro hx hy h₇
  have h7 := (max_le_iff.mp (max_le_iff.mp (hb hx hy (by omega))).2).2
  norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h7 ⊢
  linarith only [h7]

theorem charge_of_shadow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hf : Force N (z*unitC C) C F)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + loss := by
  have ha : Available F (d.pay*Settlement.scale) (loss*Settlement.scale) := by
    refine fee_valid d loss hp hl ?_
    intro hx hy h₆
    rcases ss.tagAlternative b with q|q
    · exact hw q
    have hb := (q hf).2 hx hy
    omega
  have h₁ := ha.bound u hs hf.1 (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P))
    (loss : ℚ) (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + loss := by
  refine charge_of_shadow d hp ss b (hr.force ?_) u hs (sel.product hs hc hr) loss hl hw
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
end Iris71.Certificate.Corridor.Section
end
end
