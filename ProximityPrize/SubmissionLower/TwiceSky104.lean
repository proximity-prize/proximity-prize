import ProximityPrize.SubmissionLower.TwiceSky103
import ProximityPrize.SubmissionLower.TwicePlane134
import ProximityPrize.SubmissionLower.TwiceSky084
set_option linter.all false
set_option Elab.async false

namespace Twice
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRadValue71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
theorem samples (pk : Packet g w Γ h) (lo : 980 ≤ h) (hi : h ≤ 5433)
    (hs : Δ ⊆ Γ) : PointPrice (pair g w) Δ (weight h) := by
  intro f hf hl
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact simple_bound pk lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
    (fun z hz => (ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
theorem radial_value : ValuePrice := by
  intro g w t Γ h d e m f pk lo hi hs hp hl hf ha hd hv
  refine repeat_bound (pair_injective g w).injOn (samples pk lo hi hs)
    (weight_nn h) hp hl ?_ hf ha hd hv
  rw [radius_eq,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
end Iris71.Geo.Radial
end
end

/- QuartzQuarticReady -/
section
namespace Quartz71
theorem quarticPrice : Iris71.Geo.Slope.QuarticPrice := by
  intro r g t B V F a w Γ H b h hΓ hn hx hv ha hw hb _ hc
  exact h.wide_quartic hΓ hn hx.le hv ha hw hb hc
end Quartz71
end

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
open Quartz71.Curve (Model Family selectedJet value)
open LiftCost134 (Kcost134)

theorem weight134_nn (h : ℕ) : 0 ≤ weight134 h := by unfold weight134; positivity
theorem narrow134 (hl : weight134 h*d < 3/4) : weight h*d < 1 := by
  have hq : weight h*d = (134/129:ℚ)*(weight134 h*d) := by
    unfold weight weight134
    norm_num [p7000]
    ring
  linarith only [hq,hl]
theorem val_price134 (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight134 h*d < 3/4) :
    (Kcost134 178363 (131071+h) (d,0,0,0):ℚ) ≤ 10000*cost (max knee134 (weight134 h*d)) := by
  have hx : 1000 * lamMode1 178363 (131071+h) (d,0,0,0) < 134 * p7000 :=
    (eps lo hi (narrow134 hl)).trans (by decide)
  have hu : max knee134 (weight134 h*d) < 1 := max_lt (by norm_num [knee134]) (by linarith)
  unfold Kcost134
  dsimp only
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have hc : 10 ≤ cost knee134 := by norm_num [cost,knee134]
    have hm := hc.trans (cost_mono (le_max_left ..) hu)
    push_cast
    linarith only [hm]
  refine ceil_price_of hx hu ?_
  have hr := lam_d lo hi d
  rcases le_max_iff.mp hr with hd|hd
  · have hd' : (lamMode1 178363 (131071+h) (d,0,0,0) : ℚ) ≤ 18720360 := by exact_mod_cast hd
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
    norm_num [p7000,knee134]
    linarith only [hd']
  · have hd' := Nat.cast_le (α:=ℚ) |>.mpr hd
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))
    rw [weight134]
    push_cast at hd' ⊢
    norm_num [p7000]
    linarith only [hd']
theorem num_bound134 (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight134 h*d < 3/4)
    (h₀ : 10000 * Δ.card ≤ 10000*d + 10000*e + Kcost134 178363 (131071+h) (d,0,0,0)*d*e) :
    (Δ.card:ℚ) ≤ cost (max knee134 (weight134 h*d))*(e*(d:ℚ)) + (e+(d:ℚ)) := by
  have hn : 10000 * (Δ.card:ℚ) ≤ 10000*d + 10000*e +
      (Kcost134 178363 (131071+h) (d,0,0,0):ℚ)*d*e := by exact_mod_cast h₀
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price134 lo hi hl)
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  linarith only [hd,hn]
theorem simple_bound134 (pk : Packet g w Γ h) (lo : 980 ≤ h) (hi : h ≤ 5433)
    (hs : Δ ⊆ Γ) (hf : f ≠ 0) (hl : weight134 h*depth f < 3/4)
    (hv : ∀ z ∈ Δ, aeval (pair g w z) f = 0) :
    (Δ.card:ℚ) ≤ cost (max knee134 (weight134 h*depth f))*area f + (length f+depth f) := by
  rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
  · simpa [area,depth,he] using horizontal hf he hv
  obtain ⟨r,B,V,Q,a,q,hq⟩ := pk.input lo hi
  let M : Model := ⟨r,h,w⟩
  let G : Family M Γ := ⟨g,fun z hz =>
    { bad := ⟨marks r (g z),q.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := q.degree z hz
        have h₁ := q.lower
        simp only [M]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 },q.inj⟩
  obtain ⟨F,hn,h₁,h₂,hd,ha,hf⟩ := descend hf
  have hy (z : K) : ((algebraMap BaseField Ω) ∘ selectedJet value M G z ∘ vmap) = pair g w z := by
    funext i
    fin_cases i <;> rfl
  refine num_bound134 (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
  have hp : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (degreeOf 1 f,0,0,0) < 129*p7000 := by
    simpa only [M,Int.toNat_natCast] using eps (d:=degreeOf 1 f) lo hi (narrow134 hl)
  have ht := Quartz71.Curve.value_plane134 M G (by simp [M]) (by simp [M]; omega) hs hn h₁ h₂ hd ha
    he (Nat.le_succ _) (below_p (narrow134 hl)) hp le_rfl (fun z hz => hf _ (by rw [hy];exact hv z hz))
  simpa only [M,Int.toNat_natCast] using ht
end Iris71.Geo.Radial
end


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
open Quartz71.Curve (Model Family selectedJet value)
open LiftCost134 (Kcost134)
def PointPrice134 (X₀ : K → Fin 2 → Ω) (Δ : Finset K) (μ : ℚ) :=
  ∀ f : W₂, Prime f → μ*depth f < 3/4 →
    ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) ≤
      cost (max knee134 (μ*depth f))*area f + (length f+depth f)
theorem prime_meter134 (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hc : PointPrice134 X₀ Δ μ) (hf : Prime f)
    (ha : 0 ≤ a) (hk : a ≤ b) (hd : μ*depth f*a ≤ u*b) :
    (∑ z ∈ Δ, meter c b (a*(ord (X₀ z) f:ℚ))) ≤ allowance c b a f := by
  have hL := add_nonneg (length_nn f) (depth_nn f)
  have hD := diagonal hi hf
  have hA := area_nn f
  rcases le_or_gt a (c*b) with hl|hl
  · refine (sum_le_sum (fun z (_ : z ∈ Δ) => h₀.light hb.le ha
      (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
    unfold allowance
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le) ha) hL]
  have hka : knee134*a ≤ u*b :=
    mul_le_mul hrange.1 hk ha h₀.lower
  have hbnd : max knee134 (μ*depth f)*a ≤ u*b := by
    rw [max_mul_of_nonneg _ _ ha]
    exact max_le hka hd
  obtain ⟨_,he⟩ := h₀.power hb hk hl hbnd
  have hsub : μ*depth f < 3/4 := by
    apply lt_of_mul_lt_mul_right _ ha
    have hb₀ := mul_le_mul_of_nonneg_right h₀.base hb.le
    have hb₁ := mul_le_mul_of_nonneg_right hrange.2 hb.le
    linarith only [hb₀,hb₁,hl,hd]
  have hp := hc _ hf hsub
  have h₁ (z : K) (_ : z ∈ Δ) := h₀.heavy hb hk hl (ord (X₀ z) f)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hs : ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then a*(a-c*b) else 0) =
      a*(a-c*b) * ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) := by
    rw [mul_sum]
    simp
  rw [hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hA,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem power_meter134 (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hc : PointPrice134 X₀ Δ μ) (hf : Prime f) (hm : 0 ≤ μ)
    (hd : μ*depth (f^k) ≤ u*b) : score X₀ Δ c b (f^k) ≤ bill c b (f^k) := by
  rw [← allowance_of_power hf.ne_zero]
  let a := min b (k:ℚ)
  have ha : 0 ≤ a := le_min hb.le (Nat.cast_nonneg _)
  have hk : a ≤ k := min_le_right _ _
  rw [(power_size hf.ne_zero k).2,← mul_assoc,mul_right_comm] at hd
  have he := (mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
  refine le_trans ?_ (allowance_mono h₀ hb ha hk f)
  refine le_trans (le_of_eq ?_) (prime_meter134 hi h₀ hb hrange hc hf ha (min_le_left _ _) he)
  apply sum_congr rfl
  intro z _
  rw [ord_pow hf.ne_zero,Nat.cast_mul]
  exact reduce_power hb (Nat.cast_nonneg _) _ _
theorem score_bound134 (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hc : PointPrice134 X₀ Δ μ) (hm : 0 ≤ μ)
    (hf : f ≠ 0) (hd : μ*depth f ≤ u*b) : score X₀ Δ c b f ≤ bill c b f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (hf rfl).elim
  | h1 hx => exact score_unit h₀ hb.le hx
  | hpr i hp => exact power_meter134 hi h₀ hb hrange hc hp hm hd
  | @hcp x y hq hx hy =>
    have h₁ := left_ne_zero_of_mul hf
    have h₂ := right_ne_zero_of_mul hf
    rw [depth_mul h₁ h₂, mul_add] at hd
    exact score_product hi h₀ hb.le h₁ h₂ hq
      (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
      (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))
theorem repeat_bound134 (hi : Set.InjOn X₀ (Δ:Set K)) (hc : PointPrice134 X₀ Δ μ)
    (hm : 0 ≤ μ) (hp : 0 < m) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hl : u < 1) (hu : μ*d ≤ u*m)
    (hf : f ≠ 0) (ha : degreeOf 0 f ≤ e) (hd : degreeOf 1 f ≤ d)
    (hq : ∀ z ∈ Δ, f ∈ thick (X₀ z) m) :
    (Δ.card:ℚ)*m^2 ≤ cost u*d*e + (e+(d:ℚ))*m := by
  have hb : (0:ℚ) < m := by exact_mod_cast hp
  obtain ⟨c,h₀⟩ := band (nonneg_of_mul_nonneg_left
    ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
  have hh : length f ≤ (e:ℚ) := Nat.cast_le.mpr ha
  have hv : depth f ≤ (d:ℚ) := Nat.cast_le.mpr hd
  have hz := score_bound134 hi h₀ hb hrange hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
  have he : score X₀ Δ c m f = Δ.card * ((1-c)*(m:ℚ)^2) := by
    unfold score
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro z hz
    simp only [meter,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((thick_ord hf).mp (hq z hz)))]
    ring
  rw [he] at hz
  have hr : area f ≤ (d:ℚ)*e := by
    rw [mul_comm]; exact mul_le_mul hh hv (depth_nn f) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.peak)
  unfold bill at hz
  linarith only [hz,hr,congrArg (fun t => t*(d:ℚ)*e) h₀.ratio,
    mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le)]
theorem samples134 (pk : Packet g w Γ h) (lo : 980 ≤ h) (hi : h ≤ 5433)
    (hs : Δ ⊆ Γ) : PointPrice134 (pair g w) Δ (weight134 h) := by
  intro f hf hl
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact simple_bound134 pk lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
    (fun z hz => (ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)

theorem radial_value134 (pk : Packet g w Γ h) (lo : 980 ≤ h) (hi : h ≤ 5433)
    (hs : Δ ⊆ Γ) (hp : 0 < m)
    (hr : weight134 h*d ≤ (1/2:ℚ)*m) (hf : f ≠ 0)
    (ha : degreeOf 0 f ≤ e) (hd : degreeOf 1 f ≤ d)
    (hv : ∀ z ∈ Δ, f ∈ thick ![point g w z 3,point g w z 0] m) :
    (Δ.card:ℚ)*m^2 ≤ cost (max knee134 (weight134 h*d/m))*d*e + (e+(d:ℚ))*m := by
  have hm : (0:ℚ) < m := by exact_mod_cast hp
  have hb := max_le (show knee134 ≤ (1/2:ℚ) by norm_num [knee134]) ((div_le_iff₀ hm).mpr hr)
  refine repeat_bound134 (pair_injective g w).injOn (samples134 pk lo hi hs)
    (weight134_nn h) hp ⟨le_max_left ..,hb⟩ (by linarith only [hb]) ?_ hf ha hd hv
  exact (div_le_iff₀ hm).mp (le_max_right ..)
end Iris71.Geo.Radial
end


namespace Iris71.Geo.Radial
theorem alternate : NarrowValue := by
  intro g w t Γ h d e m f pk lo hi hs hp hl hf ha hd hv
  exact radial_value134 pk lo hi hs hp hl hf ha hd hv
end Iris71.Geo.Radial
end Twice
