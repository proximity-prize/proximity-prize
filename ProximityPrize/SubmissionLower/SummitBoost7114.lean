import ProximityPrize.SubmissionLower.Ribbon7112
import ProximityPrize.SubmissionLower.RibbonJoint
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.SectionScaled
import ProximityPrize.SubmissionLower.SectionPaid
import ProximityPrize.SubmissionLower.SectionWeights
import ProximityPrize.SubmissionLower.SectionDiscount
import ProximityPrize.SubmissionLower.SectionScaleBox
import ProximityPrize.SubmissionLower.CardRank

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

section BoostGap
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gap
open Finset
variable {ι : Type*} {I : Finset ι} {weight m f : ι → ℚ}
variable {E V y «Y» c W a t z η : ℚ}

structure Boost (E t A c η : ℚ) : Prop where
  one : 9/10 ≤ A
  save : 1 ≤ A*η
  mid : c^2 ≤ t*(A*c-1)
  high : 2*E ≤ t*A*(2*A-1)
  budget : 2*E ≤ t*A

theorem Boost.middle {A : ℚ} (H : Boost E t A c η) (he : 3 ≤ E) (ht : 0 < t)
    (hl : c ≤ z) (hu : z ≤ 2) : z^2 ≤ t*(A*z-1) := by
  have h4 : 4 ≤ t*(2*A-1) := by
    have h₁ := mul_nonneg ht.le (show 0 ≤ 4*A-3 by linarith only [H.one])
    linarith only [h₁,H.budget,he]
  rcases le_total (z+c) (t*A) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h),H.mid]
  · have hh : t*A ≤ z+2 := by linarith only [hl,hu,h]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]

theorem Boost.large {A : ℚ} (H : Boost E t A c η) (ht : 0 < t) (hz : 2 ≤ z) :
    E*z^2 ≤ t*(A*z*(A*z-1)) := by
  have ha : 0 < A := by linarith only [H.one]
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have h₁ := mul_le_mul_of_nonneg_right H.high (sq_nonneg z)
  have h₂ := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ t*A*z by positivity)
  linarith only [h₁,h₂]

theorem Boost.support {A : ℚ} (H : Boost E t A c η) (he₀ : 3 ≤ E) (ht : 0 < t)
    (hz₀ : c ≤ z) :
    ∃ d : ℚ, 0 < d ∧ ∀ m f : ℚ, m*(m-1) ≤ f → ((m ≤ z ∧ (z < 2 → m ≤ 1)) ∨ E*(m-1) ≤ f) →
      d*(m-A*z) ≤ t*f-E*z^2 := by
  have he : 1 < E := by linarith
  by_cases hsmall : z < 2
  · have hh := H.middle he₀ ht hz₀ hsmall.le
    refine ⟨t*E,mul_pos ht (by linarith),?_⟩
    intro m f hq hm
    have hfm : E*(m-1) ≤ f := by
      rcases hm with hm|hm
      · have h₀ : 0 ≤ E-m := by linarith only [hm.2 hsmall,he]
        linarith only [mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
      exact hm
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ E by linarith),
      mul_le_mul_of_nonneg_left hfm ht.le]
  have htwo := le_of_not_gt hsmall
  have hA : 0 < 2*A*z-1 := by
    linarith only [mul_le_mul htwo H.one (by norm_num : (0:ℚ) ≤ 9/10) (by linarith only [htwo] : 0 ≤ z)]
  refine ⟨t*(2*A*z-1), mul_pos ht hA, ?_⟩
  intro m f hq _
  have h := mul_nonneg ht.le (sq_nonneg (m - A*z))
  linarith only [H.large ht htwo, mul_le_mul_of_nonneg_left hq ht.le,h]

theorem Bill.boost (B : Bill I weight m f E V y «Y» c)
    (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (H : Boost E (W/(V*«Y»^2)) (a*«Y») c η)
    (cap : y/«Y» < η → y/«Y» < c → (∑ i ∈ I, weight i*m i) ≤ 2*E*V*«Y»*y) :
    (∑ i ∈ I, weight i*m i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  let t := W/(V*«Y»^2)
  let z := y/«Y»
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := pos_of_mul_pos_left (by linarith only [H.one] : 0 < a*«Y») hY.le
  have hy := hY.trans_le B.degree
  by_cases hs : z < η ∧ z < c
  · apply (cap hs.1 hs.2).trans
    have hp : 2*E*V*«Y» ≤ W*a := by
      have hh := H.budget
      change 2*E ≤ W/(V*«Y»^2)*(a*«Y») at hh
      field_simp at hh
      linarith only [hh]
    exact (mul_le_mul_of_nonneg_right hp hy.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (by positivity))
  by_cases hlow : z < c
  · have hunit : 1 ≤ a*y := by
      have hc := H.save.trans (mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => hs ⟨h,hlow⟩))
        (show 0 ≤ a*«Y» by positivity))
      have hzy : a*«Y»*z = a*y := by unfold z; field_simp
      rwa [hzy] at hc
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      ((B.low hlow i hi).trans hunit) (hw i hi)
  obtain ⟨d,hd,hs'⟩ := H.support he ht (le_of_not_gt hlow)
  have hlocal : ∀ i ∈ I, d*(weight i*m i - weight i*(a*y)) ≤
      t*(weight i*f i) - weight i*(E*z^2) := by
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hs' _ _ (B.quad i hi) (B.alt i hi)) (hw i hi)
    have heq : a*«Y»*z = a*y := by unfold z; field_simp
    rw [← heq]
    change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
    linarith only [h]
  have hsum := sum_le_sum hlocal
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul] at hsum
  have he' : 0 < E := by linarith
  have hbez : t * (∑ i ∈ I, weight i*f i) ≤ (∑ i ∈ I, weight i) * (E*z^2) := by
    calc
      _ ≤ t * (E*V*y^2) := mul_le_mul_of_nonneg_left B.bezout ht.le
      _ = W * (E*z^2) := by unfold t z; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)

end Iris71.Gap
end
end BoostGap

section BoostSection
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset

namespace Iris71
def SectionAt (d : ℕ) (R v z a T : ℚ) : Prop :=
  ∃ L : ℕ → ℚ, L 0 = R ∧ L 672 = 0 ∧
    ∀ i < 672, L i ≤ L (i+1) ∨ ∃ x y : ℚ,
      0 < x ∧ x ≤ (1-(i:ℚ)/672) ∧ 0 ≤ y ∧
      L i ≤ L (i+1) + (d:ℚ)*(103/69200)*(x*y^(d-2)) ∧
      (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2 ≤ T^2*x*(x-y)

def SectionLine (d : ℕ) (a T c : ℚ) : Prop :=
  0 < c ∧ ∀ x y g : ℚ, 0 < x → 0 ≤ y → 0 ≤ g → g^2 ≤ x*(x-y) →
    (c^(d-1))*(x*y^(d-2)) ≤ (a*x-T*g)^(d-1) ∧ 0 ≤ a*x-T*g
end Iris71

namespace Iris71.SectionLine
variable {d : ℕ} {a₀ T₀ c₀ D₀ a₁ T₁ c₁ D₁ t : ℚ}

private theorem weighted_pos (ht : 0 ≤ t) (hu : t ≤ 1) (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    0 < (1-t)*c₀+t*c₁ := by
  rcases hu.eq_or_lt with rfl|hlt
  · simpa using h₁
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) h₀) (mul_nonneg ht h₁.le)

private theorem weighted_power {n : ℕ} {m A B u v : ℚ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c₀) (hc' : 0 < c₁)
    (ha : 0 ≤ A) (hp : c₀^n*m ≤ A^n) (h : A*c₁ ≤ B*c₀) :
    (u*c₀+v*c₁)^n*m ≤ (u*A+v*B)^n := by
  have hq := mul_le_mul_of_nonneg_left h hv
  have hle : (u*c₀+v*c₁)*A ≤ c₀*(u*A+v*B) := by linarith only [hq]
  apply le_of_mul_le_mul_left _ (pow_pos hc n)
  calc
    _ = (u*c₀+v*c₁)^n*(c₀^n*m) := by ring
    _ ≤ (u*c₀+v*c₁)^n*A^n := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ((u*c₀+v*c₁)*A)^n := (mul_pow ..).symm
    _ ≤ (c₀*(u*A+v*B))^n := pow_le_pow_left₀ (by positivity) hle _
    _ = _ := mul_pow ..

theorem mix (hd : GoodDim d) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₀ : SectionLine d a₀ T₀ c₀) (h₁ : SectionLine d a₁ T₁ c₁) :
    SectionLine d ((1-t)*a₀+t*a₁) ((1-t)*T₀+t*T₁) ((1-t)*c₀+t*c₁) := by
  refine ⟨weighted_pos ht hu h₀.1 h₁.1,?_⟩
  intro x y g hx hy hg hsq
  obtain ⟨hp,ha⟩ := h₀.2 x y g hx hy hg hsq
  obtain ⟨hq,hb⟩ := h₁.2 x y g hx hy hg hsq
  have hw : 0 ≤ 1-t := sub_nonneg.mpr hu
  rw [show ((1-t)*a₀+t*a₁)*x-((1-t)*T₀+t*T₁)*g =
    (1-t)*(a₀*x-T₀*g)+t*(a₁*x-T₁*g) by ring]
  refine ⟨?_,add_nonneg (mul_nonneg hw ha) (mul_nonneg ht hb)⟩
  rcases le_total ((a₀*x-T₀*g)*c₁) ((a₁*x-T₁*g)*c₀) with h|h
  · exact weighted_power hw ht h₀.1 h₁.1 ha hp h
  rw [add_comm ((1-t)*c₀),add_comm ((1-t)*(a₀*x-T₀*g))]
  exact weighted_power ht hw h₁.1 h₀.1 hb hq h

private theorem weighted_agm {η a c D C B : ℚ} (hd : GoodDim d)
    (hη : 0 < η) (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B)
    (hf : η*D^d ≤ a*c^(d-1)) :
    (d:ℚ)*η*C*B^(d-1)*D ≤ a*C^d + ((d:ℚ)-1)*η*B^d*c := by
  have h := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ (η*B^d)^(d-1)*C^d by positivity)
  have hpow : (η*C*B^(d-1)*D)^d ≤ a*C^d * (η*B^d*c)^(d-1) := by
    rcases hd with rfl|rfl <;> norm_num at h ⊢ <;> linarith only [h]
  have q := hd.agm (by positivity) (by positivity) hpow
  linarith only [q]

theorem fit (hd : GoodDim d) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₀ : SectionLine d a₀ T₀ c₀) (h₁ : SectionLine d a₁ T₁ c₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hf₀ : (672*103/69200:ℚ)*D₀^d ≤ a₀*c₀^(d-1))
    (hf₁ : (672*103/69200:ℚ)*D₁^d ≤ a₁*c₁^(d-1)) :
    (672*103/69200:ℚ)*((1-t)*D₀+t*D₁)^d ≤
      ((1-t)*a₀+t*a₁)*((1-t)*c₀+t*c₁)^(d-1) := by
  let C := (1-t)*c₀+t*c₁
  let B := (1-t)*D₀+t*D₁
  have hC : 0 < C := weighted_pos ht hu h₀.1 h₁.1
  have hw : 0 ≤ 1-t := sub_nonneg.mpr hu
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hw hD₀) (mul_nonneg ht hD₁)
  have p := mul_le_mul_of_nonneg_left (weighted_agm hd (by norm_num) ha₀ h₀.1 hC hB hf₀) hw
  have q := mul_le_mul_of_nonneg_left (weighted_agm hd (by norm_num) ha₁ h₁.1 hC hB hf₁) ht
  apply le_of_mul_le_mul_left _ hC
  have hdB : B^(d-1)*B = B^d := by
    rw [←pow_succ,Nat.sub_add_cancel (by rcases hd with rfl|rfl <;> decide)]
  have hdC : C^(d-1)*C = C^d := by
    rw [←pow_succ,Nat.sub_add_cancel (by rcases hd with rfl|rfl <;> decide)]
  have htB := congrArg (fun b => (d:ℚ)*(672*103/69200:ℚ)*C*b) hdB
  have htC := congrArg (fun c => ((1-t)*a₀+t*a₁)*c) hdC
  dsimp only [B,C] at p q htB htC ⊢
  linarith only [p,q,htB,htC]

end Iris71.SectionLine

namespace Iris71.SectionAt
variable {d : ℕ} {a T c D R v z r : ℚ}

private theorem power_midpoint (hd : GoodDim d) {w h : ℚ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (max 0 (w-h))^d + (d:ℚ)*(2*h)*w^(d-1) ≤ (w+h)^d := by
  rcases le_total h w with hle|hle
  · rw [max_eq_right (sub_nonneg.mpr hle)]
    rcases hd with rfl|rfl
    · norm_num
      linarith only [show 0 ≤ h^3 by positivity]
    · norm_num
      linarith only [show 0 ≤ w*h^3 by positivity]
  rw [max_eq_left (sub_nonpos.mpr hle)]
  rcases hd with rfl|rfl
  · norm_num
    linarith only [show 0 ≤ w^3 by positivity,show 0 ≤ h^3 by positivity,
      show 0 ≤ (h-w)*h*w from mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hh) hw]
  · norm_num
    linarith only [show 0 ≤ (h-w)^4 by positivity,show 0 ≤ h^3*w by positivity]

private theorem line_midpoint (hc : SectionLine d a T c) (hT : 0 < T) {x y t : ℚ}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hp : (max 0 (v-z-a*(t-x)))^2 ≤ T^2*x*(x-y)) :
    0 ≤ a*t-(v-z) ∧ c^(d-1)*(x*y^(d-2)) ≤ (a*t-(v-z))^(d-1) := by
  let g := (max 0 (v-z-a*(t-x)))/T
  have hg : 0 ≤ g := div_nonneg (le_max_left ..) hT.le
  have hsq : g^2 ≤ x*(x-y) := by
    rw [show g=max 0 (v-z-a*(t-x))/T from rfl,div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
    linarith only [hp]
  obtain ⟨hb,hn⟩ := hc.2 x y g hx hy hg hsq
  have hu : a*x-T*g ≤ a*t-(v-z) := by
    rw [show T*g=max 0 (v-z-a*(t-x)) from mul_div_cancel₀ _ hT.ne']
    linarith only [le_max_right (0:ℚ) (v-z-a*(t-x))]
  exact ⟨hn.trans hu,hb.trans (pow_le_pow_left₀ hn hu _)⟩

private theorem area_midpoint (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hc : SectionLine d a T c) :
    a*c^(d-1)*R ≤ (672*103/69200:ℚ)*(max 0 ((1345/1344)*a-(v-z)))^d := by
  obtain ⟨L,h₀,h₁,hstep⟩ := h
  let t (i : ℕ) : ℚ := 1-(i:ℚ)/672
  let u (i : ℕ) := max 0 (a*t i-(v-z)+a/1344)
  have hpos : 0 < a*c^(d-1) := mul_pos ha (pow_pos hc.1 _)
  have next (i : ℕ) : u (i+1) = max 0 (a*t i-(v-z)-a/1344) := by
    unfold u t
    congr 1
    push_cast
    ring
  have bound (i : ℕ) (hi : i ≤ 672) :
      a*c^(d-1)*L i ≤ (672*103/69200:ℚ)*(u i)^d := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [h₁,mul_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg (le_max_left ..) _)
    | of_succ i hi ih =>
      rw [next] at ih
      rcases hstep i hi with hl|⟨x,y,hx,_,hy,hl,hp⟩
      · refine (mul_le_mul_of_nonneg_left hl hpos.le).trans (ih.trans ?_)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (le_max_left ..)
          (max_le_max le_rfl (by linarith only [ha])) _
      obtain ⟨hw,hb⟩ := line_midpoint (t:=t i) hc hT hx hy hp
      unfold u
      rw [max_eq_right (add_nonneg hw (show 0 ≤ a/1344 by positivity))]
      have h₁ := mul_le_mul_of_nonneg_left hl hpos.le
      have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ a*(d:ℚ) by positivity)
      have h₃ := power_midpoint hd hw (show 0 ≤ a/1344 by positivity)
      linarith only [ih,h₁,h₂,h₃]
  have hu : u 0 = max 0 ((1345/1344)*a-(v-z)) := by
    unfold u t
    congr 1
    push_cast
    ring
  have hfin := bound 0 (by decide)
  rwa [h₀,hu] at hfin

theorem midpoint_le (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hD : 0 ≤ D) (hc : SectionLine d a T c)
    (fit : (672*103/69200:ℚ)*D^d ≤ a*c^(d-1)) (hr : 0 ≤ r)
    (ht : r^d ≤ R) (hR : 0 < R) : v ≤ z + (1345/1344)*a - D*r := by
  have n : d ≠ 0 := by rcases hd with rfl|rfl <;> decide
  have b := area_midpoint h hd ha hT hc
  have hu : 0 < (1345/1344)*a-(v-z) := by
    by_contra! h'
    rw [max_eq_left h',zero_pow n,mul_zero] at b
    exact (not_lt_of_ge b) (mul_pos (mul_pos ha (pow_pos hc.1 _)) hR)
  rw [max_eq_right hu.le] at b
  have hv : D*r ≤ (1345/1344)*a-(v-z) := by
    apply le_of_pow_le_pow_left₀ n hu.le
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 672*103/69200 by norm_num)
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul fit ht (pow_nonneg hr _) (mul_pos ha (pow_pos hc.1 _)).le).trans b
  linarith only [hv]

theorem midpoint (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hD : 0 ≤ D) (hc : SectionLine d a T c)
    (fit : (672*103/69200:ℚ)*D^d ≤ a*c^(d-1)) (hr : 0 ≤ r)
    (ht : r^d < R) : v ≤ z + (1345/1344)*a - D*r :=
  h.midpoint_le hd ha hT hD hc fit hr ht.le ((pow_nonneg hr _).trans_lt ht)

end Iris71.SectionAt
end
end BoostSection

section BoostMotion
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71
open Finset

structure MotionB extends Motion where
  gain : ℚ

structure SharpRateB (P : MotionB) (cut : ℚ) (W a T : ℚ) : Prop where
  heavy : 3 ≤ P.E
  weight : 0 < W
  coefficient : 0 < a
  scale : 0 < T
  second : P.E*P.V ≤ T^2*W
  moving : Gap.Rate P.E (W/(P.V*P.Y^2)) (a*P.Y) cut ∨
    Gap.Boost P.E (W/(P.V*P.Y^2)) (a*P.Y) cut P.gain
  fixed : StaticRate P.C P.L P.A P.f W a

namespace MotionB
open Motion
variable {ι κ : Type*}

def SharpFactor (P : MotionB) (cut : ℚ) (I : Finset ι) (weight N order : ι → ℚ) (y : ℚ) : Prop :=
  (0 ≤ y ∧ ∀ i ∈ I, order i ≤ 0) ∨
  (∃ cost, Gap.Bill I weight order cost P.E P.V y P.Y cut ∧
    (y/P.Y < P.gain → y/P.Y < cut → (∑ i ∈ I, weight i*order i) ≤ 2*P.E*P.V*P.Y*y)) ∨
  (∃ J ⊆ I, ∃ D : ℚ, 0 ≤ D ∧
    (D < P.L → (∑ i ∈ J, N i) ≤ P.A*D^3) ∧
    P.E*D ≤ P.C*y ∧ (∑ i ∈ I, weight i*order i) ≤ P.E * ∑ i ∈ J, weight i)

def SharpLayer (κ : Type*) (P : MotionB) (cut r₁ r₂ : ℚ) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.SharpFactor cut I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ 1-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)

def ScaledLayer (ρ : ℚ) (κ : Type*) (P : MotionB) (cut r₁ r₂ : ℚ) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧ r₁ ≤ ρ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.SharpFactor cut I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ ρ-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)

structure TimedB (F : MotionB) (cut : ℚ) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type} (I : Finset ι) (w t n : ι → ℚ) (z s c b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*w i ≤ n i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (z < L.level i → P.atClock (L.level i-z) s c b Q) ∧
      Motion.Alignment P mode U ∧
      F.SharpLayer ℕ cut U.r₁ U.r₂ J w t n (L.R i) (L.level i)
  sectionAt : ∀ {W a T : ℚ} {J : Finset ι}, SharpRateB F cut W a T →
    J ⊆ I → W ≤ (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
      SectionAt ((if mode = 3 then 2 else 3)+1) (L.R i) (L.level i) (mean J w t) a T

variable {cut r₁ r₂ : ℚ} {P : MotionB} {I : Finset ι} {weight t N order : ι → ℚ} {y W a T : ℚ}

theorem SharpFactor.bound (F : P.SharpFactor cut I weight N order y) (H : SharpRateB P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (∑ i ∈ I, weight i * order i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  rcases F with ⟨hy,ho⟩|⟨cost,hc,hcap⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
  · exact (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
      (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
  · rcases H.moving with old|new
    · exact hc.bound H.heavy P.volume P.degree H.weight hw hm old
    · exact hc.boost H.heavy P.volume P.degree H.weight hw hm new hcap
  · exact H.fixed.group P.constant P.rate H.coefficient (by linarith only [P.heavy])
      hD H.weight hm hw hJ (fun i hi => hprice i (hJ hi)) hc hd ho

theorem sum_sharp_orderB {K : Finset κ} {mult deg : κ → ℚ} {ord : κ → ι → ℚ}
    (H : SharpRateB P cut W a T) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (hm : W ≤ ∑ i ∈ I, weight i) (hprice : ∀ i ∈ I, P.f*weight i ≤ N i)
    (hfactor : ∀ j ∈ K, 0 ≤ mult j ∧ P.SharpFactor cut I weight N (ord j) (deg j))
    {top : ℚ} (hdegree : ∑ j ∈ K, mult j * deg j ≤ top) :
    (∑ i ∈ I, weight i * ∑ j ∈ K, mult j * ord j i) ≤ (∑ i ∈ I, weight i) * (a*top) := by
  have hM : 0 ≤ ∑ i ∈ I, weight i := H.weight.le.trans hm
  calc
    (∑ i ∈ I, weight i * ∑ j ∈ K, mult j * ord j i)
      = ∑ j ∈ K, mult j * ∑ i ∈ I, weight i * ord j i := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j ∈ K, mult j * ((∑ i ∈ I, weight i) * (a * deg j)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
    _ = (∑ i ∈ I, weight i) * (a * ∑ j ∈ K, mult j * deg j) := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ (∑ i ∈ I, weight i) * (a * top) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdegree H.coefficient.le) hM

theorem SharpLayer.moving {R v : ℚ} (F : SharpLayer κ P cut r₁ r₂ I weight t N R v)
    (H : SharpRateB P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(1-r₁))) ^ 2 ≤ T ^ 2 * (r₁^2-r₂) := by
  obtain ⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(1-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_sharp_orderB H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  exact (hcost.trans hT').trans_eq (by ring)

theorem ScaledLayer.moving {ρ : ℚ} {R v : ℚ} (F : ScaledLayer ρ κ P cut r₁ r₂ I weight t N R v)
    (H : SharpRateB P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(ρ-r₁))) ^ 2 ≤ T ^ 2 * (r₁^2-r₂) := by
  obtain ⟨hp,_,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(ρ-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_sharp_orderB H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  exact (hcost.trans hT').trans_eq (by ring)

end MotionB

section Inclusion
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : MotionB}
variable {w N t : ι → ℚ} {x y v R : ℚ}
variable {cut r₁ r₂ : ℚ}

theorem MotionB.SharpFactor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.SharpFactor cut J.attach (fun i => w i) (fun i => N i) a y) :
    P.SharpFactor cut I w N (Motion.liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf,hcap⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold Motion.liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨Motion.liftZero J f,⟨hf.degree,?_,?_,?_,?_⟩,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [Motion.liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp only [Motion.liftZero,dif_neg hj];norm_num
    · intro hlow i hi
      by_cases hj : i ∈ J
      · simp only [Motion.liftZero,dif_pos hj];exact hf.low hlow ⟨i,hj⟩ (mem_attach ..)
      simp only [Motion.liftZero,dif_neg hj];exact zero_le_one
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [Motion.liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [Motion.liftZero,dif_neg hj]
      exact ⟨div_nonneg (P.degree.le.trans hf.degree) P.degree.le,fun _ => zero_le_one⟩
    · rw [Motion.sum_lift h hw]
      simp only [Motion.liftZero_eq];exact hf.bezout
    · intro hg hc
      rw [Motion.sum_lift h hw]
      simp only [Motion.liftZero_eq];exact hcap hg hc
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · intro hD'
    rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁ hD'
  rw [Motion.sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [Motion.liftZero_eq]
  exact h₃

theorem MotionB.SharpLayer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.SharpLayer κ cut r₁ r₂ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.SharpLayer κ cut r₁ r₂ I w t N R v := by
  obtain ⟨hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,S,m,y,fun j => Motion.liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,MotionB.SharpFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [Motion.sum_lift h hw]
  simp only [Motion.liftZero_eq]
  exact hs

theorem MotionB.ScaledLayer.inclusion {ρ : ℚ} (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.ScaledLayer ρ κ cut r₁ r₂ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.ScaledLayer ρ κ cut r₁ r₂ I w t N R v := by
  obtain ⟨hp,hρ,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,hρ,S,m,y,fun j => Motion.liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,MotionB.SharpFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [Motion.sum_lift h hw]
  simp only [Motion.liftZero_eq]
  exact hs

end Inclusion
end Iris71
end
end BoostMotion

section BoostMulti
set_option maxHeartbeats 5600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.MotionB}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
variable {cut : ℚ}

theorem Targets.moving_sharpB (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P.toMotion n C D (d 0) W m)
    {V₀ : Submodule K A} (q : Stage D (enlarge (liftSystem F π V₀)) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (low : rate E D n (d 0) (π f) / P.Y < cut → ∀ i ∈ U, orders N π J' C f i ≤ 1)
    (cap : rate E D n (d 0) (π f) / P.Y < P.gain → rate E D n (d 0) (π f) / P.Y < cut →
      (∑ i ∈ U, W i * orders N π J' C f i) ≤ 2*P.E*P.V*P.Y*rate E D n (d 0) (π f))
    (hl : ∀ i ∈ U, (orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∧
      (rate E D n (d 0) (π f) / P.Y < 2 → orders N π J' C f i ≤ 1)) ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.SharpFactor cut U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_sharp
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ low ?_,cap⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring

theorem layer_sharpB (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P.toMotion n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.SharpFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.SharpLayer ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee

private theorem section_profileB {V₀ : Submodule F B}
    (p : LayerData E lim V₀ (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h

theorem section_layerB {V : Submodule K A} {ρ₀ : ℚ} (p : LayerData E lim (liftSystem F π V) (n+2) R d)
    (hh : Targets N π J' U P.toMotion n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hg₀ : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : ∀ i ∈ U, g ∉ (J' i).comap π)
    (hρ : 0 ≤ ρ₀)
    (hfit : ∀ x ∈ enlarge (liftSystem F π V),
      (wt (jetF E) x:ℚ) ≤ ρ₀*88024 ∧ (wt (idxF E) x:ℚ) ≤ ρ₀*28896 ∧
      ∀ i, (wt (seedF E i) x:ℚ) ≤ ρ₀*((lim i:ℚ)+1))
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π V), π f ∣ x) →
      P.SharpFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.ScaledLayer ρ₀ ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated_scaled E p.stage p.pos p.sub hi hρ
    (fun f h => (hfit f h).1) (fun f h => (hfit f h).2.1) (fun f h => (hfit f h).2.2)
  have ht₁ : ratio d 1 ≤ ρ₀ := by
    apply (div_le_iff₀ h₀).mpr
    exact (le_add_of_nonneg_left (price_nonneg E hD hd x)).trans hprice
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨section_profileB (P:=P) p hh.size hr,ht₁,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal_scaled (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := section_paid_squares (V:=V) hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he hg₀ hsub hout
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee

end Atlas71.Multi
end
end BoostMulti

section BoostLens
set_option maxHeartbeats 5600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (A B)
open MvPolynomial (degreeOf pderiv rename)
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : MotionB}

namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}

def RebatesB (Q : MotionB) (U₀ : Finset κ) (M : κ → Ideal R) (w : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → ¬ Fixed F → SmallFactor F →
    Q.Y ≤ l₀.magnitude F → l₀.magnitude F / Q.Y < Q.gain →
    l₀.magnitude F / Q.Y < l₀.cutoff Q.toMotion →
    ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i ∧ w i ≠ 0) →
    (∑ i ∈ I, w i) ≤ 2 * Q.E * Q.V * Q.Y ^ 2

theorem rebate_freeB (h : Q.gain ≤ 1) : l₀.RebatesB Q U₀ M w := by
  intro F _ _ _ hy hs
  exact ((one_le_div Q.degree).mpr hy).not_gt (hs.trans_le h) |>.elim

theorem rebate_liftB {I : Finset κ} (hr : l₀.RebatesB Q U₀ M w) (hi : I ⊆ U₀) :
    l₀.RebatesB Q I.attach (fun k => M k) (fun k => w k) := by
  intro F hf hm hb hy hs hc S _ hS
  have H : S.image Subtype.val ⊆ U₀ := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hi j.property
  have HH := hr F hf hm hb hy hs hc (S.image Subtype.val) H (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact hS j hj)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at HH
  exact HH

theorem rebate_sumB (hr : l₀.RebatesB Q U₀ M w) (hf : Prime F)
    (hm : ¬ Fixed F) (hb : SmallFactor F)
    (hy : Q.Y ≤ l₀.magnitude F) (hs : l₀.magnitude F/Q.Y < Q.gain)
    (hc : l₀.magnitude F/Q.Y < l₀.cutoff Q.toMotion)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (ho : ∀ i ∈ U₀, Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i ≤ 1) :
    (∑ i ∈ U₀, w i * Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i) ≤
      2*Q.E*Q.V*Q.Y*l₀.magnitude F := by
  classical
  let I := U₀.filter (fun i => F ∈ M i ∧ w i ≠ 0)
  have hv := hr F hf hm hb hy hs hc I (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have hE := lt_trans zero_lt_one Q.heavy
  have hV := Q.volume
  have hY := Q.degree
  refine le_trans (b:=∑ i ∈ I, w i) ?_ (hv.trans ?_)
  · rw [show I = U₀.filter (fun i => F ∈ M i ∧ w i ≠ 0) from rfl,Finset.sum_filter]
    apply sum_le_sum
    intro i hi
    split
    · exact mul_le_of_le_one_right (hw i hi) (ho i hi)
    next h =>
      by_cases hz : w i = 0
      · simp [hz]
      have out : F ∉ M i := fun ht => h ⟨ht,hz⟩
      rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
        (mt (van_pos N (hp i).prime hf.ne_zero).mp out),Nat.cast_zero,zero_div,mul_zero]
  · rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)

theorem fixed_sharpB (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q.toMotion U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.SharpFactor (l₀.cutoff Q.toMotion) U₀ w count
      (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]

theorem per_sharpB (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q.toMotion (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q.toMotion l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hr : l₀.RebatesB Q U₀ M w) (hc : Invoices Q.toMotion U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.SharpFactor (l₀.cutoff Q.toMotion) U₀ w count
      (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F) (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_sharpB q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving_sharpB (P:=Q) (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    · intro hg hsml
      rw [he] at hg hsml ⊢
      apply l₀.rebate_sumB hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
      intro k hk
      unfold cutoff at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_integral hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]

theorem per_scaledB {V' : System} (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
    (hbox : V' ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q.toMotion (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q.toMotion l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hr : l₀.RebatesB Q U₀ M w) (hc : Invoices Q.toMotion U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π V'), l₀.π F ∣ f) :
    Q.SharpFactor (l₀.cutoff Q.toMotion) U₀ w count
      (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F) (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [p.volume];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    have hV' : V' ≠ ⊥ := by
      intro he
      have h : liftSystem Fν l₀.π V' = ⊥ := by simp [liftSystem,he]
      apply p.pos
      rw [h]
      exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e hV' hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_sharpB q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving_sharpB (P:=Q) (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    · intro hg hsml
      rw [he] at hg hsml ⊢
      apply l₀.rebate_sumB hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
      intro k hk
      unfold cutoff at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_integral hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]

theorem layer_tightB (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q.toMotion (M i)) (hr : l₀.RebatesB Q U₀ M w)
    (hc : Invoices Q.toMotion U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.SharpLayer ℕ (l₀.cutoff Q.toMotion) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_sharpB (P:=Q) p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_sharpB hthin hY q hs hm p hbox hp hl h.some hr hc)

theorem section_tightB {V' : System} {ρ₀ : ℚ} {Z₀ : R} (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y)
    (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : V' ≤ boxSpace slots Ω 88021 28892 limits)
    (hg₀ : Z₀ ≠ 0) (hsub : V' ≤ discount (N.V j₀) Z₀)
    (hout : ∀ i ∈ U₀, Z₀ ∉ M i)
    (hρ : 0 ≤ ρ₀)
    (hfit : ∀ f ∈ enlarge (liftSystem Fν l₀.π V'),
      (wt (jetF l₀.u) f:ℚ) ≤ ρ₀*88024 ∧ (wt (idxF l₀.u) f:ℚ) ≤ ρ₀*28896 ∧
      ∀ i, (wt (seedF l₀.u i) f:ℚ) ≤ ρ₀*((l₀.lim i:ℚ)+1))
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q.toMotion (M i)) (hr : l₀.RebatesB Q U₀ M w)
    (hc : Invoices Q.toMotion U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.ScaledLayer ρ₀ ℕ (l₀.cutoff Q.toMotion) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  have hvol : d₀ 0 = l₀.W := p.volume
  rw [←hvol] at h
  exact section_layerB (P:=Q) p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    hg₀ hsub (by intro i hi; rw [l₀.center (hp i)]; exact hout i hi) hρ hfit
    (fun _ => l₀.per_scaledB hthin hY q hs hm p hbox hp hl h.some hr hc)

open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height balanced_69200 weight_jet weight_idx weight_seed)
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))

def Coherent (l : Lens τ ι ν) :=
  ∃ o : (ι ⊕ ν) ≃ Fin 2, Aligned slots l.u l.e o ∧ l.lim = rest o CapA

def localMass (U₁ : System) := 6*(finrank Ω U₁:ℚ)/CapD

private theorem exposed_section
    {d : ℕ → ℕ} {U₁ U₂ : System} (o : (ι ⊕ ν) ≃ Fin 2)
    (hlim : l₀.lim = rest o CapA)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π U₁) (l₀.n+2) x d)
    (hd : 69200 * (l₀.n+1).factorial * finrank Ω U₁ ≤
          69200 * (l₀.n+1).factorial * finrank Ω U₂ +
          103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1)) :
    localMass U₁ ≤ localMass U₂ + ((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1) := by
  have hs : 6*d 0*(∏ i, (gone o CapA i + 1)) =
    ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏ i, (CapA i+1))) := by
    rw [p.volume, hlim, prod_split o CapA,
      show (l₀.n+2).factorial = (l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
    ring
  have zz := rank_jump_nat (p.stage.positive 0 (Nat.zero_le _)) hd hs
    (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  change localMass U₁ ≤ localMass U₂ + ((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
  rw [Nat.cast_add, Nat.cast_one]
  simpa only [localMass, ratio, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using zz

theorem section_boundB (hco : l₀.Coherent)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 CapA) (hjt : j₀ ≤ N.T)
    (hx : 0 < x) (hrank : x ≤ localMass (N.V j₀))
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (hprice : ∀ i ∈ U₀, Q.f*w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q.toMotion (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q.toMotion U₀ M count) (hr : l₀.RebatesB Q U₀ M w)
    {W a₀ T : ℚ} {I : Finset κ} (rate : SharpRateB Q (l₀.cutoff Q.toMotion) W a₀ T)
    (hI : I ⊆ U₀) (hw₀ : W ≤ ∑ i ∈ I, w i) :
    SectionAt (l₀.n+2) x (j₀ / unitC C) (mean I w t) a₀ T := by
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  obtain ⟨o,hA,hlim⟩ := hco
  have hhlim : ∀ i, CapA i + 1 = 3120000 ∨ CapA i + 1 = 276800 := by
    intro i;fin_cases i <;> decide
  let r : τ → ℕ := fun x => Sum.elim (fun i : Fin 3 => ![88,43,0] i)
    (fun j => if CapA (o (.inl j))+1 = 3120000 then 4643 else 412) (l₀.u.symm x)
  have rx (i : Fin 3) : r (xSlot l₀.u i) = ![88,43,0] i := by simp [r,xSlot]
  have rs (i : ι) : r (seedSlot l₀.u i) =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by simp [r,seedSlot]
  obtain ⟨s,j,c,pair,mults,hg,hout,weights⟩ := choose_sections l₀.e r (J.image M)
    (by intro p h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact (hp' ⟨k,hk⟩).1.prime)
  let g : R := ∏ i ∈ s, Koala29.Sections.factor (l₀.e (.inl (j i))) (c i)
  have gj : wt (jetF slots) g = 131 := by
    unfold g
    rw [weights _ (jetF_add slots), weight_jet hA r, rx, rx, rx];rfl
  have gi : wt (idxF slots) g = 43 := by
    unfold g
    rw [weights _ (idxF_add slots), weight_idx hA r, rx, rx];rfl
  have gs (i : ι) : wt (seedF slots (o (.inl i))) g =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by
    unfold g
    rw [weights _ (seedF_add slots _), weight_seed hA r i]
    exact rs i
  let V := fun k : ℕ => discount (N.V j₀) (g^k)
  let L := fun k : ℕ => if k = 0 then x else localMass (V k)
  refine ⟨L,if_pos rfl,?_,?_⟩
  · have hzero : V 672 = ⊥ := (hA.box_scaled hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
    change localMass (V 672) = 0
    rw [hzero,localMass,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
  intro k hk
  by_cases h : L k ≤ L (k+1)
  · exact Or.inl h
  right
  have hL : L k ≤ localMass (V k) := by
    by_cases he : k = 0
    · subst k
      have hz : V 0 = N.V j₀ := by
        ext f
        change g^0*f ∈ N.V j₀ ↔ f ∈ N.V j₀
        simp
      simpa only [L,if_pos rfl,hz] using hrank
    simp [L,he]
  have hN : L (k+1) = localMass (V (k+1)) := by simp [L]
  have hM : 0 < localMass (V k) := by
    apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
    rw [hN]
    unfold localMass
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨hv,_,hfit⟩ := hA.box_scaled hhlim hg gj gi gs hbox hk.le
  letI := (box_good slots Ω 88021 28892 CapA).2
  letI : Module.Finite Ω (V k) := Submodule.finiteDimensional_of_le hv
  let _ : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  obtain ⟨d,hd⟩ := hA.data MonomialOrder.lex l₀.card hv hM le_rfl
  have discountAB (a b : ℕ) (h₁ : a*(88+43+0) ≤ b*88024)
      (h₂ : a*(43+2*0) ≤ b*28896)
      (h₃ : ∀ i, a*(if CapA (o (.inl i))+1 = 3120000 then 4643 else 412) ≤ b*(CapA (o (.inl i))+1)) :
      a*(l₀.n+1).factorial * finrank Ω (V k) ≤
        a*(l₀.n+1).factorial * finrank Ω (discount (V k) g) +
        b*(∏ i, (gone o CapA i + 1)) * d (l₀.n+1) := by
    have hab := Koala29.Sections.balanced l₀.u (rest o CapA) s j
      (fun i => algebraMap Ω Fν (c i)) (a:=a) (b:=b)
      (by rw [mults,mults,mults,rx,rx,rx];exact h₁)
      (by rw [mults,mults,rx,rx];exact h₂)
      (by intro i;rw [mults,rs];exact h₃ i)
    exact hA.discount_rank (n:=l₀.n+1) (a:=a) (b:=b)
      (V:=V k) (H:=paddedBox l₀.u Fν (rest o CapA)) (d:=d)
      MonomialOrder.lex hv s j c l₀.card hd.stage pair hab
  have dh := discountAB 69200 103 (by decide) (by decide)
    (by intro i;rcases hhlim (o (.inl i)) with hi|hi <;> rw [hi] <;> decide)
  have hnext : discount (V k) g = V (k+1) := by
    ext f
    change g^k*(g*f) ∈ N.V j₀ ↔ g^(k+1)*f ∈ N.V j₀
    rw [pow_succ,mul_assoc]
  change 69200 * (l₀.n+1).factorial * finrank Ω (V k) ≤
    69200 * (l₀.n+1).factorial * finrank Ω (discount (V k) g) +
    103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1) at dh
  rw [hnext] at dh
  have p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (V k))
      (l₀.n+2) (localMass (V k)) d := by rw [hlim]; exact hd
  have step := l₀.exposed_section o hlim p dh
  have inside : V k ≤ boxSpace slots Ω 88021 28892 limits := by
    intro f hf
    obtain ⟨ha,hb,he⟩ := (box_mem slots).mp (hv hf)
    refine (box_mem slots).mpr ⟨ha,hb,fun n => (he n).trans ?_⟩
    fin_cases n <;> decide
  have hpw (i : J) : g^k ∉ M i := fun z =>
    hout (M i) (mem_image_of_mem M i.property) ((hp' i).1.prime.mem_of_pow_mem k z)
  have scaled : Q.ScaledLayer (1-(k:ℚ)/672) ℕ (l₀.cutoff Q.toMotion) (ratio d 1) (ratio d 2)
      I w t count (localMass (V k)) (j₀ / unitC C) := by
    apply MotionB.ScaledLayer.inclusion hj' (fun i hi hn => by
      by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
    exact l₀.section_tightB (M:=fun i : J => M i) (ax:=fun i => ax i)
      thin minY q hs hm p hjt hM inside (pow_ne_zero k hg) le_rfl
      (fun i _ => hpw i)
      (by have hkk : (k:ℚ) < 672 := by exact_mod_cast hk
          linarith only [hkk])
      (by rw [hlim];exact hfit)
      (fun i _ m _ he => Subtype.ext (hn i (hU i.property) (hne i)
        m (hU m.property) (hne m) he))
      (fun i => (hp' i).1) (fun i _ => (hp' i).2.1) (fun i _ => (hp' i).2.2.1)
      (l₀.rebate_liftB hr hU) (hc.lift hU) (fun i _ => (hp' i).2.2.2)
  have hz := scaled.moving rate (fun i hi => hw i (hI hi)) hw₀ (fun i hi => hprice i (hI hi))
  have hkx := scaled.1.pos
  have hd' := Q.good
  rw [hm.size] at hd'
  unfold GoodDim at hd'
  have hpr := prev_le (n:=l₀.n+2) (q:=ratio d) hd' hkx (p.hodge 1 (by omega))
  refine ⟨ratio d 1, ratio d 2 / ratio d 1, hkx, scaled.2.1,
    div_nonneg scaled.1.nonneg hkx.le, ?_, price_height hkx hz⟩
  rw [hN]
  exact hL.trans (step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpr (by positivity))))

structure TightSourceB (l₀ : Lens τ ι ν) (N : Net Ω (Fin 5)) (C : ℕ) (Q : MotionB)
    {μ : ℚ} (rows : Layers μ) {κ : Type} (U₀ : Finset κ) (w t count : κ → ℚ) : Prop where
  nonneg : ∀ i ∈ U₀, 0 ≤ w i
  time : ∀ i ∈ U₀, 0 ≤ t i
  price : ∀ i ∈ U₀, Q.f*w i ≤ count i
  layer : ∀ I ⊆ U₀, 0 < (∑ i ∈ I, w i) → ∀ i < rows.n, 0 < rows.R i →
    ∀ j d, j ≤ N.T → (j:ℚ)/unitC C = rows.level i →
      LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
        Q.SharpLayer ℕ (l₀.cutoff Q.toMotion) (ratio d 1) (ratio d 2) I w t count (rows.R i) (rows.level i)
  sectioned : l₀.Coherent →
    (∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 CapA) →
    (∀ i < rows.n, 0 < rows.R i → ∃ j : ℕ, j ≤ N.T ∧ (j:ℚ)/unitC C = rows.level i ∧
      rows.R i ≤ localMass (N.V j)) →
    ∀ {W a T : ℚ} {I : Finset κ}, SharpRateB Q (l₀.cutoff Q.toMotion) W a T →
      I ⊆ U₀ → W ≤ ∑ i ∈ I, w i → ∀ i < rows.n, 0 < rows.R i →
      SectionAt (l₀.n+2) (rows.R i) (rows.level i) (mean I w t) a T

theorem source_tightB (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q.toMotion E)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f*w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q.toMotion (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q.toMotion U₀ M count) (hr : l₀.RebatesB Q U₀ M w) :
    l₀.TightSourceB N C Q rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_,?_⟩
  · intro I hI _ i hi hR
    intro j d hj he hd
    let J := I.filter (fun k => w k ≠ 0)
    have hj' : J ⊆ I := filter_subset _ _
    have hU := hj'.trans hI
    have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
    have hp' (k : J) := hp k (hU k.property) (hne k)
    rw [←he]
    apply MotionB.SharpLayer.inclusion hj' (fun k hk hn => by
      by_contra hh;exact hn (mem_filter.mpr ⟨hk,hh⟩))
    exact l₀.layer_tightB (M:=fun k : J => M k) (ax:=fun k => ax k) thin minY q hs hm hd hj hR (hbox j)
      (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
      (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
      (l₀.rebate_liftB hr hU) (hc.lift hU) (fun k _ => (hp' k).2.2.2)
  · intro hco hb hl W a T I rate hI hw₀ i hi hR
    obtain ⟨j,hj,he,hj'⟩ := hl i hi hR
    rw [←he]
    exact l₀.section_boundB hco thin minY q hs hm (hb j) hj hR hj'
      hw hprice hn hp hc hr rate hI hw₀

end Lens
end Iris71.Geo
end
end BoostLens

section BoostSurvey
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (val)
open scoped Classical
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {F : MotionB}

theorem WindowSurvey.massWitness (ss : WindowSurvey N G C E tab) :
    ∀ i < tab.n, 0 < tab.R i → ∃ j : ℕ, j ≤ N.T ∧ (j:ℚ)/unitC C = tab.level i ∧
      tab.R i ≤ Lens.localMass (N.V j) := by
  intro i hi hR
  obtain ⟨j,he,hr⟩ := ss.raw i hi
  obtain ⟨k,d,hk,hk',_⟩ := ss.base.layer i hi hR
  have heq := he.trans hk'.symm
  rw [div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
  have hjk : j = k := Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
  exact ⟨j,hjk.symm ▸ hk,he,hr⟩

theorem WindowSurvey.tightBaseB (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : baseProjection.TightSourceB N C F tab I w t n) :
    F.TimedB (baseProjection.cutoff F.toMotion) 3 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderBoth,alignBoth,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.otherSynchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.tightLeftB (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : firstProjection.lens.TightSourceB N C F tab I w t n) :
    F.TimedB (firstProjection.lens.cutoff F.toMotion) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderS,alignS,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.oppositeSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.tightRightB (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : secondProjection.lens.TightSourceB N C F tab I w t n) :
    F.TimedB (secondProjection.lens.cutoff F.toMotion) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderT,alignT,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩

end Iris71.Geo
end
end BoostSurvey

section BoostDualRate
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate

structure DualRateB extends DualRate where
  gain : ℕ

structure DualRateB.Valid (C : DualRateB) (P : MotionB) (S : ℕ) (cut : ℚ) : Prop where
  den : 0 < C.d
  volume : P.E*P.V ≤ rat C.d C.second
  degree : rat C.d C.y ≤ P.Y
  quadratic : P.E^2*P.V ≤ rat C.d C.quad * (P.E-1)
  heavy : 3 ≤ P.E
  positive : 0 < cut
  intercept : P.E ≤ rat S C.u * P.Y * (P.E+1)
  slope : 2*P.E*P.V*P.Y^2 ≤ rat (S*S) C.v * P.Y * (P.E+1)
  intercept' : 1 ≤ rat S C.m * P.Y * cut
  slope' : P.V*P.Y^2*cut^2 ≤ rat (S*S) C.b * P.Y * cut
  transition : P.E ≤ rat C.d C.cross * (P.E-1)
  limit : P.C ≤ rat C.d C.base * P.L
  length : 0 ≤ P.L
  cubic : P.A*P.C^3 ≤ P.f * rat C.d C.static
  save : rat 1000 C.gain ≤ P.gain
  ceiling : 2*P.E*P.V*P.Y ≤ 2 * rat C.d C.second * rat C.d (C.y+1)

private theorem drb_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem drb_mul (a b : ℕ) : Nat.mul a b = a * b := rfl

def DualRateB.check (C : DualRateB) (S W a T : ℕ) : Bool :=
  let s2 := Nat.mul S S
  let s3 := Nat.mul s2 S
  let a2 := Nat.mul a a
  let wcd := Nat.mul W C.d
  let aw := Nat.mul a W
  let ay := Nat.mul a C.y
  Nat.ble 1 W && Nat.ble 1 a && Nat.ble 1 T &&
  Nat.ble (Nat.mul C.second s3) (Nat.mul (Nat.mul T T) wcd) &&
  ((Nat.ble (Nat.mul S C.d) ay &&
    Nat.ble (Nat.mul C.quad s3) (Nat.mul wcd a2) &&
    ((Nat.ble (Nat.add (Nat.mul C.u W) C.v) aw &&
      Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw) ||
     Nat.ble (Nat.mul C.cross S) ay)) ||
   (Nat.ble (9*S*C.d) (10*a*C.y) &&
    Nat.ble (1000*S*C.d) (a*C.y*C.gain) &&
    Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw &&
    Nat.ble (2*C.second*S^3*C.y + W*a*S*C.d^2) (2*W*a^2*C.y*C.d) &&
    Nat.ble (2*C.second*(C.y+1)*S^2) (W*a*C.d^2))) &&
  Nat.ble (Nat.mul C.base S) (Nat.mul a C.d) &&
  Nat.ble (Nat.mul C.static (Nat.mul s3 S)) (Nat.mul (Nat.mul a2 a) wcd)

variable {C : DualRateB} {S W a T : ℕ} {P : MotionB} {cut : ℚ}

private theorem DualRateB.check_boost (hS : 0 < S) (HC : C.Valid P S cut)
    (hW : 0 < W) (ha : 0 < a)
    (h : 9*S*C.d ≤ 10*a*C.y ∧ 1000*S*C.d ≤ a*C.y*C.gain ∧
      C.m*W+C.b ≤ a*W ∧
      2*C.second*S^3*C.y + W*a*S*C.d^2 ≤ 2*W*a^2*C.y*C.d ∧
      2*C.second*(C.y+1)*S^2 ≤ W*a*C.d^2) :
    Gap.Boost P.E (rat S W/(P.V*P.Y^2)) (rat S a*P.Y) cut P.gain := by
  obtain ⟨ho,hs,hm,hx,hb⟩ := h
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have hy := P.degree
  have hv := P.volume
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  have one : (9:ℚ)/10 ≤ rat S a * rat C.d C.y := by
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr ho
    push_cast at hh
    linarith only [hh]
  refine ⟨one.trans hy₀, ?_, ?_, ?_, ?_⟩
  · calc
      1 ≤ rat S a * rat C.d C.y * rat 1000 C.gain := by
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hs
        push_cast at hh ⊢
        linarith only [hh]
      _ ≤ _ := mul_le_mul hy₀ HC.save (by unfold rat; positivity) (mul_nonneg hA.le hy.le)
  · have hc := HC.positive
    have hu := slope_bound hS hm
    have h₀ := mul_le_mul_of_nonneg_right HC.intercept' hW'.le
    have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ P.Y*cut by positivity)
    field_simp
    linarith only [h₀,h₁,HC.slope']
  · have hx' : 2 * rat C.d C.second * rat C.d C.y + rat S W * rat S a ≤
        2 * rat S W * rat S a ^ 2 * rat C.d C.y := by
      unfold rat
      field_simp
      have hh := Nat.cast_le (α := ℚ) |>.mpr hx
      push_cast at hh
      linarith only [hh]
    have hCy : 0 < rat C.d C.y := by
      by_contra! hn
      linarith only [one, mul_nonpos_of_nonneg_of_nonpos hA.le hn]
    have h₁ : 2 * P.E * P.V * rat C.d C.y + rat S W * rat S a ≤
        2 * rat S W * rat S a ^ 2 * rat C.d C.y := by
      linarith only [hx',mul_le_mul_of_nonneg_right HC.volume hCy.le]
    have hbase : 2*P.E*P.V ≤ 2 * rat S W * rat S a ^ 2 := by
      apply le_of_mul_le_mul_right _ hCy
      linarith only [h₁,mul_nonneg hW'.le hA.le]
    have step := mul_nonneg (sub_nonneg.mpr hbase) (sub_nonneg.mpr HC.degree)
    have hY : 2*P.E*P.V*P.Y + rat S W*rat S a ≤ 2*rat S W*rat S a^2*P.Y := by
      linarith only [step,h₁]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (show 0 < P.V * P.Y^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hY hy.le]
  · have hb' : 2 * rat C.d C.second * rat C.d (C.y+1) ≤ rat S W * rat S a := by
      unfold rat
      field_simp
      have hh := Nat.cast_le (α := ℚ) |>.mpr hb
      push_cast at hh ⊢
      linarith only [hh]
    have hY : 2*P.E*P.V*P.Y ≤ rat S W * rat S a := by
      exact le_trans (by linarith only [HC.ceiling]) hb'
    rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < P.V * P.Y^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hY hy.le]

theorem DualRateB.check.sound (hS : 0 < S) (HC : C.Valid P S cut)
    (h : C.check S W a T = true) : SharpRateB P cut (rat S W) (rat S a) (rat S T) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have he : 0 < P.E - 1 := by linarith only [HC.heavy]
  have hy := P.degree
  have hv := P.volume
  unfold DualRateB.check at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, drb_add, drb_mul, and_assoc] at h
  obtain ⟨hW1,ha1,hT1,hq0,hcase,hb,hc0⟩ := h
  have hW : 0 < W := by omega
  have ha : 0 < a := by omega
  have hT : 0 < T := by omega
  have hq : C.second * S ^ 3 ≤ T ^ 2 * W * C.d := by
    rw [show C.second * S ^ 3 = C.second * (S * S * S) by ring,
        show T ^ 2 * W * C.d = T * T * (W * C.d) by ring]; exact hq0
  have hc : C.static * S ^ 4 ≤ a ^ 3 * W * C.d := by
    rw [show C.static * S ^ 4 = C.static * (S * S * S * S) by ring,
        show a ^ 3 * W * C.d = a * a * a * (W * C.d) by ring]; exact hc0
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  refine ⟨HC.heavy,hW',hA,rat_pos hS hT, HC.volume.trans ?_, ?_,⟨?_,?_⟩⟩
  · unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hq
    push_cast at hh
    linarith only [hh]
  · rcases hcase with ⟨hy',hq'0,hl⟩|boost
    · left
      have hq' : C.quad * S ^ 3 ≤ W * a ^ 2 * C.d := by
        rw [show C.quad * S ^ 3 = C.quad * (S * S * S) by ring,
            show W * a ^ 2 * C.d = W * C.d * (a * a) by ring]; exact hq'0
      refine ⟨?_,?_,?_⟩
      · apply le_trans _ hy₀
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hy'
        push_cast at hh
        linarith only [hh]
      · have h₁ : rat C.d C.quad ≤ rat S W * rat S a^2 := by
          unfold rat
          field_simp
          have hh := Nat.cast_le (α := ℚ) |>.mpr hq'
          push_cast at hh
          linarith only [hh]
        have hh := HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ he.le)
        calc
          P.E^2 ≤ rat S W * rat S a^2 * (P.E-1) / P.V := (le_div_iff₀ hv).mpr hh
          _ = _ := by field_simp
      · rcases hl with hl|hl
        · left
          have hE : 0 < P.E := lt_trans zero_lt_one P.heavy
          have hc := HC.positive
          constructor
          · have hu := slope_bound hS hl.1
            have h₀ := mul_le_mul_of_nonneg_right HC.intercept hW'.le
            have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ P.Y*(P.E+1) by positivity)
            field_simp
            linarith only [h₀,h₁,HC.slope]
          have hu := slope_bound hS hl.2
          have h₀ := mul_le_mul_of_nonneg_right HC.intercept' hW'.le
          have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ P.Y*cut by positivity)
          field_simp
          linarith only [h₀,h₁,HC.slope']
        · right
          have h₁ : rat C.d C.cross ≤ rat S a * rat C.d C.y := by
            unfold rat
            field_simp
            have hh := Nat.cast_le (α := ℚ) |>.mpr hl
            push_cast at hh
            linarith only [hh]
          exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
    · exact Or.inr (DualRateB.check_boost hS HC hW ha boost)
  · have h₁ : rat C.d C.base ≤ rat S a := by
      exact (div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
    exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
  · apply HC.cubic.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ P.rate.le
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hc
    push_cast at hh
    linarith only [hh]

end Iris71.Certificate
end BoostDualRate

section BoostRibbonStore
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Ribbon.Store
open Tangent Motion

section Lines
variable {a T c u D : ℚ}

private theorem quadratic_line (ha : 0 < a) (hT : 0 < T) (hc : 0 < c)
    (h : c^2 + T^2 ≤ a^2) : SectionLine 3 a T c := by
  refine ⟨hc,?_⟩
  intro x y g hx hy hg hw
  have he : 0 ≤ a^2-T^2 := by linarith only [h,sq_nonneg c]
  have ht : T ≤ a := by nlinarith only [he,ha,hT]
  have hl : g ≤ x := by nlinarith only [hw,mul_nonneg hx.le hy,hx,hg]
  have hb := mul_le_mul ht hl hg ha.le
  refine ⟨?_,sub_nonneg.mpr hb⟩
  change c^2*(x*y^1) ≤ (a*x-T*g)^2
  rw [pow_one]
  have hc' := mul_le_mul_of_nonneg_right h (mul_nonneg hx.le hy)
  have hw' := mul_le_mul_of_nonneg_left hw he
  linarith only [hc',hw',sq_nonneg (a*g-T*x)]

private theorem cubic_line (hT : 0 < T) (hD : 0 < D)
    (h : AffineFit 3 a T u c D) : SectionLine 4 a T D := by
  refine ⟨hD,?_⟩
  intro x y g hx hy hg hw
  have hu := h.pos
  have hu' : 0 ≤ 1-u^2 := by nlinarith only [hu,h.small]
  have hl : T*(3+u^2) ≤ 4*u*a := by
    have h' := h.line
    norm_num at h'
    linarith only [h']
  have hp : 4*u*D ≤ 3*T*c := by
    have h' := h.slope
    norm_num at h'
    linarith only [h']
  let x₀ := (1-u^2)*x
  have hX : 0 ≤ x₀ := mul_nonneg hu' hx.le
  have hline : T*(x₀+2*y) ≤ 4*u*(a*x-T*g) := by
    have h₁ := mul_le_mul_of_nonneg_right hl hx.le
    have h₂ : 2*u*g ≤ x+x*u^2-y := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [hw,sq_nonneg (g-x*u)]
    unfold x₀
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hT.le]
  have hpos : 0 ≤ T*(x₀+2*y) := by positivity
  refine ⟨?_,nonneg_of_mul_nonneg_right (hpos.trans hline) (by positivity)⟩
  change D^3*(x*y^2) ≤ (a*x-T*g)^3
  apply le_of_mul_le_mul_left _ (show 0 < (4*u)^3 by positivity)
  calc
    _ = (4*u*D)^3 * (x*y^2) := by ring
    _ ≤ (3*T*c)^3 * (x*y^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
    _ = (3*T)^3 * (c^3*x*y^2) := by ring
    _ ≤ (3*T)^3 * (x₀*y^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.power hx.le) (sq_nonneg _)) (by positivity)
    _ ≤ (T*(x₀+2*y))^3 := by
      have hc : 27*x₀*y^2 ≤ (x₀+2*y)^3 := by
        linarith only [mul_nonneg (sq_nonneg (x₀-y)) (show 0 ≤ x₀+8*y by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ T^3 by positivity)]
    _ ≤ (4*u*(a*x-T*g))^3 := pow_le_pow_left₀ hpos hline _
    _ = _ := by ring

private theorem section_mono {d : ℕ} {R v z z' a' T' : ℚ} (h : SectionAt d R v z a T)
    (hz : z ≤ z') (ha : a ≤ a') (hT : 0 < T) (ht : T ≤ T') :
    SectionAt d R v z' a' T' := by
  obtain ⟨L,h₀,h₁,hs⟩ := h
  refine ⟨L,h₀,h₁,?_⟩
  intro i hi
  rcases hs i hi with he|⟨x,y,hx,hx',hy,hl,hw⟩
  · exact Or.inl he
  refine Or.inr ⟨x,y,hx,hx',hy,hl,?_⟩
  have hr := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hw)
    (show 0 < T^2*x by positivity)
  have hx₀ := sub_nonneg.mpr hx'
  calc
    _ ≤ (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2 := by gcongr
    _ ≤ T^2*x*(x-y) := hw
    _ ≤ _ := by gcongr

end Lines

def Window.lineC (f : Window) (d : ℕ) := if d=3 then f.c else f.u/10000000000

def Window.sampled (f : Window) (d : ℕ) (r : Ray) :=
  let C := f.lineC d
  decide (0 < C ∧ C ≤ r.a ∧ f.D ≤ r.a ∧ 672*103*f.D^d ≤ 69200*r.a*C^(d-1)) &&
  (if d=3 then decide (C^2+r.T^2 ≤ r.a^2)
   else affineOK 3 S r.a r.T (f.u%10000000000) f.c C)

theorem Window.sampled_sound {f : Window} {ray : Ray} {d : ℕ} (hd : GoodDim d)
    (ht : 0 < ray.T) (hf : f.sampled d ray = true) :
    0 < val ray.a ∧ val f.D ≤ val ray.a ∧
    SectionLine d (val ray.a) (val ray.T) (val (f.lineC d)) ∧
    (672*103/69200:ℚ)*(val f.D)^d ≤ val ray.a*(val (f.lineC d))^(d-1) := by
  simp only [sampled,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨hc,hb,hh,hh'⟩,hl⟩ := hf
  have ha := val_pos (hc.trans_le hb)
  refine ⟨ha,val_mono hh,?_,?_⟩
  · rcases hd with rfl|rfl
    · simp only [if_true,decide_eq_true_eq] at hl
      apply quadratic_line ha (val_pos ht) (val_pos hc)
      unfold val
      rw [div_pow,div_pow,div_pow,← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hl
    · simp only [show ¬(4:ℕ)=3 by decide,if_false] at hl
      exact cubic_line (val_pos ht) (val_pos hc) (affineOK.sound (.inl rfl) sn hl)
  have h₁ : 1 ≤ d := by rcases hd with rfl|rfl <;> decide
  have hS := sp
  unfold val
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,← pow_succ' (S:ℚ),
      Nat.sub_add_cancel h₁,← div_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hS.le _)
  rw [div_le_iff₀ (by norm_num),mul_comm _ (69200:ℚ),← mul_assoc]
  exact_mod_cast hh'

def raised (a : ℕ) := up (1345*a) 1344

theorem raised_le (a : ℕ) : (1345/1344:ℚ)*val a ≤ val (raised a) := by
  have he := bound_up (a:=1345*a) (b:=1344) (by decide)
  push_cast at he
  unfold raised val
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ sp.le
  linarith only [he]

def Window.stop (f : Window) := if N < f.cut then f.cut-(N+1) else f.cut
def Window.sliced (f : Window) := if N < f.cut then f.stop else 0
def Window.billed (f : Window) (r : Ray) := if N < f.cut then raised r.a else r.a

def Window.auditB (f : Window) (d : ℕ) (r : Ray) (P : ℕ → ℕ) :=
  decide (0 < r.T ∧ f.stop ≤ N) &&
  (if N < f.cut then f.sampled d r else affineOK d S r.a r.T f.u f.c f.D) &&
  (decide (f.stop=N) || endOK d S r.a r.T (cell P f.stop))

def Window.billB (f : Window) (r : Ray) (R P : ℕ → ℕ) (l h : ℕ) :=
  let m := min h (max l f.stop)
  affineCost S r.z (f.billed r) f.D (diff R l m) l m + endCost S r.z r.T (diff P m h) m h

def Window.widthB (f : Window) (r : Ray) (R P : ℕ → ℕ) (i : ℕ) :=
  if i < f.stop then val r.z + val (f.billed r) - val f.D * val (cell R i)
  else val r.z + val r.T * val (cell P i)

def SectionMajor (d : ℕ) (r : Ray) (ρ w : ℚ) : Prop :=
  ∃ c D : ℚ, 0 < val r.a ∧ 0 ≤ D ∧ SectionLine d (val r.a) (val r.T) c ∧
    (672*103/69200:ℚ)*D^d ≤ val r.a*c^(d-1) ∧
    val r.z+(1345/1344)*val r.a-D*ρ ≤ w

variable {d l h : ℕ} {R P : ℕ → ℕ} {ray : Ray} {f : Window}

theorem Window.validB (hd : GoodDim d) (hr : Roots N S d R P)
    (hf : f.auditB d ray P = true) (i : ℕ) (hi : i < N) :
    0 ≤ f.widthB ray R P i ∧
    (if i < f.sliced then SectionMajor d ray (val (cell R i)) (f.widthB ray R P i)
      else Major d ray i (f.widthB ray R P i)) := by
  simp only [auditB,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨ht,hm⟩,ha⟩,he⟩ := hf
  have ht' := val_pos ht
  by_cases hs : i < f.stop
  · rw [widthB,if_pos hs]
    by_cases hn : N < f.cut
    · rw [if_pos hn] at ha
      rw [billed,if_pos hn,sliced,if_pos hn,if_pos hs]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := sampled_sound hd ht ha
      have hh := (mul_le_of_le_one_right (val_nn f.D) (hr.rle hi)).trans h₂
      have hq := raised_le ray.a
      refine ⟨?_,val (f.lineC d),val f.D,h₁,val_nn _,h₃,h₄,?_⟩
      · change val f.D * val (cell R i) ≤ val ray.a at hh
        linarith only [val_nn ray.z,h₁,hh,hq]
      exact sub_le_sub (add_le_add le_rfl hq) le_rfl
    rw [if_neg hn] at ha
    rw [billed,if_neg hn,sliced,if_neg hn,if_neg (Nat.not_lt_zero i)]
    have fit := affineOK.sound hd sn ha
    have h₁ := fit.tangent (rat_nonneg _ _) (hr.root i hi).2
    have h₂ := (mul_le_of_le_one_right fit.nonneg (hr.rle hi)).trans fit.bound
    have hz := add_nonneg (val_nn ray.z) (sub_nonneg.mpr h₂)
    rw [add_sub_assoc]
    exact ⟨hz,hz,fun hR m => m.height hd ht' hR h₁⟩
  have hl := le_of_not_gt hs
  have hc := hl.trans_lt hi
  have hw : f.sliced ≤ i := by unfold sliced;split <;> omega
  rw [widthB,if_neg hs,if_neg (not_lt.mpr hw)]
  have hf := endOK.sound hd sn (he.resolve_left (ne_of_lt hc))
  have hg := hf.mono hd ht' (hr.ppos hc) (hr.ple hc) (hr.ppos hi) (hr.antiP hl hi)
  have h₁ := hg.tangent hd (hr.ppos hi) (hr.ple hi) (hr.endpoint i hi).2.2
  have hz := add_nonneg (val_nn ray.z) (mul_nonneg ht'.le (val_nn (cell P i)))
  exact ⟨hz,hz,fun hR m => m.height hd ht' hR h₁⟩

private theorem section_pair {R v z a T ρ : ℚ} {r : Bool → Ray} {y : Bool → ℚ}
    (hd : GoodDim d) (hT : 0 < T) (h : SectionAt d R v z a T) (t : Blend)
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (ht : T ≤ t.side (speed r))
    (hr : 0 ≤ ρ) (hp : ρ^d < R) (hy : ∀ b, SectionMajor d (r b) ρ (y b)) :
    v ≤ t.side y := by
  obtain ⟨c₀,D₀,ha₀,hd₀,hl₀,hf₀,hw₀⟩ := hy false
  obtain ⟨c₁,D₁,ha₁,hd₁,hl₁,hf₁,hw₁⟩ := hy true
  have pos : 0 < t.side (price r) := by
    have hs := t.mono (min_le_left (val (r false).a) (val (r true).a)) (min_le_right (val (r false).a) (val (r true).a))
    rw [t.const] at hs
    exact (lt_min ha₀ ha₁).trans_le hs
  have hn := t.mono hd₀ hd₁
  rw [t.const] at hn
  have h₁ := SectionLine.mix hd t.lo t.hi hl₀ hl₁
  have h₂ := SectionLine.fit hd t.lo t.hi hl₀ hl₁ ha₀ ha₁ hd₀ hd₁ hf₀ hf₁
  have ub := (section_mono h hz ha hT ht).midpoint hd pos (hT.trans_le ht) hn h₁ h₂ hr hp
  apply ub.trans
  apply le_trans _ (t.mono hw₀ hw₁)
  simp only [front,price,Blend.side,Blend.atQ]
  exact le_of_eq (by ring)

theorem Window.integralB (hr : Roots N S d R P) (f : Window) (r : Ray)
    (hl : l ≤ h) (hh : h ≤ N) :
    segment l h (f.widthB r R P) ≤ val (f.billB r R P l h) := by
  let m := min h (max l f.stop)
  have h₁ : l ≤ m := le_min hl (le_max_left ..)
  have h₂ : m ≤ h := min_le_left ..
  have hL : segment l m (f.widthB r R P) ≤
      val (affineCost S r.z (f.billed r) f.D (diff R l m) l m) := by
    rw [segment_eq (g:=fun i => (val r.z+val (f.billed r)) - val f.D*rat S (cell R i)) h₁
       (fun i hi hi' => by rw [Window.widthB,if_pos (show i < f.stop by unfold m at hi'; omega)];rfl)]
    rw [segment_sub,segment_const,segment_mul,segment_cells S hr.rp h₁ (h₂.trans hh)]
    exact affineCost.sound sn h₁
  have hR : segment m h (f.widthB r R P) ≤
      val (endCost S r.z r.T (diff P m h) m h) := by
    rw [segment_eq (g:=fun i => val r.z + val r.T*rat S (cell P i)) h₂
       (fun i hi hi' => by rw [Window.widthB,if_neg (show ¬i < f.stop by unfold m at hi; omega)];rfl)]
    rw [segment_add,segment_const,segment_mul,segment_cells S hr.pp h₂ hh]
    exact endCost.sound sn h₂
  unfold billB
  dsimp only
  rw [val_add]
  exact (show segment l h (f.widthB r R P) = segment l m (f.widthB r R P) +
    segment m h (f.widthB r R P) by unfold Iris71.Certificate.segment;ring).le.trans (add_le_add hL hR)

theorem moving_freeB {m z a T : ℚ} {L : Layers m} {r : Bool → Ray} {u : Bool → Window} {j : ℕ}
    (hd : GoodDim d) (hT : 0 < T) (h : Moving L d z a T) (t : Blend)
    (hz : z ≤ t.side (front r)) (ha : a ≤ t.side (price r)) (ht : T ≤ t.side (speed r))
    (hr : Roots N S d R P)
    (sections : ∀ k < L.n, 0 < L.R k → SectionAt d (L.R k) (L.level k) z a T)
    (joint : (u false).sliced = (u true).sliced)
    (hu : ∀ b, (u b).auditB d (r b) P = true) (hl : l ≤ j) (hj : j ≤ N) :
    segment l j (L.density N) ≤ t.side fun b => val ((u b).billB (r b) R P l j) := by
  let w := fun b i => (u b).widthB (r b) R P i
  have hc : segment l j (L.density N) ≤ segment l j (fun i => t.atQ (w false i) (w true i)) := by
    apply segment_le hl
    intro i _ hi
    have hy (b : Bool) := Window.validB hd hr (hu b) i (hi.trans_le hj)
    apply L.density_le
    have hn := t.mono (hy false).1 (hy true).1
    rw [t.const] at hn
    refine ⟨hn,fun k hk hR => ?_⟩
    have shared (b : Bool) : (u b).sliced = (u false).sliced := by
      cases b
      · rfl
      exact joint.symm
    by_cases hs : i < (u false).sliced
    · apply section_pair (r:=r) (y:=fun b => w b i) hd hT
        (sections k hk ((strip_nonneg N i).trans_lt hR)) t hz ha ht
        (val_nn (cell R i)) (((hr.root i (hi.trans_le hj)).2).trans_lt hR)
      intro b
      have h₁ := (hy b).2
      rw [shared b,if_pos hs] at h₁
      exact h₁
    apply moving_pair (r:=r) (y:=fun b => w b i) hd hT
      (h k hk ((strip_nonneg N i).trans_lt hR)) t hz ha ht hR
    intro b
    have h₁ := (hy b).2
    rw [shared b,if_neg hs] at h₁
    exact h₁
  refine hc.trans ?_
  simp only [Blend.atQ,segment_add,segment_mul]
  exact t.mono (Window.integralB hr _ _ hl hj) (Window.integralB hr _ _ hl hj)

namespace Rapid
private def lo (a b : ℕ) := match Nat.ble a b with
  | true => a
  | false => b
private def hi (a b : ℕ) := match Nat.ble a b with
  | true => b
  | false => a
private theorem lo_eq (a b : ℕ) : lo a b = min a b := by
  by_cases h : a ≤ b
  · rw [lo,Nat.ble_eq.mpr h,min_eq_left h]
  · have hh : Nat.ble a b=false := Bool.eq_false_iff.mpr fun t => h (Nat.ble_eq.mp t)
    rw [lo,hh,min_eq_right (by omega)]
private theorem hi_eq (a b : ℕ) : hi a b = max a b := by
  by_cases h : a ≤ b
  · rw [hi,Nat.ble_eq.mpr h,max_eq_right h]
  · have hh : Nat.ble a b=false := Bool.eq_false_iff.mpr fun t => h (Nat.ble_eq.mp t)
    rw [hi,hh,max_eq_left (by omega)]
private def ceilN (a b : ℕ) := Nat.div (Nat.sub (Nat.add a b) 1) b
private def high (f : Table) := hi (hi (f false false) (f false true)) (hi (f true false) (f true true))
private def low (f : Table) := lo (lo (f false false) (f false true)) (lo (f true false) (f true true))
private def feeN («X» : Table) (a : ℕ) («Y» «Z» F : Table) : Table :=
  let H := fun i j => ceilN (Nat.mul a (Nat.sub (Nat.add (Nat.add («Y» i j) 1) (F i j)) («Z» i j))) («X» i j)
  let fee := ceilN (Nat.mul (Nat.sub (high «X») (low «X»)) (Nat.sub (high H) (low H))) (Nat.mul 4 (low «X»))
  fun i j => Nat.add (H i j) fee
private theorem fee_eq («X» : Table) (a : ℕ) («Y» «Z» F : Table) : feeN «X» a «Y» «Z» F = tax «X» a «Y» «Z» F := by
  simp only [feeN,high,low,hi_eq,lo_eq]
  rfl
private def planeN (d : ℕ) (r : Ray) (k b : ℕ) : Plane :=
  let m := Nat.sub (ceilN (Nat.mul r.T (Nat.add (Nat.mul (Nat.add d 1) (Nat.pow S 2))
    (Nat.mul (Nat.sub d 1) (Nat.pow k 2)))) (Nat.mul (Nat.mul (Nat.mul 2 d) k) S)) r.a
  ⟨k,m,hi b (ceilN m (Nat.add d 1))⟩
private theorem plane_eq (d : ℕ) (r : Ray) (k b : ℕ) : planeN d r k b = plane d r k b := by
  simp only [planeN,hi_eq]
  rfl
private def fieldN (slot width data : ℕ) := Nat.mod (Nat.shiftRight data slot) (Nat.shiftLeft 1 width)
private def slotN (i j : Bool) : ℕ := Nat.add (if i then 118 else 0) (if j then 59 else 0)
private def pointN (w : ℕ) (i j : Bool) := Nat.mul (fieldN (slotN i j) 20 w) 100
private def rootN (w : ℕ) (i j : Bool) := fieldN (Nat.add (slotN i j) 20) 20 w
private def widthN (w : ℕ) (i j : Bool) := Nat.mul (fieldN (Nat.add (slotN i j) 40) 19 w) 100
private def pieceN (d w : ℕ) (r : Bool → Ray) (i : Bool) :=
  planeN d (r i) (Nat.mul (fieldN (which i) 17 w) 1000)
    (Nat.mul (fieldN (Nat.add (which i) 17) 22 w) 1000)
private theorem piece_eq (d w : ℕ) (r : Bool → Ray) : pieceN d w r = piece d w r := by
  funext b
  rw [pieceN,plane_eq]
  rfl
private def fixN (d : ℕ) (a b : Plane) (g h : ℕ) :=
  ceilN (Nat.mul (lhs d) (Nat.sub (Nat.add (Nat.mul a.α h) (Nat.mul b.α g))
    (Nat.add (Nat.mul a.α g) (Nat.mul b.α h)))) (Nat.mul 12 S)
private def powerN (d : ℕ) (r : Ray) (p : Plane) (j g v e : ℕ) : Bool :=
  let k := Nat.mul 2 p.k
  let xi := Nat.sub (Nat.mul (Nat.mul k (Nat.add r.a p.α)) S)
    (Nat.mul r.T (Nat.add (Nat.pow S 2) (Nat.pow p.k 2)))
  let eta := Nat.mul (Nat.mul k p.β) S
  let num := Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add r.z r.a) p.β) e) (Nat.mul 3 S))
    (Nat.mul (Nat.mul p.α (lhs d)) g)) (Nat.add (Nat.mul v (Nat.mul 3 S)) (Nat.mul (Nat.mul p.α (rhs d)) S))
  let t := Nat.add d 2
  Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.pow (Nat.mul k num) t) (Nat.pow d d)) (Nat.pow S 4)) N)
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.pow t t) xi) eta) (Nat.pow r.T d)) j)
      (Nat.pow (Nat.mul S (Nat.mul 3 S)) t))
private theorem power_eq (d : ℕ) (r : Ray) (p : Plane) (j g v e : ℕ) :
    powerN d r p j g v e = testPower d r p j g v e := by
  unfold powerN testPower
  apply Bool.eq_iff_iff.mpr
  rw [Nat.ble_eq,decide_eq_true_iff]
  rfl
def strip (m : Env) (r : Bool → Ray) (l w : ℕ) : Output :=
  let j := fun b : Bool => if b then right w else l
  let p := pieceN m.d w r
  let g := pointN w
  let u := rootN w
  let «X» := fun i b => Nat.add (widthN w i b) B
  let R : Table := fun _ b => Nat.div (Nat.mul (j b) S) N
  let «Y» : Table := fun i b => Nat.div (Nat.mul (g i b) (u i b)) W
  let «Z» : Table := fun i b => Nat.div (Nat.mul (g i b) (Nat.pow (u i b) 2)) (Nat.pow W 2)
  let U := feeN «X» B «Z» R (fun _ _ => 0)
  let V := feeN «X» (Nat.add m.δ B) «Y» «Z» U
  let H := feeN «X» (Nat.add m.s B) g «Y» V
  let y := fun i b => Nat.add T₀ (hi (widthN w i b)
    (ceilN (Nat.mul (Nat.mul 200 S) (Nat.sub (Nat.add S (H i b)) (g i b))) (Nat.mul m.v m.s)))
  let e := fun b => fixN m.d (p false) (p true) (g false b) (g true b)
  let test := decide (l < right w ∧ right w ≤ N) && forBoth fun i =>
    testPlane m.d (r i) (p i) && forBoth fun b =>
      decide (m.s ≤ widthN w i b ∧ 0 < g i b ∧ 0 < u i b ∧
        Nat.mul (Nat.mul (g i b) (Nat.pow (u i b) 3)) N ≤ Nat.mul (Nat.mul (j b) S) (Nat.pow W 3)) &&
        powerN m.d (r i) (p i) (j b) (g i b) (y i b) (e b)
  let cost := fun i => Nat.add (Nat.mul (Nat.add (Nat.sub (right w) l) 1) (y i false))
    (Nat.mul (Nat.sub (Nat.sub (right w) l) 1) (y i true))
  ⟨test,cost false,cost true⟩
theorem strip_eq (m : Env) (r : Bool → Ray) (l w : ℕ) : strip m r l w = check m r l w := by
  simp only [strip,piece_eq,fee_eq,hi_eq,power_eq]
  rfl
def flow (m : Env) (r : Bool → Ray) (h : ℕ) : ℕ → List ℕ → Output
  | l,[] => ⟨decide (l=h),0,0⟩
  | l,w::ws =>
    let o := strip m r l w
    let t := flow m r h (right w) ws
    ⟨o.accept && t.accept,Nat.add o.left t.left,Nat.add o.right t.right⟩
theorem flow_eq (m : Env) (r : Bool → Ray) (h l : ℕ) (ws : List ℕ) :
    flow m r h l ws = cascade m r h l ws := by
  induction ws generalizing l with
  | nil => rfl
  | cons w ws ih => simp only [flow,cascade,strip_eq,ih] <;> rfl
end Rapid

def Card.overheadB (c : Card) (R P A : ℕ → ℕ) (b : Bool) : ℕ :=
  let bill := (c.fans b).billB (c.rays b) R P
  diff A 0 c.o + bill c.o c.l + bill c.h c.e + diff A c.e c.f + bill c.f N

def Card.certB (c : Card) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) : Bool :=
  let cost := Rapid.flow m c.rays c.h c.l c.tape
  decide (c.o ≤ c.l ∧ c.l ≤ c.h ∧ c.h ≤ c.e ∧ c.e ≤ c.f ∧ c.f ≤ N ∧
    (0 < m.v ∨ c.l=c.h) ∧ (c.fans false).sliced = (c.fans true).sliced) &&
    forBoth (fun b => (c.fans b).auditB (m.d+1) (c.rays b) P) &&
    cost.accept && decide (2*c.overheadB R P A false+cost.left < 2*N*M ∧
      2*c.overheadB R P A true+cost.right < 2*N*M)

theorem Card.boundB {m : Env} {M : ℕ} {z a T : ℚ}
    {L : Layers (val M)} {c : Card} {A : ℕ → ℕ}
    (hs : 0 < m.s) (hd : 0 < m.δ) (hn : m.d=2 ∨ m.d=3)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (ok : c.certB m M R P A = true)
    (t : Blend) (hz : z ≤ t.side (front c.rays)) (ha : a ≤ t.side (price c.rays))
    (ht : T ≤ t.side (speed c.rays)) (hT : 0 < T)
    (H : Moving L (m.d+1) z a T)
    (sections : ∀ k < L.n, 0 < L.R k → SectionAt (m.d+1) (L.R k) (L.level k) z a T)
    (hi : 0 < m.v → ∀ i < N, ∀ w, Admits m m.d z a T (rank i) w → L.density N i ≤ w) : False := by
  simp only [certB,Rapid.flow_eq,Bool.and_eq_true,forBoth_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ho,hl,hh,he,hf,hv,joint⟩,hok⟩,hc⟩,hA,hB⟩ := ok
  let J := cascade m c.rays c.h c.l c.tape
  have hj : 2*segment c.l c.h (L.density N) ≤ J.cost t := by
    rcases hv with hv|hv
    · exact cascade.sound hs hd hv hn hc t hz ha ht (L.density N) (hi hv)
    rw [hv]
    have hu := t.mono (val_nn J.left) (val_nn J.right)
    rw [t.const] at hu
    simpa only [segment,sub_self,mul_zero,Output.cost] using hu
  have hdim : GoodDim (m.d+1) := by unfold GoodDim;omega
  have h₁ := hx.segment (Nat.zero_le c.o) (by omega)
  have h₂ := moving_freeB hdim hT H t hz ha ht hr sections joint hok ho (by omega)
  have h₃ := moving_freeB hdim hT H t hz ha ht hr sections joint hok hh (by omega)
  have h₄ := hx.segment he hf
  have h₅ := moving_freeB hdim hT H t hz ha ht hr sections joint hok hf le_rfl
  have hw : t.atQ (2*val (c.overheadB R P A false)+val J.left)
      (2*val (c.overheadB R P A true)+val J.right) < 2*(N:ℚ)*val M :=
    Blend_strict t (bill_bound hA) (bill_bound hB)
  have ht₀ := L.integrate_density (val_nn M) nn
  change _ ≤ val (diff A 0 c.o) at h₁
  change _ ≤ val (diff A c.e c.f) at h₄
  simp only [Output.cost,segment,Finset.range_zero,Finset.sum_empty,overheadB,
    val_add,Blend.side,Blend.atQ] at h₁ h₂ h₃ h₄ h₅ hj hw
  linarith only [h₁,h₂,h₃,h₄,h₅,hj,hw,ht₀]

def Cards.okB (c : Cards) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) :=
  List.all c (fun y => y.certB m M R P A)

def Card.chargeB (c : Card) (C : DualRateB) (z w : ℕ) :=
  decide (z ≤ (c.rays true).z) &&
  C.check S w (amount c.rays z Ray.a) (amount c.rays z Ray.T)

def Cards.supportsB (c : Cards) (C : DualRateB) (z w i : ℕ) :=
  match (c : List Card)[i]? with
  | some r => r.chargeB C z w
  | none => false

theorem Cards.fitsB {c : Cards} {m : Env} {M i z w : ℕ} {C : DualRateB} {A : ℕ → ℕ}
    (hc : c.okB m M R P A = true) (h : c.supportsB C z w i = true) :
    ∃ y : Card, y.certB m M R P A = true ∧ z ≤ (y.rays true).z ∧
      C.check S w (amount y.rays z Ray.a) (amount y.rays z Ray.T) = true := by
  unfold Cards.supportsB at h
  split at h
  · rename_i y hy
    simp only [Card.chargeB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨y,List.all_eq_true.mp hc _ (List.mem_of_getElem? hy),h⟩
  contradiction

section PayB
variable {M mode idx w₀ z₀ : ℕ} {F : MotionB} {cut z a T ρ v price₀ : ℚ} {m : Env} {C : DualRateB}
variable {L : Layers (val M)} {ι : Type} {I J : Finset ι} {w t n : ι → ℚ} {A : ℕ → ℕ}

theorem traverseB
    (h : F.TimedB cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (rate : SharpRateB F cut price₀ a T) (hJ : J ⊆ I) (hw : price₀ ≤ ∑ i ∈ J, w i)
    (hd : m.d = if mode = 3 then 2 else 3) (ht : mean J w t ≤ z) :
    Moving L (m.d+1) z a T := by
  apply moving_increase _ ht
  intro i hi hr
  obtain ⟨P,V,_,link,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hr
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw (fun j hj => h.price j (hJ hj))
  rw [hd]
  cases link with
  | base V _ => exact V.moving hr hc
  | left => exact P.moving hr hc
  | right V _ => exact V.moving hr hc

theorem width_of_admitsB
    (h : F.TimedB cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (rate : SharpRateB F cut price₀ a T) (hJ : J ⊆ I) (hw : price₀ ≤ ∑ i ∈ J, w i)
    (hd : m.d = if mode = 3 then 2 else 3) (ht : mean J w t ≤ z)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s) (hq : 0 < m.v)
    (hr : 0 ≤ ρ) (ha : Admits m m.d z a T ρ v) : L.Width ρ v := by
  obtain ⟨g,⟨hx,hg,y,r,h₂,h₃,hp⟩,hb⟩ := ha
  have hx' := (val_pos hs).trans_le hx
  refine ⟨by linarith only [hx',val_nn T₀],?_⟩
  intro i hi hiR
  by_contra! hv
  obtain ⟨P,V,hp',link,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi (hr.trans_lt hiR)
  have hc' := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw (fun j hj => h.price j (hJ hj))
  have hg' := P.clock_cap (hp' (by linarith)) (val_pos hs) (val_pos hc) (val_mono hδ)
    (val_pos (by decide)) (rat_pos (by decide : 0 < 200) hq) le_rfl hr hiR hx
    (by linarith only [hv]) hg h₂ h₃
    (by exact le_trans (le_of_eq (by unfold Residual4.postBound; ring)) hp)
  let r₀ := max 0 (L.level i-mean J w t-a*(1-V.r₁))
  have hT := rate.scale
  have hb₀ : (r₀/T)^2 ≤ V.r₁^2-V.r₂ := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hT),mul_comm _ (T^2)]
    exact hc'
  obtain ⟨y₀,hy⟩ := lift_aligned (hr.trans_lt hiR) hiR.le hg'.le link hb₀ hd
  have hy' := hb hy V.bound (div_nonneg (le_max_left ..) hT.le)
  rw [mul_div_cancel₀ _ hT.ne'] at hy'
  linarith only [hy',ht,hv,show L.level i-mean J w t-a*(1-V.r₁) ≤ r₀ from le_max_right ..]

theorem payB {c : Cards}
    (h : F.TimedB cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (ok : c.okB m M R P A = true)
    (hit : c.supportsB C z₀ w₀ idx = true) : AtMass I w t (val w₀) (val z₀) := by
  obtain ⟨y,cert,hz,charge⟩ := Cards.fitsB ok hit
  have rate := DualRateB.check.sound sn hC charge
  intro J hJ hp hw
  by_contra! hz'
  have hn : m.d = 2 ∨ m.d = 3 := by rw [hd]; split <;> simp
  apply Card.boundB hs hc hn hr hx cert (slice y.rays z₀ hz) (slice.bound y.rays z₀ hz)
    (amount.bound y.rays z₀ hz Ray.a) (amount.bound y.rays z₀ hz Ray.T)
    rate.scale (traverseB h rate hJ hw hd hz'.le)
  · intro k hk hr₀
    rw [hd]
    exact section_mono (h.sectionAt rate hJ hw k hk hr₀) hz'.le le_rfl rate.scale le_rfl
  intro hq i hi v hh
  exact L.density_le (width_of_admitsB h rate hJ hw hd hz'.le hs hc hδ hq (strip_nonneg _ _) hh)

end PayB
end Iris71.Certificate.Ribbon.Store
end
end BoostRibbonStore

section BoostTerms
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo

structure TermsB (E : ℚ) where
  g : MotionB
  h : MotionB
  gl : DualRateB
  hl : DualRateB
  gc : baseProjection.Compatible g.toMotion E
  hc : firstProjection.lens.Compatible h.toMotion E
  gm : baseProjection.coeff * 3 ≤ g.Y
  hm : firstProjection.lens.coeff * 3 ≤ h.Y
  limits : h.L = g.L
  amount : h.A = g.A
  gv : gl.Valid g 100000000 (baseProjection.cutoff g.toMotion)
  hv : hl.Valid h 100000000 (firstProjection.lens.cutoff h.toMotion)

end Iris71.Certificate.Interval
end
end BoostTerms

section BoostSources
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}

theorem Register.tightB {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    {l₀ : Lens τ ι ν} {F : MotionB}
    (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ F.Y) (hc : l₀.Compatible F.toMotion E)
    (hz : Lens.Invoices F.toMotion pool id (fun P => (r P).N))
    (w : Entry → ℚ)
    (reb : l₀.RebatesB F pool id (fun P => w (r P)))
    (ha : ∀ P ∈ pool, w (r P) ≠ 0 → P ≠ ⊥ ∧ w (r P) = l₀.bill E (b P) P ∧
      l₀.Screen F.toMotion P ∧ F.f * w (r P) ≤ (r P).N) :
    l₀.TightSourceB N C F rows pool (fun P => w (r P)) (fun P => (r P).t) (fun P => (r P).N) := by
  apply l₀.source_tightB (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz reb
  · intro P hp
    by_cases hw : w (r P) = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ha P hp hw
    rw [he]
    exact l₀.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp
    exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : w (r P) = 0
    · rw [hw,mul_zero]
      exact reg.samples P hp
    exact (ha P hp hw).2.2.2
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ha P hp hw
  exact ⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩

structure ScreeningB {E : ℚ} (a : Certificate.Interval.TermsB E)
    (pool : Finset (Ideal R)) (r : Ideal R → Entry) : Prop where
  invoices : Lens.Invoices a.g.toMotion pool id (fun P => (r P).N)
  base : ∀ P ∈ pool, (r P).g ≠ 0 →
    baseProjection.Screen a.g.toMotion P ∧ a.g.f * (r P).g ≤ (r P).N
  projected : ∀ P ∈ pool, (r P).h ≠ 0 →
    firstProjection.lens.Screen a.h.toMotion P ∧ a.h.f * (r P).h ≤ (r P).N

structure FourSourcesB {E : ℚ} (a : Certificate.Interval.TermsB E) (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ}
    (rows : Layers (value M)) (i : Bin) (pool : Finset (Ideal R)) (r : Ideal R → Entry) : Prop where
  g : baseProjection.TightSourceB N C a.g rows pool (fun P => (r P).g)
    (fun P => (r P).t) (fun P => (r P).N)
  h : firstProjection.lens.TightSourceB N C a.h rows pool (fun P => (r P).h)
    (fun P => (r P).t) (fun P => (r P).N)
  B : CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
    (fun P => (r P).H) (fun P => (r P).t)
  J : CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
    (fun P => (r P).J) (fun P => (r P).t)
  jet : a.g.TimedB (baseProjection.cutoff a.g.toMotion) 3 rows pool (fun P => (r P).g)
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
  plane : a.h.TimedB (firstProjection.lens.cutoff a.h.toMotion) 5 rows pool (fun P => (r P).h)
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem Register.sourcesB {a : Certificate.Interval.TermsB E}
    (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (loc : Located N C rows fees l i j) (bill : ScreeningB a pool r)
    (rg : baseProjection.RebatesB a.g pool id (fun P => (r P).g))
    (rh : firstProjection.lens.RebatesB a.h pool id (fun P => (r P).h)) :
    FourSourcesB a N C rows i pool r := by
  have hg := reg.tightB ss Lens.flight_thin a.gm a.gc bill.invoices Entry.g rg (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.base P hp hw⟩
    unfold Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn
    contradiction)
  have inv : Lens.Invoices a.h.toMotion pool id (fun P => (r P).N) := by
    intro F hf hu hs hcost I hI hi
    rw [a.amount]
    rw [a.limits] at hcost
    exact bill.invoices F hf hu hs hcost I hI hi
  have hh := reg.tightB ss (Lens.project_thin firstProjection) a.hm a.hc inv Entry.h rh (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.h,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.projected P hp hw⟩
    unfold Entry.h at hw ⊢
    split_ifs at hw ⊢
    · exact reg.first P hp hn
    contradiction)
  exact ⟨hg,hh,reg.outer ss loc.valid firstProjection Entry.H ss.left reg.first
    (fun P hp he => (reg.idle P hp he).2.1),
    reg.outer ss loc.valid secondProjection Entry.J ss.right reg.second
      (fun P hp he => (reg.idle P hp he).2.2),
    ss.tightBaseB loc.lower hg,ss.tightLeftB loc.lower hh⟩

end Iris71.Geo
end
end BoostSources

section BoostAuction
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual Ribbon.Store
open scoped Classical

def Trail.testB (v : Trail) (i : Bin) (M d : ℕ) (u : Span → ℕ) (factor : ℕ)
    (C : DualRateB) (R P xx : ℕ → ℕ) (p : Sheet) :=
  v.cards.okB (config i d) M R P (maxClock i xx) &&
  allN (p.n+1) fun j =>
    if u (p.row j) < factor*(p.row j).C then
      v.cards.supportsB C (p.tick j+1) (u (p.row j)) (v.tick j)
    else true

def AtTickB (M : ℕ) (i : Bin) (p : Sheet) (F : MotionB) (cut : ℚ) (mode : ℕ)
    (a : Span → ℕ) (factor : ℕ) (xx : ℕ → ℕ) : Prop :=
  ∀ {L : Layers (value M)} {I : Finset (Ideal R)} {w t n : Ideal R → ℚ},
    PayTable L 8192 100000000 (maxClock i xx) →
    F.TimedB cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) →
    ∀ j ≤ p.n, a (p.row j) < factor * (p.row j).C →
      AtMass I w t (value (a (p.row j))) (value (p.tick j + 1))

structure TickBookB {E : ℚ} (M : ℕ) (i : Bin) (p : Sheet)
    (a b : Iris71.Certificate.Interval.TermsB E) (xx : ℕ → ℕ) : Prop where
  highG : b.g.Y = topRate
  highH : b.h.Y = halfTop
  fg : b.g.f = 3/100
  fh : b.h.f = 303/10000
  budget : b.g.A = a.g.A
  limit : b.g.L = a.g.L
  full : AtTickB M i p b.g (baseProjection.cutoff b.g.toMotion) 3 Span.G 2 xx
  strong : AtTickB M i p b.h (firstProjection.lens.cutoff b.h.toMotion) 5 Span.H 1 xx
  weak : AtTickB M i p a.g (baseProjection.cutoff a.g.toMotion) 3 Span.g 2 xx
  half : AtTickB M i p a.h (firstProjection.lens.cutoff a.h.toMotion) 5 Span.h 1 xx
  outer : OuterTick M i p E xx

theorem Trail.atTickB {M d h : ℕ} {i : Bin} {p : Sheet}
    {v : Trail} {rt pt xx : ℕ → ℕ} {u : Span → ℕ}
    {F : MotionB} {cut : ℚ} {cfg : DualRateB} {mode : ℕ}
    (hi : i.check = true) (hD : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hC : cfg.Valid F 100000000 cut) (audit : v.testB i M d u h cfg rt pt xx p = true) :
    AtTickB M i p F cut mode u h xx := by
  intro L I w t N hx H j hj hcap
  simp only [Trail.testB,Bool.and_eq_true] at audit
  obtain ⟨hc,hx₀⟩ := audit
  have hit := allN_eq.mp hx₀ j (Nat.lt_succ_of_le hj)
  rw [ite_eq_left hcap] at hit
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  exact Ribbon.Store.payB (m:=config i d) H hD hs hδ hδs hR hx hC hc hit

theorem AtTickB.singleB {M : ℕ} {i : Bin} {p : Sheet} {L : Layers (value M)}
    {I : Finset (Ideal R)} {w t : Ideal R → ℚ} {P : Ideal R} {xx : ℕ → ℕ}
    {F : MotionB} {cut : ℚ} {mode factor j : ℕ} {u : Span → ℕ}
    {n : Ideal R → ℚ} (c : AtTickB M i p F cut mode u factor xx)
    (hx : PayTable L 8192 100000000 (maxClock i xx))
    (s : F.TimedB cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hp : P ∈ I) (hj : j ≤ p.n) (ht : t P ≤ value (p.tick j))
    (h : w P ≤ factor * value (p.row j).C) : w P ≤ value (u (p.row j)) := by
  rcases lt_or_ge (u (p.row j)) (factor * (p.row j).C) with he|he
  · exact takeTick (c hx s j hj he) hp ht
  apply h.trans
  rw [← show value (factor * (p.row j).C) = factor * value (p.row j).C by
    unfold value rat; rw [Nat.cast_mul,mul_div_assoc]]
  exact val_le.mpr he

end Iris71.Certificate.Corridor.Auction
end
end BoostAuction

section BoostSupplyFast
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace Iris71.Certificate.Ribbon.SupplyFast
open Iris71.Certificate Iris71.Certificate.Ribbon.Store

private def fNB (x : Nat) (k : Nat → Bool) : Bool :=
  match Nat.add x 1 with
  | 0 => false
  | n + 1 => k n

private def fNN (x : Nat) (k : Nat → Nat) : Nat :=
  match Nat.add x 1 with
  | 0 => 0
  | n + 1 => k n

private theorem fNB_eq (x : Nat) (k : Nat → Bool) : fNB x k = k x := rfl
private theorem fNN_eq (x : Nat) (k : Nat → Nat) : fNN x k = k x := rfl

private theorem nb_add (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nb_sub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nb_mul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nb_div (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nb_mod (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem nb_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nb_pow2 (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h
private theorem ble_succ_lt {a b : Nat} (h : Nat.ble (Nat.add a 1) b = true) : a < b := by
  have := Nat.ble_eq.mp h; rw [nb_add] at this; omega
private theorem beq_true_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
private theorem beq_false_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro he; subst he; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
private theorem ble_false_gt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬(Nat.ble a b = true) := by rw [h]; decide
  rw [Nat.ble_eq] at hne; omega

private def andBle (a b : Nat) (k : Bool) : Bool :=
  match Nat.ble a b with | false => false | true => k

private theorem andBle_true {a b : Nat} {k : Bool} (h : andBle a b k = true) :
    a ≤ b ∧ k = true := by
  unfold andBle at h
  cases hb : Nat.ble a b with
  | false => rw [hb] at h; exact Bool.noConfusion h
  | true => rw [hb] at h; exact ⟨Nat.ble_eq.mp hb, h⟩

private theorem andBle_succ_true {a b : Nat} {k : Bool} (h : andBle (Nat.add a 1) b k = true) :
    a < b ∧ k = true := by
  obtain ⟨hle, hk⟩ := andBle_true h
  rw [nb_add] at hle
  exact ⟨by omega, hk⟩

private theorem c_S2 : (100000000 : Nat) ^ 2 = 10000000000000000 := by decide
private theorem c_S3 : (100000000 : Nat) ^ 3 = 1000000000000000000000000 := by decide
private theorem c_2S : (2 : Nat) * 100000000 = 200000000 := by decide
private theorem c_4S2 : (4 : Nat) * 10000000000000000 = 40000000000000000 := by decide
private theorem c_2T0 : (2 : Nat) * 215000 = 430000 := by decide

private def outerRateFast (C : DualRate) (s W z v T k : Nat) : Bool :=
  andBle 215000 z <|
  andBle (Nat.add v 1) s <|
  andBle 1 T <|
  let T2 := Nat.mul T T
  andBle (Nat.add T2 (Nat.mul k v)) (Nat.mul k s) <|
  Nat.ble (Nat.mul C.second 1000000000000000000000000) (Nat.mul (Nat.mul T2 W) C.d)

private theorem outerRateFast_sound (C : DualRate) (s W z T k : Nat)
    (h : outerRateFast C s W z (z - 215000) T k = true) :
    outerRate C S T₀ s W z T k = true := by
  unfold outerRateFast at h
  obtain ⟨c1, h⟩ := andBle_true h
  obtain ⟨c2, h⟩ := andBle_succ_true h
  obtain ⟨c3, h⟩ := andBle_true h
  obtain ⟨c4, h⟩ := andBle_true h
  have c5 := Nat.ble_eq.mp h
  rw [nb_add, nb_mul, nb_mul, nb_mul] at c4
  rw [nb_mul, nb_mul, nb_mul, nb_mul] at c5
  unfold outerRate
  simp only [Bool.and_eq_true, Nat.ble_eq, nb_add, nb_mul, nb_sub]
  refine ⟨⟨⟨⟨c1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have h2 : z - 215000 < s := c2
    change z - 215000 + 1 ≤ s
    omega
  · omega
  · exact c4
  · change C.second * (100000000 * 100000000 * 100000000) ≤ T * T * W * C.d
    rw [show (100000000 : Nat) * 100000000 * 100000000 = 1000000000000000000000000 from by decide]
    exact c5

private def postBlockCost (k c2T0vS v2 c2vkS k2 c4ks l r fe ul ur vl vr : Nat) : Nat :=
  let m := Nat.sub r l
  let u := Nat.sub ur ul
  let w := Nat.sub vr vl
  let num :=
    Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.mul 200000000 fe) (Nat.add (Nat.mul c2T0vS m) (Nat.mul k u)))
      (Nat.mul (Nat.mul m (Nat.add v2 (Nat.mul fe fe))) 10000000000000000))
      (Nat.mul c2vkS u))
      (Nat.mul k2 w))
      (Nat.mul c4ks (Nat.sub (Nat.mul 100000000 u) w))
  let den := Nat.mul 40000000000000000 fe
  Nat.div (Nat.sub (Nat.add num den) 1) den

private theorem postBlockCost_eq (s v k l r fe ul ur vl vr : Nat) :
    postBlockCost k ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
      l r fe ul ur vl vr =
    postCost S T₀ s v k fe (r - l) (ur - ul) (vr - vl) := by
  rw [postBlockCost, postCost, ceiling, quadNum, S, T₀]
  simp only [nb_add, nb_sub, nb_mul, nb_div]
  rw [c_S2, c_2T0, nb_pow2 v, nb_pow2 fe, nb_pow2 k, ← c_2S, ← c_4S2]
  generalize (100000000 : Nat) = S0
  generalize (10000000000000000 : Nat) = S2
  generalize (430000 : Nat) = T2
  generalize (r - l) = m
  generalize (ur - ul) = u
  generalize (vr - vl) = w
  generalize (S0 * u - w) = uw
  have hden : 4 * S2 * fe = 4 * fe * S2 := by ac_rfl
  have h1 : 2 * S0 * fe = 2 * fe * S0 := by ac_rfl
  have h2 : (T2 + v) * S0 * m = (T2 + v) * m * S0 := by ac_rfl
  have h3 : 2 * S0 * v * k * u = 2 * v * k * S0 * u := by ac_rfl
  rw [hden, h1, h2, h3]

private theorem coarseCost_diag_post (s v T k : Nat) (P Xf U V : Nat → Nat) (l fe : Nat) :
    coarseCost S T₀ s v T k P Xf U V l l 3 fe = 0 := by
  rw [coarseCost, if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : ¬(3 ≤ 2))]
  rw [postCost, ceiling, quadNum, diff, diff, S, T₀]
  rw [Nat.sub_self l, Nat.sub_self (U l), Nat.sub_self (V l), c_S2, c_2T0]
  generalize (100000000 : Nat) = S0
  generalize (10000000000000000 : Nat) = S2
  generalize (430000 : Nat) = T2
  have hnum : 2 * fe * S0 * ((T2 + v) * 0 * S0 + k * 0) +
      0 * (v ^ 2 + fe ^ 2) * S2 + 2 * v * k * S0 * 0 +
      k ^ 2 * 0 + 4 * k * s * (S0 * 0 - 0) = 0 := by
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  rw [hnum, Nat.zero_add]
  cases hd : 4 * fe * S2 with
  | zero => rfl
  | succ d => exact Nat.div_eq_of_lt (Nat.lt_succ_self d)

private def pivotChain (s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks base_l span twoN denP p sh : Nat)
    (R U V : Nat → Nat) (cont : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, l, _, _, acc => cont l acc
  | rem + 1, a1, l, ul, vl, acc =>
    fNB (Nat.add base_l (Nat.div (Nat.mul (Nat.mul span a1) (Nat.add twoN a1)) denP)) fun r =>
    match Nat.beq l r with
    | true =>
      pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks base_l span twoN denP p (Nat.add sh 9) R U V cont rem (Nat.add a1 1) r ul vl acc
    | false =>
      andBle (Nat.add l 1) r <|
      andBle r 8192 <|
      fNB (Nat.mod (Nat.shiftRight p sh) 512) fun q0 =>
      andBle 1 q0 <|
      fNB (Nat.sub (R r) (R (Nat.sub r 1))) fun rw =>
      andBle (Nat.add sS2 (Nat.mul k (Nat.mul rw rw))) kvS2 <|
      fNB (U r) fun ur =>
      fNB (V r) fun vr =>
      fNB (Nat.add acc (postBlockCost k c2T0vS v2 c2vkS k2 c4ks l r (Nat.mul 100000 q0) ul ur vl vr)) fun acc1 =>
      pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks base_l span twoN denP p (Nat.add sh 9) R U V cont rem (Nat.add a1 1) r ur vr acc1

private def blockOK (s v k pk : Nat) (R : Nat → Nat) (i : Nat) : Bool :=
  let l := Blocks.edge pk i
  let r := Blocks.edge pk (i + 1)
  decide (l = r) || (decide (l < r ∧ r ≤ 8192) && coarseTest S s v k R l r (Blocks.kind pk i) (Blocks.fee pk i))

private def blockCost (s v T k pk : Nat) (P Xf U V : Nat → Nat) (i : Nat) : Nat :=
  coarseCost S T₀ s v T k P Xf U V (Blocks.edge pk i) (Blocks.edge pk (i + 1)) (Blocks.kind pk i) (Blocks.fee pk i)

private theorem postOK_from_le (s v k : Nat) (R : Nat → Nat) (r q0 : Nat)
    (hq : 1 ≤ q0) (hr : 1 ≤ r)
    (hle : Nat.add (s * 10000000000000000) (Nat.mul k (Nat.mul (Nat.sub (R r) (R (Nat.sub r 1))) (Nat.sub (R r) (R (Nat.sub r 1))))) ≤
          (k + v) * 10000000000000000) :
    postOK S s v k (cell R (r - 1)) (100000 * q0) = true := by
  rw [nb_add, nb_mul, nb_mul, nb_sub, nb_sub] at hle
  unfold postOK cell diff S
  have hrr : r - 1 + 1 = r := by omega
  rw [hrr, c_S2, nb_pow2]
  refine decide_eq_true ⟨by omega, ?_⟩
  rw [Nat.add_mul] at hle
  exact hle

private theorem preOK_from_le (s v k : Nat) (R : Nat → Nat) (l : Nat)
    (hle : (k + v) * 10000000000000000 ≤
          Nat.add (s * 10000000000000000) (Nat.mul k (Nat.mul (Nat.sub (R (Nat.add l 1)) (R l)) (Nat.sub (R (Nat.add l 1)) (R l))))) :
    preOK S s v k (cell R l) = true := by
  rw [nb_add, nb_mul, nb_mul, nb_sub, nb_add] at hle
  unfold preOK cell diff S
  rw [c_S2, nb_pow2]
  refine decide_eq_true ?_
  rw [Nat.add_mul] at hle
  exact hle

private theorem pivotChain_sound
    (s v T k base_l span twoN denP pk : Nat) (R P Xf U V : Nat → Nat)
    (cont : Nat → Nat → Bool) :
    ∀ rem idx0 sh0 a0 l ul vl acc,
      (∀ j < rem, Blocks.edge pk (idx0 + j + 1) = base_l + span * (a0 + j) * (twoN + (a0 + j)) / denP) →
      (∀ j < rem, Blocks.kind pk (idx0 + j) = 3) →
      (∀ j < rem, Blocks.fee pk (idx0 + j) = 100000 * ((pk >>> (sh0 + 9 * j)) % 512)) →
      l = Blocks.edge pk idx0 → ul = U l → vl = V l →
      pivotChain s k (s * 10000000000000000) ((k + v) * 10000000000000000)
        ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
        base_l span twoN denP pk sh0 R U V cont rem a0 l ul vl acc = true →
      (∀ j < rem, blockOK s v k pk R (idx0 + j) = true) ∧
      cont (Blocks.edge pk (idx0 + rem)) (acc + ∑ j ∈ Finset.range rem, blockCost s v T k pk P Xf U V (idx0 + j)) = true
  | 0, idx0, sh0, a0, l, ul, vl, acc, _, _, _, hl, _, _, h => by
    rw [pivotChain] at h
    refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.add_zero, ← hl]
    exact h
  | rem + 1, idx0, sh0, a0, l, ul, vl, acc, hE, hK, hF, hl, hul, hvl, h => by
    rw [pivotChain, fNB_eq] at h
    have hr_eq : Nat.add base_l (Nat.div (Nat.mul (Nat.mul span a0) (Nat.add twoN a0)) denP) =
        Blocks.edge pk (idx0 + 1) := by
      have := hE 0 (Nat.zero_lt_succ rem)
      rw [Nat.add_zero, Nat.add_zero] at this
      exact this.symm
    rw [hr_eq] at h
    have hk0 : Blocks.kind pk idx0 = 3 := by
      have := hK 0 (Nat.zero_lt_succ rem); rwa [Nat.add_zero] at this
    have hf0 : Blocks.fee pk idx0 = 100000 * ((pk >>> sh0) % 512) := by
      have := hF 0 (Nat.zero_lt_succ rem); rwa [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at this
    have hE' : ∀ j < rem, Blocks.edge pk ((idx0 + 1) + j + 1) = base_l + span * ((a0 + 1) + j) * (twoN + ((a0 + 1) + j)) / denP := by
      intro j hj
      have := hE (j + 1) (Nat.succ_lt_succ hj)
      rw [show idx0 + (j + 1) + 1 = (idx0 + 1) + j + 1 by omega,
          show a0 + (j + 1) = (a0 + 1) + j by omega] at this
      exact this
    have hK' : ∀ j < rem, Blocks.kind pk ((idx0 + 1) + j) = 3 := by
      intro j hj
      have := hK (j + 1) (Nat.succ_lt_succ hj)
      rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega] at this
      exact this
    have hF' : ∀ j < rem, Blocks.fee pk ((idx0 + 1) + j) = 100000 * ((pk >>> ((sh0 + 9) + 9 * j)) % 512) := by
      intro j hj
      have := hF (j + 1) (Nat.succ_lt_succ hj)
      rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega,
          show sh0 + 9 * (j + 1) = (sh0 + 9) + 9 * j by omega] at this
      exact this
    cases heq : Nat.beq l (Blocks.edge pk (idx0 + 1)) with
    | true =>
      rw [heq] at h
      have hlr : l = Blocks.edge pk (idx0 + 1) := beq_true_eq heq
      have hok0 : blockOK s v k pk R idx0 = true := by
        unfold blockOK; dsimp only
        rw [← hl, decide_eq_true hlr, Bool.true_or]
      have hcost0 : blockCost s v T k pk P Xf U V idx0 = 0 := by
        unfold blockCost
        rw [← hl, ← hlr, hk0]
        exact coarseCost_diag_post s v T k P Xf U V l _
      have ⟨hokR, hcont⟩ := pivotChain_sound s v T k base_l span twoN denP pk R P Xf U V cont
        rem (idx0 + 1) (sh0 + 9) (a0 + 1) (Blocks.edge pk (idx0 + 1)) ul vl acc
        hE' hK' hF' rfl (hlr ▸ hul) (hlr ▸ hvl) h
      refine ⟨?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rw [Nat.add_zero]; exact hok0
        | succ j =>
          rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega]
          exact hokR j (Nat.lt_of_succ_lt_succ hj)
      · rw [Finset.sum_range_succ', Nat.add_zero idx0, hcost0, Nat.add_zero]
        rw [show idx0 + (rem + 1) = (idx0 + 1) + rem by omega]
        have hs : ∑ j ∈ Finset.range rem, blockCost s v T k pk P Xf U V (idx0 + (j + 1)) =
            ∑ j ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + j) :=
          Finset.sum_congr rfl fun j _ => by rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega]
        rw [hs]; exact hcont
    | false =>
      rw [heq] at h
      obtain ⟨hlt', h⟩ := andBle_succ_true h
      obtain ⟨hle', h⟩ := andBle_true h
      rw [fNB_eq] at h
      obtain ⟨hq', h⟩ := andBle_true h
      rw [fNB_eq] at h
      obtain ⟨hok, h⟩ := andBle_true h
      rw [fNB_eq, fNB_eq, fNB_eq] at h
      have hok0 : blockOK s v k pk R idx0 = true := by
        unfold blockOK; dsimp only
        rw [← hl, hk0, hf0, Bool.or_eq_true]; right; rw [Bool.and_eq_true]
        refine ⟨decide_eq_true ⟨hlt', hle'⟩, ?_⟩
        rw [coarseTest, if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : ¬(3 ≤ 2))]
        exact postOK_from_le s v k R (Blocks.edge pk (idx0 + 1)) _ hq' (by omega) hok
      have hcost0 : postBlockCost k ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          l (Blocks.edge pk (idx0 + 1)) (Nat.mul 100000 (Nat.mod (Nat.shiftRight pk sh0) 512)) ul (U (Blocks.edge pk (idx0 + 1))) vl (V (Blocks.edge pk (idx0 + 1))) =
          blockCost s v T k pk P Xf U V idx0 := by
        unfold blockCost
        rw [coarseCost, ← hl, hk0, hf0, hul, hvl, if_neg (by decide : (3 : Nat) ≠ 0), if_neg (by decide : ¬(3 ≤ 2))]
        exact postBlockCost_eq s v k l (Blocks.edge pk (idx0 + 1)) _ (U l) (U (Blocks.edge pk (idx0 + 1))) (V l) (V (Blocks.edge pk (idx0 + 1)))
      rw [hcost0] at h
      have ⟨hokR, hcont⟩ := pivotChain_sound s v T k base_l span twoN denP pk R P Xf U V cont
        rem (idx0 + 1) (sh0 + 9) (a0 + 1) (Blocks.edge pk (idx0 + 1))
        (U (Blocks.edge pk (idx0 + 1))) (V (Blocks.edge pk (idx0 + 1)))
        (acc + blockCost s v T k pk P Xf U V idx0)
        hE' hK' hF' rfl rfl rfl h
      refine ⟨?_, ?_⟩
      · intro j hj
        cases j with
        | zero => rw [Nat.add_zero]; exact hok0
        | succ j =>
          rw [show idx0 + (j + 1) = (idx0 + 1) + j by omega]
          exact hokR j (Nat.lt_of_succ_lt_succ hj)
      · rw [Finset.sum_range_succ', Nat.add_zero idx0]
        rw [show idx0 + (rem + 1) = (idx0 + 1) + rem by omega]
        have hs : ∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V (idx0 + (x + 1)) =
            ∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + x) :=
          Finset.sum_congr rfl fun x _ => by rw [show idx0 + (x + 1) = (idx0 + 1) + x by omega]
        rw [hs, show acc + (∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + x) +
            blockCost s v T k pk P Xf U V idx0) =
          (acc + blockCost s v T k pk P Xf U V idx0) +
            ∑ x ∈ Finset.range rem, blockCost s v T k pk P Xf U V ((idx0 + 1) + x) by omega]
        exact hcont

private def tailOK (s k sS2 kvS2 l r kd q0 : Nat) (R : Nat → Nat) : Bool :=
  match Nat.beq l r with
  | true => true
  | false =>
    andBle (Nat.add l 1) r <|
    andBle r 8192 <|
    match Nat.beq kd 0 with
    | true => true
    | false =>
      match Nat.ble kd 2 with
      | true =>
        fNB (Nat.sub (R (Nat.add l 1)) (R l)) fun rw =>
        Nat.ble kvS2 (Nat.add sS2 (Nat.mul k (Nat.mul rw rw)))
      | false =>
        andBle 1 q0 <|
        fNB (Nat.sub (R r) (R (Nat.sub r 1))) fun rw =>
        Nat.ble (Nat.add sS2 (Nat.mul k (Nat.mul rw rw))) kvS2

private def tailCost (v T k c2T0vS v2 c2vkS k2 c4ks s l r kd q0 : Nat) (P Xf U V : Nat → Nat) : Nat :=
  match Nat.beq kd 0 with
  | true => Nat.sub (Xf r) (Xf l)
  | false =>
    let m := Nat.sub r l
    match Nat.ble kd 2 with
    | true =>
      match Nat.beq kd 1 with
      | true =>
        let y := Nat.sub (P r) (P l)
        Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul m (Nat.add 215000 v)) 100000000) (Nat.mul T y)) 99999999) 100000000
      | false => Nat.mul m (Nat.add 215000 s)
    | false =>
      fNN (U l) fun ul => fNN (U r) fun ur => fNN (V l) fun vl => fNN (V r) fun vr =>
      postBlockCost k c2T0vS v2 c2vkS k2 c4ks l r (Nat.mul 100000 q0) ul ur vl vr

private def tailBlock (s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l r kd q0 : Nat)
    (R P Xf U V : Nat → Nat) (acc : Nat) (cont : Nat → Bool) : Bool :=
  match tailOK s k sS2 kvS2 l r kd q0 R with
  | false => false
  | true => fNB (Nat.add acc (tailCost v T k c2T0vS v2 c2vkS k2 c4ks s l r kd q0 P Xf U V)) cont

private theorem tailOK_sound (s v k pk idx l r kd q0 : Nat) (R : Nat → Nat)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1))
    (hkd : kd = Blocks.kind pk idx) (hfe : 100000 * q0 = Blocks.fee pk idx)
    (h : tailOK s k (s * 10000000000000000) ((k + v) * 10000000000000000) l r kd q0 R = true) :
    blockOK s v k pk R idx = true := by
  rw [tailOK] at h
  cases heq : Nat.beq l r with
  | true =>
    unfold blockOK; dsimp only; rw [← hl, ← hr, decide_eq_true (beq_true_eq heq), Bool.true_or]
  | false =>
    rw [heq] at h
    obtain ⟨hlt', h⟩ := andBle_succ_true h
    obtain ⟨hle', h⟩ := andBle_true h
    unfold blockOK coarseTest; dsimp only
    rw [← hl, ← hr, ← hkd, ← hfe, Bool.or_eq_true]; right; rw [Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨hlt', hle'⟩, ?_⟩
    cases h0 : Nat.beq kd 0 with
    | true => rw [beq_true_eq h0, if_pos rfl]
    | false =>
      rw [h0] at h
      rw [if_neg (beq_false_ne h0)]
      cases h2 : Nat.ble kd 2 with
      | true =>
        rw [h2, fNB_eq] at h
        rw [if_pos (ble_true_le h2), preOK_from_le s v k R l (Nat.ble_eq.mp h)]
      | false =>
        rw [h2] at h
        obtain ⟨hq', h⟩ := andBle_true h
        rw [fNB_eq] at h
        have hk2 : ¬(kd ≤ 2) := by have := ble_false_gt h2; omega
        rw [if_neg hk2, postOK_from_le s v k R r q0 hq' (by omega) (Nat.ble_eq.mp h)]

private theorem tailCost_eq (s v T k pk idx l r kd q0 : Nat) (P Xf U V : Nat → Nat)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1))
    (hkd : kd = Blocks.kind pk idx) (hfe : 100000 * q0 = Blocks.fee pk idx) :
    tailCost v T k ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s) s l r kd q0 P Xf U V =
    blockCost s v T k pk P Xf U V idx := by
  rw [tailCost, blockCost, coarseCost, ← hl, ← hr, ← hkd, ← hfe]
  cases h0 : Nat.beq kd 0 with
  | true => rw [beq_true_eq h0, if_pos rfl]; rfl
  | false =>
    rw [if_neg (beq_false_ne h0)]
    cases h2 : Nat.ble kd 2 with
    | true =>
      rw [if_pos (ble_true_le h2)]
      cases h1 : Nat.beq kd 1 with
      | true =>
        rw [beq_true_eq h1, if_pos rfl]
        rw [endCost, diff, S, T₀]
        simp only [nb_add, nb_sub, nb_mul, nb_div]
      | false => rw [if_neg (beq_false_ne h1)]; rfl
    | false =>
      have hk2 : ¬(kd ≤ 2) := by have := ble_false_gt h2; omega
      rw [if_neg hk2, fNN_eq, fNN_eq, fNN_eq, fNN_eq]
      exact postBlockCost_eq s v k l r (100000 * q0) (U l) (U r) (V l) (V r)

private theorem tailBlock_sound
    (s v T k pk idx l r kd q0 : Nat) (R P Xf U V : Nat → Nat) (acc : Nat) (cont : Nat → Bool)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1))
    (hkd : kd = Blocks.kind pk idx) (hfe : 100000 * q0 = Blocks.fee pk idx)
    (h : tailBlock s v T k (s * 10000000000000000) ((k + v) * 10000000000000000)
          ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          l r kd q0 R P Xf U V acc cont = true) :
    blockOK s v k pk R idx = true ∧ cont (acc + blockCost s v T k pk P Xf U V idx) = true := by
  rw [tailBlock] at h
  cases hok : tailOK s k (s * 10000000000000000) ((k + v) * 10000000000000000) l r kd q0 R with
  | false => rw [hok] at h; exact Bool.noConfusion h
  | true =>
    rw [hok, fNB_eq] at h
    rw [tailCost_eq s v T k pk idx l r kd q0 P Xf U V hl hr hkd hfe] at h
    exact ⟨tailOK_sound s v k pk idx l r kd q0 R hl hr hkd hfe hok, h⟩

private def doMainFast (s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 h0 f56 f142 f156 pk limit : Nat)
    (R P Xf U V : Nat → Nat) (startEdge startAcc : Nat) : Bool :=
  andBle startEdge l0 <|
  andBle l0 8192 <|
  fNB (Nat.add startAcc (Nat.sub (Xf l0) (Xf startEdge))) fun acc0 =>
  fNB (U l0) fun ul0 =>
  fNB (V l0) fun vl0 =>
  pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 (Nat.sub h0 l0) 16 192 pk 70 R U V
    (fun e8 acc8 =>
      andBle e8 f56 <|
      andBle f56 8192 <|
      fNB (Nat.add acc8 (Nat.sub (Xf f56) (Xf e8))) fun acc9 =>
      tailBlock s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks f56 f142 (Nat.mod (Nat.shiftRight pk 170) 4) (Nat.mod (Nat.shiftRight pk 151) 512) R P Xf U V acc9 fun acc10 =>
      tailBlock s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks f142 f156 (Nat.mod (Nat.shiftRight pk 172) 4) (Nat.mod (Nat.shiftRight pk 160) 512) R P Xf U V acc10 fun acc11 =>
      tailBlock s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks f156 8192 (Nat.mod (Nat.shiftRight pk 174) 4) (Nat.mod (Nat.shiftRight pk 169) 512) R P Xf U V acc11 fun acc12 =>
      Nat.ble (Nat.add acc12 1) limit)
    8 1 l0 ul0 vl0 acc0

def chargeOuterFast (C : DualRate) (s M z w pk : Nat) (R P Xf U V : Nat → Nat) : Bool :=
  fNB pk fun pk =>
  fNB (Nat.mod pk 268435456) fun T =>
  fNB (Nat.sub z 215000) fun v =>
  fNB (Nat.sub s v) fun d =>
  fNB (Nat.div (Nat.sub (Nat.add (Nat.mul T T) d) 1) d) fun k =>
  match outerRateFast C s w z v T k with
  | false => false
  | true =>
    fNB (Nat.mod (Nat.shiftRight pk 28) 16384) fun l0 =>
    fNB (Nat.mod (Nat.shiftRight pk 42) 16384) fun h0 =>
    fNB (Nat.mod (Nat.shiftRight pk 56) 16384) fun f56 =>
    fNB (Nat.mod (Nat.shiftRight pk 142) 16384) fun f142 =>
    fNB (Nat.mod (Nat.shiftRight pk 156) 16384) fun f156 =>
    fNB (Nat.mul s 10000000000000000) fun sS2 =>
    fNB (Nat.mul (Nat.add k v) 10000000000000000) fun kvS2 =>
    fNB (Nat.mul (Nat.add 430000 v) 100000000) fun c2T0vS =>
    fNB (Nat.mul v v) fun v2 =>
    fNB (Nat.mul (Nat.mul 200000000 v) k) fun c2vkS =>
    fNB (Nat.mul k k) fun k2 =>
    fNB (Nat.mul (Nat.mul 4 k) s) fun c4ks =>
    let limit := Nat.mul 8192 M
    match Nat.beq (Nat.shiftRight pk 180) 0 with
    | true =>
      doMainFast s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 h0 f56 f142 f156 pk limit R P Xf U V 0 0
    | false =>
      fNB (Nat.mod (Nat.shiftRight pk 180) 16384) fun f180 =>
      fNB (U 0) fun u0 =>
      fNB (V 0) fun v0 =>
      pivotChain s k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks 0 f180 32 768 pk 194 R U V
        (doMainFast s v T k sS2 kvS2 c2T0vS v2 c2vkS k2 c4ks l0 h0 f56 f142 f156 pk limit R P Xf U V)
        16 1 0 u0 v0 0

private theorem block0_sound (s v T k pk : Nat) (R P Xf U V : Nat → Nat) (idx l r : Nat)
    (hl : l = Blocks.edge pk idx) (hr : r = Blocks.edge pk (idx + 1)) (hk : Blocks.kind pk idx = 0)
    (hle1 : l ≤ r) (hle2 : r ≤ 8192) :
    blockOK s v k pk R idx = true ∧ Xf r - Xf l = blockCost s v T k pk P Xf U V idx := by
  constructor
  · unfold blockOK coarseTest; dsimp only
    rw [← hl, ← hr, hk, if_pos rfl]
    rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt
    · rw [decide_eq_true rfl, Bool.true_or]
    · rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]; exact ⟨decide_eq_true ⟨hlt, hle2⟩, rfl⟩
  · unfold blockCost coarseCost diff
    rw [← hl, ← hr, hk, if_pos rfl]

private theorem doMainFast_sound (s M v T k pk : Nat) (R P Xf U V : Nat → Nat) (t startEdge startAcc : Nat)
    (ht : Blocks.extra pk = t)
    (hsE : startEdge = Blocks.edge pk t)
    (h : doMainFast s v T k (s * 10000000000000000) ((k + v) * 10000000000000000)
          ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          ((pk >>> 28) % 16384) ((pk >>> 42) % 16384) ((pk >>> 56) % 16384)
          ((pk >>> 142) % 16384) ((pk >>> 156) % 16384) pk (8192 * M) R P Xf U V startEdge startAcc = true) :
    (∀ j < 13, blockOK s v k pk R (t + j) = true) ∧
    startAcc + ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (t + j) < 8192 * M := by
  rw [doMainFast] at h
  have he1 : Blocks.edge pk (t + 1) = (pk >>> 28) % 16384 := by
    unfold Blocks.edge Blocks.pivot field; rw [ht]
    simp only [show t + 1 ≠ 0 by omega, ↓reduceIte, show ¬(t + 1 ≤ t) by omega,
               show t + 1 - t = 1 by omega, show (1 : Nat) ≤ 9 by decide, Nat.sub_self,
               Nat.mul_zero, Nat.zero_mul, Nat.zero_div, Nat.add_zero]; rfl
  have he10 : Blocks.edge pk (t + 10) = (pk >>> 56) % 16384 := by
    unfold Blocks.edge field; rw [ht]
    simp only [show t + 10 ≠ 0 by omega, ↓reduceIte, show ¬(t + 10 ≤ t) by omega,
               show t + 10 - t = 10 by omega, show ¬(10 ≤ 9) by decide]; rfl
  have he11 : Blocks.edge pk (t + 11) = (pk >>> 142) % 16384 := by
    unfold Blocks.edge field; rw [ht]
    simp only [show t + 11 ≠ 0 by omega, ↓reduceIte, show ¬(t + 11 ≤ t) by omega,
               show t + 11 - t = 11 by omega, show ¬(11 ≤ 9) by decide, show (11 : Nat) ≠ 10 by decide,
               show (11 : Nat) < 13 by decide, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rfl
  have he12 : Blocks.edge pk (t + 12) = (pk >>> 156) % 16384 := by
    unfold Blocks.edge field; rw [ht]
    simp only [show t + 12 ≠ 0 by omega, ↓reduceIte, show ¬(t + 12 ≤ t) by omega,
               show t + 12 - t = 12 by omega, show ¬(12 ≤ 9) by decide, show (12 : Nat) ≠ 10 by decide,
               show (12 : Nat) < 13 by decide]; rfl
  have he13 : Blocks.edge pk (t + 13) = 8192 := by
    unfold Blocks.edge; rw [ht]
    simp only [show t + 13 ≠ 0 by omega, ↓reduceIte, show ¬(t + 13 ≤ t) by omega,
               show t + 13 - t = 13 by omega, show ¬(13 ≤ 9) by decide, show (13 : Nat) ≠ 10 by decide,
               show ¬(13 < 13) by decide]
  have hk0 : Blocks.kind pk t = 0 := by
    unfold Blocks.kind; rw [ht]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, true_or]
  have hk9 : Blocks.kind pk (t + 9) = 0 := by
    unfold Blocks.kind; rw [ht]; simp only [show ¬(t + 9 < t) by omega, ↓reduceIte, show t + 9 - t = 9 by omega, or_true]
  have hk10 : Blocks.kind pk (t + 10) = (pk >>> 170) % 4 := by
    unfold Blocks.kind field; rw [ht]
    simp only [show ¬(t + 10 < t) by omega, ↓reduceIte, show t + 10 - t = 10 by omega,
               show ¬(10 = 0 ∨ 10 = 9) by decide, show ¬(10 < 9) by decide, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rfl
  have hk11 : Blocks.kind pk (t + 11) = (pk >>> 172) % 4 := by
    unfold Blocks.kind field; rw [ht]
    simp only [show ¬(t + 11 < t) by omega, ↓reduceIte, show t + 11 - t = 11 by omega,
               show ¬(11 = 0 ∨ 11 = 9) by decide, show ¬(11 < 9) by decide]; rfl
  have hk12 : Blocks.kind pk (t + 12) = (pk >>> 174) % 4 := by
    unfold Blocks.kind field; rw [ht]
    simp only [show ¬(t + 12 < t) by omega, ↓reduceIte, show t + 12 - t = 12 by omega,
               show ¬(12 = 0 ∨ 12 = 9) by decide, show ¬(12 < 9) by decide]; rfl
  have hf10 : Blocks.fee pk (t + 10) = 100000 * ((pk >>> 151) % 512) := by
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬(t + 10 < t) by omega, ↓reduceIte, show t + 10 - t - 1 = 9 by omega]; rfl
  have hf11 : Blocks.fee pk (t + 11) = 100000 * ((pk >>> 160) % 512) := by
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬(t + 11 < t) by omega, ↓reduceIte, show t + 11 - t - 1 = 10 by omega]; rfl
  have hf12 : Blocks.fee pk (t + 12) = 100000 * ((pk >>> 169) % 512) := by
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬(t + 12 < t) by omega, ↓reduceIte, show t + 12 - t - 1 = 11 by omega]; rfl
  obtain ⟨hb1, h⟩ := andBle_true h
  obtain ⟨hb2, h⟩ := andBle_true h
  rw [fNB_eq, fNB_eq, fNB_eq] at h
  have ⟨hok0, hc0⟩ := block0_sound s v T k pk R P Xf U V t startEdge ((pk >>> 28) % 16384)
    hsE he1.symm hk0 hb1 hb2
  have hEp : ∀ j < 8, Blocks.edge pk ((t + 1) + j + 1) =
      (pk >>> 28) % 16384 + ((pk >>> 42) % 16384 - (pk >>> 28) % 16384) * (1 + j) * (16 + (1 + j)) / 192 := by
    intro j hj
    unfold Blocks.edge Blocks.pivot field; rw [ht]
    simp only [show (t + 1) + j + 1 ≠ 0 by omega, ↓reduceIte, show ¬((t + 1) + j + 1 ≤ t) by omega,
               show (t + 1) + j + 1 - t = j + 2 by omega, show j + 2 ≤ 9 by omega,
               show j + 2 - 1 = 1 + j by omega]; rfl
  have hKp : ∀ j < 8, Blocks.kind pk ((t + 1) + j) = 3 := by
    intro j hj
    unfold Blocks.kind; rw [ht]
    simp only [show ¬((t + 1) + j < t) by omega, ↓reduceIte,
               show (t + 1) + j - t = j + 1 by omega, show ¬(j + 1 = 0 ∨ j + 1 = 9) by omega,
               show j + 1 < 9 by omega]
  have hFp : ∀ j < 8, Blocks.fee pk ((t + 1) + j) = 100000 * ((pk >>> (70 + 9 * j)) % 512) := by
    intro j hj
    unfold Blocks.fee field; rw [ht]
    simp only [show ¬((t + 1) + j < t) by omega, ↓reduceIte,
               show (t + 1) + j - t - 1 = j by omega]; rfl
  have ⟨hokP, hcont⟩ := pivotChain_sound s v T k ((pk >>> 28) % 16384)
    ((pk >>> 42) % 16384 - (pk >>> 28) % 16384) 16 192 pk R P Xf U V _
    8 (t + 1) 70 1 ((pk >>> 28) % 16384) (U ((pk >>> 28) % 16384)) (V ((pk >>> 28) % 16384))
    (startAcc + (Xf ((pk >>> 28) % 16384) - Xf startEdge))
    hEp hKp hFp he1.symm rfl rfl h
  rw [show (t + 1) + 8 = t + 9 by omega] at hcont
  obtain ⟨hb9a, hcont⟩ := andBle_true hcont
  obtain ⟨hb9b, hcont⟩ := andBle_true hcont
  rw [fNB_eq] at hcont
  have ⟨hok9, hc9⟩ := block0_sound s v T k pk R P Xf U V (t + 9) (Blocks.edge pk (t + 9))
    ((pk >>> 56) % 16384) rfl (by rw [show t + 9 + 1 = t + 10 by omega]; exact he10.symm) hk9 hb9a hb9b
  have ⟨hok10, hcont10⟩ := tailBlock_sound s v T k pk (t + 10) _ _ _ _ R P Xf U V _ _
    he10.symm (by rw [show t + 10 + 1 = t + 11 by omega]; exact he11.symm) hk10.symm hf10.symm hcont
  have ⟨hok11, hcont11⟩ := tailBlock_sound s v T k pk (t + 11) _ _ _ _ R P Xf U V _ _
    he11.symm (by rw [show t + 11 + 1 = t + 12 by omega]; exact he12.symm) hk11.symm hf11.symm hcont10
  have ⟨hok12, hcont12⟩ := tailBlock_sound s v T k pk (t + 12) _ _ _ _ R P Xf U V _ _
    he12.symm (by rw [show t + 12 + 1 = t + 13 by omega]; exact he13.symm) hk12.symm hf12.symm hcont11
  have hlt := ble_succ_lt hcont12
  simp only [nb_add, nb_sub] at hlt
  rw [hc0, hc9] at hlt
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ 8) ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with
      rfl | ⟨hj1, hj8⟩ | rfl | rfl | rfl | rfl
    · rw [Nat.add_zero]; exact hok0
    · have := hokP (j - 1) (by omega); rwa [show t + 1 + (j - 1) = t + j by omega] at this
    · exact hok9
    · exact hok10
    · exact hok11
    · exact hok12
  · have hsum13 : ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (t + j) =
        blockCost s v T k pk P Xf U V t +
        (∑ j ∈ Finset.range 8, blockCost s v T k pk P Xf U V ((t + 1) + j)) +
        blockCost s v T k pk P Xf U V (t + 9) +
        blockCost s v T k pk P Xf U V (t + 10) +
        blockCost s v T k pk P Xf U V (t + 11) +
        blockCost s v T k pk P Xf U V (t + 12) := by
      rw [show (13 : Nat) = 12 + 1 by rfl, Finset.sum_range_succ,
          show (12 : Nat) = 11 + 1 by rfl, Finset.sum_range_succ,
          show (11 : Nat) = 10 + 1 by rfl, Finset.sum_range_succ,
          show (10 : Nat) = 9 + 1 by rfl, Finset.sum_range_succ,
          show (9 : Nat) = 8 + 1 by rfl, Finset.sum_range_succ', Nat.add_zero]
      have hs8 : ∑ j ∈ Finset.range 8, blockCost s v T k pk P Xf U V (t + (j + 1)) =
          ∑ j ∈ Finset.range 8, blockCost s v T k pk P Xf U V ((t + 1) + j) :=
        Finset.sum_congr rfl fun j _ => by rw [show t + (j + 1) = (t + 1) + j by omega]
      rw [hs8]; omega
    rw [hsum13]
    omega

theorem chargeOuterFast_sound (C : DualRate) (s M z w pk : Nat) (R P Xf U V : Nat → Nat)
    (h : chargeOuterFast C s M z w pk R P Xf U V = true) :
    chargeOuter C s M z w pk R P Xf U V = true := by
  rw [chargeOuterFast] at h
  rw [fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq] at h
  have hT : Nat.mod pk 268435456 = field 0 28 pk := by
    unfold field; rw [Nat.shiftRight_zero, show (1 <<< 28 : Nat) = 268435456 by decide]; rfl
  have hk : Nat.div (Nat.sub (Nat.add (Nat.mul (field 0 28 pk) (field 0 28 pk)) (Nat.sub s (Nat.sub z 215000))) 1)
      (Nat.sub s (Nat.sub z 215000)) = up (field 0 28 pk * field 0 28 pk) (s - (z - T₀)) := rfl
  rw [hT, hk] at h
  unfold chargeOuter; dsimp only
  generalize field 0 28 pk = T at h ⊢
  generalize up (T * T) (s - (z - T₀)) = k at h ⊢
  cases hor : outerRateFast C s w z (Nat.sub z 215000) T k with
  | false => rw [hor] at h; exact Bool.noConfusion h
  | true =>
    rw [hor] at h
    have hor' := outerRateFast_sound C s w z T k hor
    rw [fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq, fNB_eq] at h
    have hv_eq : Nat.sub z 215000 = z - T₀ := rfl
    rw [hv_eq] at h
    generalize (z - T₀) = v at h ⊢
    simp only [nb_add, nb_sub, nb_mul, nb_div, nb_mod, nb_shr] at h
    have hInv : Blocks.account N S M T₀ s v T k pk R P Xf U V = true := by
      unfold Blocks.account Blocks.invoice
      have hEnd : Blocks.edge pk (Blocks.size pk) = 8192 := by
        unfold Blocks.edge Blocks.size
        generalize Blocks.extra pk = t
        simp only [show t + 13 ≠ 0 by omega, ↓reduceIte, show ¬(t + 13 ≤ t) by omega,
                   show t + 13 - t = 13 by omega, show ¬(13 ≤ 9) by decide, show (13 : Nat) ≠ 10 by decide,
                   show ¬(13 < 13) by decide]
      rw [show N = 8192 by rfl, decide_eq_true hEnd, Bool.true_and, Bool.and_eq_true, allN_eq, decide_eq_true_eq, sumN_eq]
      cases hex : Nat.beq (pk >>> 180) 0 with
      | true =>
        rw [hex] at h
        have ht0 : Blocks.extra pk = 0 := by unfold Blocks.extra; rw [if_pos (beq_true_eq hex)]
        have hsz : Blocks.size pk = 13 := by unfold Blocks.size; rw [ht0]
        rw [hsz]
        have ⟨hok, hsum⟩ := doMainFast_sound s M v T k pk R P Xf U V 0 0 0 ht0
          (by unfold Blocks.edge; rfl) h
        refine ⟨fun i hi => by have := hok i hi; rwa [Nat.zero_add] at this, ?_⟩
        rw [Nat.zero_add] at hsum
        have hs : ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (0 + j) =
            ∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V j :=
          Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add]
        rw [hs] at hsum; exact hsum
      | false =>
        rw [hex] at h
        rw [fNB_eq, fNB_eq, fNB_eq] at h
        simp only [nb_mod, nb_shr] at h
        have ht16 : Blocks.extra pk = 16 := by unfold Blocks.extra; rw [if_neg (beq_false_ne hex)]
        have hsz : Blocks.size pk = 29 := by unfold Blocks.size; rw [ht16]
        rw [hsz]
        have hEp : ∀ j < 16, Blocks.edge pk (0 + j + 1) =
            0 + ((pk >>> 180) % 16384) * (1 + j) * (32 + (1 + j)) / 768 := by
          intro j hj
          unfold Blocks.edge Blocks.pivot field; rw [ht16]
          rw [show 0 + j + 1 = 1 + j by omega]
          simp only [show 1 + j ≠ 0 by omega, ↓reduceIte, show 1 + j ≤ 16 by omega, Nat.sub_zero, Nat.zero_add]
          rw [show (1 <<< 14 : Nat) = 16384 by decide, show 2 * 16 = 32 by decide, show 3 * 16 * 16 = 768 by decide]
        have hKp : ∀ j < 16, Blocks.kind pk (0 + j) = 3 := by
          intro j hj; unfold Blocks.kind; rw [ht16]; simp only [show 0 + j < 16 by omega, ↓reduceIte]
        have hFp : ∀ j < 16, Blocks.fee pk (0 + j) = 100000 * ((pk >>> (194 + 9 * j)) % 512) := by
          intro j hj; unfold Blocks.fee field; rw [ht16]
          rw [show (1 <<< 9 : Nat) = 512 by decide]
          simp only [Nat.zero_add, hj, ↓reduceIte]
        let cont := doMainFast s v T k (s * 10000000000000000) ((k + v) * 10000000000000000)
          ((430000 + v) * 100000000) (v * v) (200000000 * v * k) (k * k) (4 * k * s)
          (pk >>> 28 % 16384) (pk >>> 42 % 16384) (pk >>> 56 % 16384) (pk >>> 142 % 16384)
          (pk >>> 156 % 16384) pk (8192 * M) R P Xf U V
        have ⟨hok16, hcont16⟩ := pivotChain_sound s v T k 0 ((pk >>> 180) % 16384) 32 768 pk R P Xf U V cont
          16 0 194 1 0 (U 0) (V 0) 0 hEp hKp hFp (by unfold Blocks.edge; rfl) rfl rfl h
        rw [Nat.zero_add, Nat.zero_add] at hcont16
        have ⟨hok13, hsum13⟩ := doMainFast_sound s M v T k pk R P Xf U V 16 (Blocks.edge pk 16)
          (∑ j ∈ Finset.range 16, blockCost s v T k pk P Xf U V (0 + j)) ht16 rfl hcont16
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases h16 : i < 16
          · have := hok16 i h16; rwa [Nat.zero_add] at this
          · have := hok13 (i - 16) (by omega); rwa [show 16 + (i - 16) = i by omega] at this
        · have hsp : ∑ j ∈ Finset.range 29, blockCost s v T k pk P Xf U V j =
              (∑ j ∈ Finset.range 16, blockCost s v T k pk P Xf U V (0 + j)) +
              (∑ j ∈ Finset.range 13, blockCost s v T k pk P Xf U V (16 + j)) := by
            generalize blockCost s v T k pk P Xf U V = f
            rw [show (29 : Nat) = 16 + 13 by decide, Finset.sum_range_add]
            have h0 : ∑ j ∈ Finset.range 16, f j = ∑ j ∈ Finset.range 16, f (0 + j) :=
              Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add]
            rw [h0]
          rw [← hsp] at hsum13
          exact hsum13
    rw [hor', hInv]; rfl

end Iris71.Certificate.Ribbon.SupplyFast
end BoostSupplyFast
