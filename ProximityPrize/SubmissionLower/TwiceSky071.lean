-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky070
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisForcedPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
def Sparse (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) (q : I → ℕ) (E : ℕ) :=
  ∀ i, 4 ≤ q i → (Γ.filter fun z => ¬(A i).hit (f z) (label z)).card ≤ 2*E
theorem discard (h : Sparse A f Γ q E) :
    (bad₄ rack.μ A (bump q) f Γ).card ≤ 3000*E := by
  let R (z : K) (i : I) := 5 ≤ bump q i ∧ ¬(A i).hit (f z) (label z)
  have hb (i : I) : (Γ.filter fun z => R z i).card ≤
      if 5 ≤ bump q i then 2*E else 0 := by
    by_cases hi : 5 ≤ bump q i
    · have he : 4 ≤ q i := by unfold bump at hi; omega
      simpa only [R,hi,true_and,ite_true] using h i he
    · simp [R,hi]
  have hc : (rack.μ+1)*(bad₄ rack.μ A (bump q) f Γ).card ≤ cnt (bump q) 5*(2*E) :=
    charge_select Γ (bump q) R hb
  have hd := hc.trans (Nat.mul_le_mul_right _ (cnt_le ..))
  simp only [rack,sites] at hd ⊢
  omega
theorem result_safe : (10000+89000*(rack.jet-1))*(rack.s+rack.w)+10000*3500 ≤
    10000*342470 := by decide
theorem price (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5)
    (hf : Solves f Γ P) (hm : Sparse A f Γ q E)
    (hl : 5902 ≤ cnt q 4) (hb : cnt q 4 ≤ ht P-4*d₀)
    (ha : 2*cnt q 3+cnt q 4+3*cnt q 5 ≤ 3*d₀+3*(ht P-4*d₀))
    {D : ℕ} (hd : D ≤ 500*E) :
    D + Γ.card ≤ 342472*E := by
  let Δ := Γ.filter fun z => ¬rack.μ < lost₄ A (f z) (label z) (bump q)
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hs : (bad₄ rack.μ A (bump q) f Γ).card + Δ.card = Γ.card :=
    card_filter_add_card_filter_not _
  have hm' := budget rack rack_safe rack_match rack_extra rack_fits hq hl
    (cnt_le ..) hE he (quartic_ht hu) ha hb
  have hδ : D + (bad₄ rack.μ A (bump q) f Γ).card ≤ 3500*E :=
    (Nat.add_le_add hd (discard hm)).trans (by omega)
  rw [← hs,← add_assoc]
  have hr := rate (R := Δ.card) hE rack_safe.2.2.2.2.2.1 result_safe hδ
  refine hr ((hg.mono hΔ).reach hi hu hv hh (fun z hz => hf z (hΔ hz)) he
    (p := rack.plan (bump q)) ⟨rack_safe.1,rack_safe.2.2.1⟩ rack_safe.2.2.2.2.2.1 ?_ hm')
  intro z hz
  have hl' : lost₄ A (f z) (label z) (bump q) ≤ rack.μ := le_of_not_gt (mem_filter.mp hz).2
  have hc := gain_floor (hg.hits z (hΔ hz)) hl' rack.B rack.w rack.m rack.u
  rw [bump_eq] at hc
  exact hc
end Forced
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisForcedLimit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
def Frequent (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) (q : I → ℕ) (E : ℕ) :=
  ∀ Δ : Finset K, Δ ⊆ Γ → Γ.card ≤ Δ.card + 500*E →
    ∃ i, 4 ≤ q i ∧ 2*E < (Δ.filter fun z => ¬(A i).hit (f z) (label z)).card
theorem price_or_frequent (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5) (hf : Solves f Γ P)
    (hl : 5902 ≤ cnt q 4) (hb : cnt q 4 ≤ ht P-4*d₀)
    (hz : ∃ (z : L) (W : Root P z), W.I₀ ≠ 0) :
    Γ.card ≤ 342472*E ∨
      2*cnt q 3+cnt q 4+3*cnt q 5 ≤ 3*d₀+3*(ht P-4*d₀) ∧ Frequent A f Γ q E := by
  obtain ⟨z,W,hz⟩ := hz
  have ha := W.strong_index hh hg.injective hu hv.le hz
  by_cases hc : Γ.card ≤ 342472*E
  · exact Or.inl hc
  refine Or.inr ⟨ha,?_⟩
  intro Δ hΔ hs
  by_contra! hm
  have hh' := price (hg.mono hΔ) hh hi hu hv he hE hq (fun z hz => hf z (hΔ hz))
    hm hl hb ha (D := Γ.card-Δ.card) (by omega)
  omega
theorem flow_limit {a b k x : ℕ} (hk : k ≤ b) (hb : b ≤ x)
    (ht : 205367*1476+2052*min x 270125 < a*1476+b*1452+k*1428)
    (hf : 3*a+b+4*k ≤ 4*d₀+5*x) :
    32000 < x := by
  unfold d₀ at *
  omega
end Forced
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisDifference -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
theorem difference {u T : Polynomial L} {n : ℕ}
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hd : T^(n+1) ∣ W.adjust u) :
    T^n ∣ W.I₀ * W.velocity - 6 * W.Q^4 * sample u z (negBias P) -
      6 * W.Q^4 * sample u z P := by
  have hq : T^n ∣ W.I₀ - W.Q^2*(6*sample u z (slope P)) := by
    rw [W.moment_eq hu hv u,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
  have he : sample u z (negBias P) = u.derivative * sample u z (slope P) - sample u z P := by
    rw [negBias,map_sub,map_mul,show sample u z vVar = _ from insert_V u u.derivative z]
  rw [he]
  have hvel := dvd_mul_of_dvd_right (W.approximate_velocity hd) W.I₀
  have hm := dvd_mul_of_dvd_right hq (W.Q^2 * u.derivative)
  convert dvd_add hvel hm using 1
  ring
theorem residue {u T : Polynomial L} {n : ℕ}
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hd : T^(n+1) ∣ W.adjust u) :
    T^n ∣ W.flow - 6*(W.R*W.Q)^4 * sample u z P := by
  have he := W.residual hu hv ((bias_degree (by decide) P).trans
    ((degree0 _).trans hu)) (bias_low hv) u
  have h₁ := dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _).trans he) 6
  have h₂ := dvd_mul_of_dvd_right (W.difference hu hv hd) (W.R^4)
  unfold flow
  convert dvd_add h₁ h₂ using 1
  ring
theorem lift_at {α : L} (hq : W.Q.eval α ≠ 0) (n : ℕ) :
    ∃ u, (Polynomial.X - Polynomial.C α)^n ∣ W.adjust u := by
  let T := Polynomial.X - Polynomial.C α
  have hc : IsCoprime T W.Q := (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    fun hd => hq (Polynomial.dvd_iff_isRoot.mp hd)
  have hh : IsCoprime (T^n) W.Q := hc.pow_left
  obtain ⟨a,b,hb⟩ := hh
  refine ⟨-b*W.N,a*W.N,?_⟩
  unfold adjust
  linear_combination -W.N*hb
theorem lift_flow {α : L} (hq : W.Q.eval α ≠ 0) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P ≤ 1) (hf : W.flow = 0) (n : ℕ) :
    ∃ u, (Polynomial.X - Polynomial.C α)^n ∣ W.adjust u ∧
      (Polynomial.X - Polynomial.C α)^n ∣ sample u z P := by
  let T := Polynomial.X - Polynomial.C α
  let D := 6 * (W.R * W.Q)^4
  have hd : D ≠ 0 := mul_ne_zero six_ne (pow_ne_zero _ (mul_ne_zero W.r_ne W.q_ne))
  let m := Polynomial.rootMultiplicity α D
  obtain ⟨u,hu'⟩ := W.lift_at hq (m+n+1)
  refine ⟨u,(pow_dvd_pow _ (show n ≤ m+n+1 by omega)).trans hu',?_⟩
  by_cases hz : sample u z P = 0
  · rw [hz]
    exact dvd_zero _
  have hc := W.residue hu hv hu'
  rw [hf,zero_sub,dvd_neg] at hc
  have h := (Polynomial.le_rootMultiplicity_iff (mul_ne_zero hd hz)).mpr hc
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hd hz)] at h
  exact (Polynomial.le_rootMultiplicity_iff hz).mp (Nat.le_of_add_le_add_left h)
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisBlend -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
section
variable {R : Type} [CommRing R]
def blend (n q x₀ x₁ x₂ x₃ x₄ : R) :=
  (n-q)*(n-2*q)*(n-3*q)*(n-4*q)*x₀ -
  4*n*(n-2*q)*(n-3*q)*(n-4*q)*x₁ +
  6*n*(n-q)*(n-3*q)*(n-4*q)*x₂ -
  4*n*(n-q)*(n-2*q)*(n-4*q)*x₃ +
  n*(n-q)*(n-2*q)*(n-3*q)*x₄
theorem blend_mono (n q a : R) {i : ℕ} (hi : i ≤ 4) :
    blend n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i) =
      24*a*n^i*q^(4-i) := by
  unfold blend
  interval_cases i <;> norm_num <;> ring
theorem blend_line (n q c b k : R) :
    let f := fun t => (t-c)^3*(k-b*(t-c))
    blend n q (f 0) (f 1) (f 2) (f 3) (f 4) =
      24*(n-c*q)^3*(k*q-b*(n-c*q)) := by
  dsimp [blend]
  ring
theorem blend_map {S : Type} [CommRing S] (φ : R →+* S) (n q x₀ x₁ x₂ x₃ x₄ : R) :
    φ (blend n q x₀ x₁ x₂ x₃ x₄) = blend (φ n) (φ q)
      (φ x₀) (φ x₁) (φ x₂) (φ x₃) (φ x₄) := by simp only [blend,map_sub,map_add,map_mul,map_ofNat]
end
theorem blend_term (n q r a : Polynomial L) {i : ℕ} (hi : i ≤ 4) :
    24 * (a * (r*n)^i * (r*q)^(4-i)) =
      r^4 * blend n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i) := by
  rw [blend_mono n q a hi,mul_pow,mul_pow]
  have h : r^4 = r^i*r^(4-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [h]
  ring
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisBlendErase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
theorem blend_erase {Q : Panel} (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0) :
    24*sample 0 z (erase P Q) = W.R^4 *
      blend (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
        (insert 3 0 z Q) (insert 4 0 z Q) := by
  conv_rhs => rw [Q.as_sum]
  unfold erase Map2.lift
  simp only [map_sum,blend,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hx := degreeOf_le_iff.mp hu _ hd
  have hz := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
  have hh : sample 0 z (stem P) = W.R*(-W.N) := by
    rw [stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
    rfl
  have he (u : Polynomial L) :
      insert u 0 z (monomial d (Q.coeff d)) =
        (Polynomial.C (Q.coeff d) * Polynomial.X^(d 2) * Polynomial.C z^(d 3)) * u^(d 0) := by
    rw [insert_monomial,hz,pow_zero]
    ring
  rw [erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,← W.lead]
  simp only [he]
  have ht : sample 0 z (MvPolynomial.C (Q.coeff d)) = _ := insert_C 0 (Polynomial.derivative 0) z (Q.coeff d)
  have hu' : sample 0 z xVar = Polynomial.X := insert_X ..
  have hv' : sample 0 z zVar = Polynomial.C z := insert_Z ..
  rw [ht,hu',hv']
  refine Eq.trans ?_ (blend_term (-W.N) W.Q W.R
    (Polynomial.C (Q.coeff d) * Polynomial.X^(d 2) * Polynomial.C z^(d 3)) hx)
  ring
def read (W : Root P z) (Q : Panel) :=
  blend (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
    (insert 3 0 z Q) (insert 4 0 z Q)
theorem read_flow (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hf : W.flow = 0) :
    24*(W.I₀*W.velocity) = 6*W.read (negBias P) := by
  have he := W.blend_erase
    ((bias_degree (by decide : (0:Fin 4) ≠ 1) P).trans ((degree0 _).trans hu)) (bias_low hv)
  change _ = W.R^4 * W.read _ at he
  apply mul_left_cancel₀ (pow_ne_zero 4 W.r_ne)
  unfold flow at hf
  linear_combination 24*hf + 6*he
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
structure Ready (P : Panel) : Prop where
  jet : jdeg P ≤ 4
  slope : degreeOf 1 P ≤ 1
  visible : ∃ d ∈ P.support, d 2 = 0
  order : xVar^4 ∣ scale P
theorem ready (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (ht : xVar^4 ∣ A.shift P) : Ready (A.move P) := by
  rw [A.shift_scale] at ht
  exact ⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,A.boundary hi hv,ht⟩
def line (P : Panel) := face P 2 1 1
def top (P : Panel) := face P 4 0 0
def turn (P : Panel) := face P 3 1 1
theorem Ready.nonempty (h : Ready P) : line P ≠ 0 ∨ top P ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := h.visible
  have h₀ := jdeg_le.mp h.jet _ hd
  have h₁ := degreeOf_le_iff.mp h.slope _ hd
  have ht := scale_bottom (n := 3) h.slope h.order hd
  have hv : d 1 = 0 := by
    by_contra! hn
    have he : d 1 = 1 := by omega
    have hb : d 0 = 3 := by omega
    exact face_ne hd (by rw [hb,he,hx]; exact lead_face (i := 3) h.slope h.order)
  have hne := face_ne hd
  rw [hv,hx] at hne
  rcases show d 0 = 3 ∨ d 0 = 4 by omega with he|he
  · left
    rw [he,border_face (i := 2) (k := 0) h.slope h.order,neg_ne_zero] at hne
    exact hne
  · rw [he] at hne
    exact Or.inr hne
def lower (P : Panel) (z : L) (u : Polynomial L) :=
  u^3 * (Polynomial.C ((top P).eval z)*u - Polynomial.C ((line P).eval z))
def small (P : Panel) (z : L) (u : Polynomial L) :=
  Polynomial.C ((face P 2 0 1).eval z) * u^2 +
  Polynomial.C ((face P 3 0 1).eval z) * u^3 +
  Polynomial.C ((face P 4 0 1).eval z) * u^4
def ramp (P : Panel) (z : L) (u : Polynomial L) :=
  u^2 * (Polynomial.C ((line P).eval z) + Polynomial.C ((turn P).eval z)*u)
theorem Ready.film_two (h : Ready P) (u v : Polynomial L) (z : L) :
    insert u v z (film P 2) =
      lower P z u + Polynomial.X*(small P z u + ramp P z u * v) := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h001 : face P 0 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h011 : face P 0 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h101 : face P 1 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h111 : face P 1 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h200 : face P 2 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h310 : face P 3 1 0 = 0 := lead_face (i := 3) h.slope h.order
  have h41 (i : ℕ) : face P 4 1 i = 0 := by
    refine face_zero fun d hd h₀ h₁ _ => ?_
    have ht := jdeg_le.mp h.jet d hd
    omega
  have h300 := border_face (i := 2) (k := 0) h.slope h.order
  rw [film_insert]
  simp only [sum_range_succ,range_zero,sum_empty,h000,h001,h010,h011,h100,h101,h110,h111,
    h200,h210,h310,h41,h300,Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,
    zero_mul,add_zero,zero_add,Polynomial.eval_neg,map_neg]
  unfold lower top small ramp line turn
  ring
theorem Ready.form (h : Ready P) :
    ∃ Q : Panel, ∀ (u v : Polynomial L) (z : L), insert u v z P =
      lower P z u + Polynomial.X*(small P z u + ramp P z u * v) +
      Polynomial.X^2 * insert u v z Q := by
  obtain ⟨Q,hQ⟩ := truncate h.jet h.slope 2
  refine ⟨Q,fun u v z => ?_⟩
  have he := congrArg (insert u v z) hQ
  rw [map_sub,h.film_two,map_mul,map_pow,insert_X] at he
  rw [sub_eq_iff_eq_add'.mp he]
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
open Germ Sheet
theorem Ready.value (h : Ready P) (u v : Polynomial L) (z : L) :
    (insert u v z P).eval 0 =
      (u.eval 0)^3*((top P).eval z * u.eval 0 - (line P).eval z) := by
  obtain ⟨Q,hQ⟩ := h.form
  rw [hQ]
  simp [lower]
theorem delta_zero (A : Frame) (u : Polynomial L) (z : L) :
    (delta A u z).eval 0 = u.eval A.α - A.c z := by
  rw [delta,Polynomial.eval_sub,taylor_0,Polynomial.eval_C]
theorem value (h : Ready (A.move P)) (u : Polynomial L) (z : L) :
    (sample u z P).eval A.α =
      (u.eval A.α - A.c z)^3*((top (A.move P)).eval z * (u.eval A.α - A.c z) -
        (line (A.move P)).eval z) := by
  rw [← taylor_0,← moved,sample,h.value,delta_zero]
theorem neg_value (h : Ready (A.move P)) (u z : L) :
    (insert (Polynomial.C u) 0 z (negBias P)).eval A.α =
      (u - A.c z)^3*((line (A.move P)).eval z - (top (A.move P)).eval z * (u - A.c z)) := by
  have hv := value h (Polynomial.C u) z
  rw [sample,Polynomial.derivative_C,Polynomial.eval_C] at hv
  rw [negBias,map_sub,map_mul,insert_V,zero_mul,zero_sub,Polynomial.eval_neg,hv]
  ring
theorem residual_root (h : Ready (A.move P)) {u : Polynomial L}
    (hs : sample u z P = 0) (hm : ¬A.hit u z) :
    (top (A.move P)).eval z * (u.eval A.α - A.c z) = (line (A.move P)).eval z := by
  have hh := value h u z
  rw [hs,Polynomial.eval_zero,eq_comm] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hm)))
theorem first_coefficient (h : Ready P) (u v : Polynomial L) (z : L) :
    (insert u v z P).coeff 1 =
      (lower P z u).coeff 1 + (small P z u).eval 0 +
        (u.eval 0)^2*((line P).eval z + (turn P).eval z*u.eval 0)*v.eval 0 := by
  obtain ⟨Q,hQ⟩ := h.form
  rw [hQ,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_X_mul,
    Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]
  simp [ramp,add_assoc]
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankBias -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
open Flank
theorem read_at {A : Frame} (h : Ready (A.move P)) :
    (W.read (negBias P)).eval A.α =
      24*(-W.N.eval A.α - A.c z*W.Q.eval A.α)^3*
        ((Flank.line (A.move P)).eval z * W.Q.eval A.α -
        (top (A.move P)).eval z * (-W.N.eval A.α - A.c z*W.Q.eval A.α)) := by
  change Polynomial.evalRingHom A.α _ = _
  rw [read,blend_map]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_neg]
  have ht (u : L) := neg_value h u z
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  have h₃ := ht 3
  have h₄ := ht 4
  rw [map_zero] at h₀
  rw [map_one] at h₁
  rw [map_ofNat] at h₂ h₃ h₄
  rw [h₀,h₁,h₂,h₃,h₄]
  exact blend_line _ _ _ _ _
theorem at_flow {A : Frame} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) (hf : W.flow = 0) :
    W.Good A ∨ (Flank.line (A.move P)).eval z * W.Q.eval A.α =
      (top (A.move P)).eval z * (-W.N.eval A.α - A.c z*W.Q.eval A.α) := by
  have h₀ : W.I₀.eval A.α = 0 := Polynomial.dvd_iff_isRoot.mp (W.vertical A hu hv ht)
  have he := congrArg (Polynomial.eval A.α) (W.read_flow hu hv hf)
  have h₆ : (6:L) ≠ 0 := by
    change ((6:ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  have h₂₄ : (24:L) ≠ 0 := by
    change ((24:ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,h₀,zero_mul,mul_zero,
    ← show Polynomial.C (6:L) = 6 from map_ofNat _ _,Polynomial.eval_C,W.read_at h,eq_comm] at he
  by_cases hg : W.Good A
  · exact Or.inl hg
  have hn : -W.N.eval A.α - A.c z*W.Q.eval A.α ≠ 0 := by
    unfold Good adjust at hg
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,mul_comm] at hg
    rw [← neg_add']
    exact neg_ne_zero.mpr hg
  exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h₆)).resolve_left
    (mul_ne_zero h₂₄ (pow_ne_zero _ hn))))
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankSlope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
open Germ Sheet
theorem slope_as_sub (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) (z : L) :
    sample u z (slope P) = insert u 1 z P - insert u 0 z P := by
  rw [P.as_sum,slope,map_sum,map_sum,map_sum,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h := degreeOf_le_iff.mp hv d hd
  rw [pderiv_monomial,sample,insert_monomial,insert_monomial,insert_monomial]
  rcases show d 1 = 0 ∨ d 1 = 1 by omega with he|he <;> simp [he]
theorem slope_derivative (h : Ready (A.move P)) (u : Polynomial L) (z : L) :
    (sample u z (slope P)).derivative.eval A.α =
      (u.eval A.α - A.c z)^2 * ((line (A.move P)).eval z +
        (turn (A.move P)).eval z * (u.eval A.α - A.c z)) := by
  rw [← taylor_0,Polynomial.taylor_derivative,← moved,← slope_move,Rigid.deriv₁,
    slope_as_sub h.slope,Polynomial.coeff_sub,first_coefficient h,first_coefficient h,
    Polynomial.eval_one,Polynomial.eval_zero,delta_zero]
  ring
theorem tip_as_sub (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (u : Polynomial L) :
    sample u z (tip P) = sample (u+1) z (slope P) + sample (u-1) z (slope P) -
      2*sample u z (slope P) := by
  apply mul_left_cancel₀ Root.six_ne
  rw [W.line hu hv]
  unfold Root.adjust
  linear_combination -(W.cubic_eq hu hv (u+1)) - (W.cubic_eq hu hv (u-1)) +
    2*(W.cubic_eq hu hv u)
theorem tip_derivative (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h : Ready (A.move P)) (u : Polynomial L) :
    (sample u z (tip P)).derivative.eval A.α =
      2*(line (A.move P)).eval z + 6*(turn (A.move P)).eval z * (u.eval A.α - A.c z) := by
  rw [tip_as_sub W hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
    Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
    slope_derivative h,slope_derivative h,slope_derivative h,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one]
  ring
theorem overlap (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P))
    {u : Polynomial L} (he : (W.adjust u).eval A.α = 0) :
    (line (A.move P)).eval z + 3*(turn (A.move P)).eval z * (u.eval A.α - A.c z) = 0 := by
  have hr : W.R.eval A.α = 0 := Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
  have hh := tip_derivative W hu hv h u
  rw [W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_mul,hr,he,mul_zero,zero_mul,add_zero] at hh
  apply mul_left_cancel₀ Rigid.double_nz
  linear_combination -hh
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankMiss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
theorem miss_contact (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) (hf : W.flow = 0)
    {u : Polynomial L} (hs : sample u z P = 0) (hm : ¬ A.hit u z)
    (hn : (line (A.move P)).eval z ≠ 0) :
    (W.adjust u).eval A.α = 0 ∧ W.Q.eval A.α ≠ 0 := by
  have hl := residual_root h hs hm
  have hne := left_ne_zero_of_mul (hl.trans_ne hn)
  rcases W.at_flow hu hv ht h hf with he|he
  · have hh := overlap W hu hv ht h (u := Polynomial.C (A.c z)) he
    rw [Polynomial.eval_C,sub_self,mul_zero,add_zero] at hh
    exact (hn hh).elim
  have ha : (W.adjust u).eval A.α = 0 := by
    apply mul_left_cancel₀ hne
    rw [Root.adjust,Polynomial.eval_add,Polynomial.eval_mul]
    linear_combination he + W.Q.eval A.α*hl
  refine ⟨ha,?_⟩
  intro hz
  rw [Root.adjust,Polynomial.eval_add,Polynomial.eval_mul,hz,zero_mul,add_zero] at ha
  exact Polynomial.not_isUnit_X_sub_C _ (W.primitive
    (Polynomial.dvd_iff_isRoot.mpr hz) (Polynomial.dvd_iff_isRoot.mpr ha))
theorem miss_factor (h : Ready (A.move P)) {u : Polynomial L}
    (hs : sample u z P = 0) (hm : ¬ A.hit u z)
    (hn : (line (A.move P)).eval z ≠ 0)
    (hl : (line (A.move P)).eval z + 3*(turn (A.move P)).eval z * (u.eval A.α - A.c z) = 0) :
    (top (A.move P)).eval z = -(3*(turn (A.move P)).eval z) := by
  have h₁ := residual_root h hs hm
  have h₂ := right_ne_zero_of_mul (h₁.trans_ne hn)
  apply mul_right_cancel₀ h₂
  linear_combination h₁ + hl
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankDiff -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
variable {u v d : Polynomial L} {n : ℕ}
theorem sub_product {a b c e : Polynomial L} (h₁ : d ∣ a-b) (h₂ : d ∣ c-e) :
    d ∣ a*c - b*e := by
  rw [show a*c - b*e = (a-b)*c + b*(c-e) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem sample_congr (hu : d ∣ u-v) (hv : d ∣ u.derivative-v.derivative)
    (Q : Panel) (z : L) :
    d ∣ sample u z Q - sample v z Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [sample,sample,insert_C,insert_C,sub_self]; exact dvd_zero _
  | add P Q hP hQ =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul,map_mul]
    apply sub_product hP
    fin_cases i
    · change d ∣ sample u z uVar - sample v z uVar
      rw [sample,sample,insert_U,insert_U]
      exact hu
    · change d ∣ sample u z vVar - sample v z vVar
      rw [sample,sample,insert_V,insert_V]
      exact hv
    · change d ∣ sample u z xVar - sample v z xVar
      rw [sample,sample,insert_X,insert_X,sub_self]
      exact dvd_zero _
    · change d ∣ sample u z zVar - sample v z zVar
      rw [sample,sample,insert_Z,insert_Z,sub_self]
      exact dvd_zero _
theorem small_congr (hu : d ∣ u-v) (P : Panel) (z : L) :
    d ∣ small P z u - small P z v := by
  unfold small
  rw [add_sub_add_comm,add_sub_add_comm]
  have hp (a : Polynomial L) (i : ℕ) : d ∣ a*u^i - a*v^i := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hu.trans (sub_dvd_pow_sub_pow ..)) _
  exact dvd_add (dvd_add (hp ..) (hp ..)) (hp ..)
theorem ramp_congr (hu : d ∣ u-v) (P : Panel) (z : L) :
    d ∣ ramp P z u - ramp P z v := by
  unfold ramp
  apply sub_product (hu.trans (sub_dvd_pow_sub_pow ..))
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right hu _
def difference (P : Panel) (z : L) (u v : Polynomial L) :=
  u^3*Polynomial.C ((top P).eval z) +
   (u^2+u*v+v^2)*(Polynomial.C ((top P).eval z)*v-Polynomial.C ((line P).eval z))
theorem lower_diff (P : Panel) (z : L) (u v : Polynomial L) :
    lower P z u - lower P z v = (u-v)*difference P z u v := by
  unfold lower difference
  ring
def leading (n : ℕ) (d : Polynomial L) :=
  Polynomial.C ((n:L)+1)*d + Polynomial.X*d.derivative
theorem derivative_diff (hu : u-v = Polynomial.X^(n+1)*d) :
    u.derivative-v.derivative = Polynomial.X^n * leading n d := by
  rw [← Polynomial.derivative_sub,hu,Polynomial.derivative_mul,
    Polynomial.derivative_pow_succ,Polynomial.derivative_X,pow_succ]
  unfold leading
  ring
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
variable {u v d : Polynomial L} {n : ℕ}
theorem principal (h : Ready P) (hu : u-v = Polynomial.X^(n+1)*d)
    (hs : Polynomial.X^(n+1+1) ∣ sample u z P)
    (ht : Polynomial.X^(n+1+1) ∣ sample v z P) :
    Polynomial.X ∣ d * difference P z u v + ramp P z u * leading n d := by
  obtain ⟨Q,hQ⟩ := h.form
  have hd : Polynomial.X^(n+1) ∣ u-v := ⟨d,hu⟩
  have hh := derivative_diff hu
  have hd' : Polynomial.X^n ∣ u.derivative-v.derivative := ⟨_,hh⟩
  have hh' := sample_congr ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) hd' Q z
  have h₁ : Polynomial.X^(n+1+1) ∣ Polynomial.X *
      ((small P z u-small P z v) + (ramp P z u-ramp P z v)*v.derivative) := by
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl (dvd_add (small_congr hd ..)
      (dvd_mul_of_dvd_left (ramp_congr hd ..) _))
  have h₂ : Polynomial.X^(n+1+1) ∣ Polynomial.X^2 * (sample u z Q - sample v z Q) := by
    rw [show n+1+1 = 2+n by omega,pow_add]
    exact mul_dvd_mul dvd_rfl hh'
  have h₃ := dvd_sub (dvd_sub (dvd_sub hs ht) h₁) h₂
  have he : (sample u z P-sample v z P -
      Polynomial.X*((small P z u-small P z v) + (ramp P z u-ramp P z v)*v.derivative)) -
      Polynomial.X^2*(sample u z Q-sample v z Q) =
      Polynomial.X^(n+1) * (d*difference P z u v + ramp P z u*leading n d) := by
    simp only [sample]
    rw [hQ u u.derivative,hQ v v.derivative]
    rw [pow_succ]
    linear_combination lower_diff P z u v + difference P z u v*hu +
      Polynomial.X*ramp P z u*hh
  rw [he,pow_succ _ (n+1)] at h₃
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp h₃
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlankSolve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Apex
namespace Flank
variable {P : Panel} {z : L} {A : Frame}
variable {u v d : Polynomial L} {n : ℕ}
theorem obstruction (h : Ready P) (hu : u-v = Polynomial.X^(n+1)*d)
    (hs : Polynomial.X^(n+1+1) ∣ sample u z P)
    (ht : Polynomial.X^(n+1+1) ∣ sample v z P)
    (hy : u.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0)
    (hl : (top P).eval z * u.eval 0 = (line P).eval z) :
    u.eval 0 * (top P).eval z + ((line P).eval z + (turn P).eval z*u.eval 0)*
      ((n:L)+1) = 0 := by
  have he : u.eval 0 = v.eval 0 := by
    have ht := congrArg (Polynomial.eval 0) hu
    apply sub_eq_zero.mp
    simpa using ht
  have hh := Polynomial.X_dvd_iff.mp (principal h hu hs ht)
  rw [Polynomial.coeff_zero_eq_eval_zero] at hh
  simp only [difference,ramp,leading,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,← he,
    hl,sub_self,mul_zero,zero_mul,add_zero] at hh
  apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 hy))
  linear_combination hh
theorem conflict (h : Ready P) (hu : u-v = Polynomial.X^(n+1)*d)
    (hs : Polynomial.X^(n+1+1) ∣ sample u z P)
    (ht : Polynomial.X^(n+1+1) ∣ sample v z P)
    (hy : u.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0)
    (hl : (top P).eval z * u.eval 0 = (line P).eval z)
    (ha : (line P).eval z + 3*(turn P).eval z * u.eval 0 = 0)
    (hn : (line P).eval z ≠ 0) (hp : 2*n+5 < K1.p) : False := by
  have he := obstruction h hu hs ht hy hd hl
  have hc : ((2*n+5:ℕ) : L) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp
  apply mul_ne_zero hc hn
  push_cast
  linear_combination 3*he - 3*hl - ((n:L)+1)*ha
end Flank
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisOrderCompare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
open Flank Germ Sheet
theorem strict_degree {u : Polynomial L} (hu : u.natDegree ≤ d₀)
    (hn : W.adjust u ≠ 0) (α : L) :
    Polynomial.rootMultiplicity α (W.adjust u) ≤ d₀ + (ht P-4*d₀) := by
  have hh := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd _ α) hn
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hh
  have hq := W.degQ
  have hd := W.degN
  exact hh.trans (Polynomial.natDegree_add_le_of_degree_le (by omega)
    (Polynomial.natDegree_mul_le.trans (by omega)))
theorem translate {u : Polynomial L} {α : L} {n : ℕ}
    (hd : (Polynomial.X - Polynomial.C α)^n ∣ u) :
    Polynomial.X^n ∣ Polynomial.taylor α u := by
  obtain ⟨v,rfl⟩ := hd
  rw [Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C]
  exact dvd_mul_right ..
theorem compare {A : Frame} {u v : Polynomial L} {n : ℕ}
    (hq : W.Q.eval A.α ≠ 0) (hn : W.adjust u ≠ 0)
    (hh : Polynomial.rootMultiplicity A.α (W.adjust u) = n)
    (hv : (Polynomial.X-Polynomial.C A.α)^(n+1) ∣ W.adjust v) :
    ∃ d : Polynomial L, delta A u z - delta A v z = Polynomial.X^n*d ∧ d.eval 0 ≠ 0 := by
  let T := Polynomial.X - Polynomial.C A.α
  have hu : T^n ∣ W.adjust u := (Polynomial.le_rootMultiplicity_iff hn).mp hh.ge
  have hm : W.adjust u - W.adjust v = W.Q * (u-v) := by
    unfold adjust
    ring
  have he : delta A u z - delta A v z = Polynomial.taylor A.α (u-v) := by
    rw [delta,delta,sub_sub_sub_cancel_right,map_sub]
  have hc : IsCoprime T W.Q := (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    fun hd => hq (Polynomial.dvd_iff_isRoot.mp hd)
  have hd := dvd_sub hu ((pow_dvd_pow _ (Nat.le_succ _)).trans hv)
  rw [hm] at hd
  obtain ⟨d,hd⟩ := translate (hc.pow_left.dvd_of_dvd_mul_left hd)
  refine ⟨d,he.trans hd,?_⟩
  intro hz
  have hj : Polynomial.X ∣ d := Polynomial.X_dvd_iff.mpr
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hz)
  have h₁ : T^(n+1) ∣ u-v := by
    apply remove_taylor
    rw [hd,pow_succ]
    exact mul_dvd_mul dvd_rfl hj
  have h₂ : T^(n+1) ∣ W.adjust u := by
    apply (dvd_sub_left hv).mp
    rw [hm]
    exact dvd_mul_of_dvd_right h₁ _
  have h₃ := (Polynomial.le_rootMultiplicity_iff hn).mpr h₂
  omega
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisUnique -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
open Flank Germ Sheet
theorem unique {A : Frame} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hx : ht P-4*d₀ ≤ 305835)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) (hf : W.flow = 0)
    {u : Polynomial L} (hd : u.natDegree ≤ d₀) (hs : sample u z P = 0)
    (hm : ¬ A.hit u z) (hn : (Flank.line (A.move P)).eval z ≠ 0) :
    W.adjust u = 0 := by
  obtain ⟨hc,hq⟩ := miss_contact W hu hv ht h hf hs hm hn
  have ha := overlap W hu hv ht h hc
  have hl := residual_root h hs hm
  by_contra he
  have hh : 1 ≤ Polynomial.rootMultiplicity A.α (W.adjust u) := by
    rw [Polynomial.le_rootMultiplicity_iff he,pow_one]
    exact Polynomial.dvd_iff_isRoot.mpr hc
  obtain ⟨n,hn'⟩ : ∃ n, Polynomial.rootMultiplicity A.α (W.adjust u) = n+1 :=
    ⟨Polynomial.rootMultiplicity A.α (W.adjust u)-1,by omega⟩
  obtain ⟨v,hv',ht'⟩ := W.lift_flow hq hu hv hf (n+1+1)
  obtain ⟨d,hδ,hd'⟩ := W.compare (A := A) hq he hn' hv'
  refine conflict h hδ ?_ ?_ ?_ hd' ?_ ?_ hn ?_
  · rw [moved,hs,map_zero]
    exact dvd_zero _
  · rw [moved]
    exact translate ht'
  · rw [delta_zero]
    exact sub_ne_zero.mpr hm
  · rw [delta_zero]
    exact hl
  · rw [delta_zero]
    exact ha
  · have hn'' := W.strict_degree hd he A.α
    change _ < 2130706433
    unfold d₀ at *
    omega
theorem same {A : Frame} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hx : ht P-4*d₀ ≤ 305835) (ht : xVar^4 ∣ A.shift P)
    (h : Ready (A.move P)) (hf : W.flow = 0)
    {u : Polynomial L} (hd : u.natDegree ≤ d₀) (hs : sample u z P = 0)
    (hm : ¬ A.hit u z) (hn : (Flank.line (A.move P)).eval z ≠ 0) :
    sample u z (tip P) = 0 := by
  rw [W.line hu hv,W.unique hu hv hx ht h hf hd hs hm hn,mul_zero]
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFrequent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem large (hg : GridData A f Γ) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 500*E ∧
      ∀ z ∈ Δ, sample 0 (label z) (crown P) ≠ 0 ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  let Q := crown P * tip P
  let Δ := Γ.filter fun z => ¬ sample (f z) (label z) Q = 0
  let Ω := Γ.filter fun z => sample (f z) (label z) Q = 0
  have hs : Ω ⊆ Γ := filter_subset ..
  have hsize : Ω.card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  have ht : tip P ≠ 0 := fun hz => crown_ne hb (by rw [crown,hz,map_zero])
  have h₀ : degreeOf 0 Q ≤ 2 := by
    refine (degreeOf_mul_le ..).trans ?_
    have hh := (degree0 _).trans (crown_fixed hu).le
    have h₁ := tip_exact hu hb
    omega
  have h₁ : degreeOf 1 Q = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le ..).trans ?_
    have hh := (degree1 _).trans (crown_fixed hu).le
    rw [tip_low hv]
    omega
  have h₂ : degreeOf 3 Q ≤ 2*E := by
    have hh := crown_seed P
    have hn : degreeOf 3 (tip P) ≤ E := (degreeOf_pderiv_le ..).trans
      ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans he))
    exact (degreeOf_mul_le ..).trans (by omega)
  have hc := hg.values hs (mul_ne_zero (crown_ne hb) ht) h₁ h₀ h₂
    (by decide) (by decide) (fun _ h => (mem_filter.mp h).2)
  refine ⟨Δ,filter_subset ..,by omega,?_⟩
  intro z hz
  have ha := (mem_filter.mp hz).2
  change sample (f z) (label z) (crown P * tip P) ≠ 0 at ha
  rw [map_mul,sample_fixed (crown_fixed hu) (f z) 0] at ha
  exact ⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
open Flank
theorem line_at {Δ : Finset K} (P : Panel) (hu : jdeg P ≤ 4)
    (he : degreeOf 3 P + 4 ≤ E) (hf : Solves f Δ P)
    (i : I) (h : Ready ((A i).move P))
    (hh : 2*E < (Δ.filter fun z => ¬(A i).hit (f z) (label z)).card) :
    ∃ z ∈ Δ, ¬(A i).hit (f z) (label z) ∧
      (Flank.line ((A i).move P)).eval (label z) ≠ 0 := by
  by_contra! hn
  have hd := ((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  have hl (Q : Polynomial L) (hne : Q ≠ 0) (hq : Q.natDegree ≤ degreeOf 3 ((A i).move P))
      (hz : ∀ z ∈ Δ, ¬(A i).hit (f z) (label z) → Q.eval (label z) = 0) : False := by
    refine hh.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hne
      label.injective.injOn ?_).trans (hq.trans (hd.trans (by omega))))
    intro z hz'
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hz'
    exact hz z h₀ h₁
  rcases h.nonempty with hc|hc
  · exact hl _ hc (Apex.face_degree ..) hn
  refine hl _ hc (Apex.face_degree ..) ?_
  intro z hz hm
  have hh := residual_root h (hf z hz) hm
  rw [hn z hz hm] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hm)
end Forced
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisActive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem active (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hf : Solves f Γ P)
    (ht : d₀+3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hc : 205367*1476+2052*min (Pressure.ht P-4*d₀) 270125 <
      cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
    (hx : cnt q 4 ≤ Pressure.ht P-4*d₀) (hm : Frequent A f Γ q E) :
    ∃ (z : K) (_ : z ∈ Γ) (W : Root P (label z)),
      W.I₀ ≠ 0 ∧ W.flow ≠ 0 ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  obtain ⟨Δ,hΔ,hsize,hlarge⟩ := large hg hu.le hv.le hb (show degreeOf 3 P ≤ E by omega) hE
  obtain ⟨i,h₄,hm⟩ := hm Δ hΔ hsize
  have hlim : Pressure.ht P-4*d₀ ≤ 305835 := by
    have ht₁ := cnt_le q 3
    have ht₂ := cnt_le q 4
    have ht₃ := cnt_le q 5
    unfold sites d₀ at *
    omega
  have hd := (pow_dvd_pow _ h₄).trans (hh.vanish i)
  have hr := Flank.ready hi hu.le hv hd
  obtain ⟨z,hz,hmiss,hline⟩ := line_at P hu.le he (fun z hz => hf z (hΔ hz)) i hr hm
  obtain ⟨hcrown,htip⟩ := hlarge z hz
  obtain ⟨W⟩ := obtain_root hcrown
  have hflow : W.flow ≠ 0 := fun h0 => htip (W.same hu.le hv.le hlim hd hr h0
    (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
  refine ⟨z,hΔ hz,W,?_,hflow,htip⟩
  intro h0
  have hn : sample 0 (label z) (erase P (negBias P)) ≠ 0 := by
    intro hn
    exact hflow (by rw [Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
  have hk : cnt q 5 ≤ cnt q 4 :=
    card_le_card fun i hil => mem_filter.mpr ⟨mem_univ _,
      (show 4 ≤ 5 by decide).trans (mem_filter.mp hil).2⟩
  exact hc.not_ge (bias_cut hk hx ht (W.bias_index hh hg.injective hu hv.le h0 hn))
theorem pressure (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hf : Solves f Γ P)
    (hq : ∀ i, q i ≤ 5)
    (ht : d₀+3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hc : 205367*1476+2052*min (Pressure.ht P-4*d₀) 270125 <
      cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
    (hl : 5902 ≤ cnt q 4) (hx : cnt q 4 ≤ Pressure.ht P-4*d₀)
    (hz : ∃ (z : L) (W : Root P z), W.I₀ ≠ 0) :
    Γ.card ≤ 342472*E ∨
      2*cnt q 3+cnt q 4+3*cnt q 5 ≤ 3*d₀+3*(Pressure.ht P-4*d₀) ∧
      3*cnt q 3+cnt q 4+4*cnt q 5 ≤ 4*d₀+5*(Pressure.ht P-4*d₀) ∧
      32000 < Pressure.ht P-4*d₀ ∧ Frequent A f Γ q E := by
  rcases price_or_frequent hg hh hi hu hv (show degreeOf 3 P ≤ E by omega) hE hq hf hl hx hz
    with hp|⟨ha,hm⟩
  · exact Or.inl hp
  obtain ⟨z,hz,W,hW,hf',_⟩ := active hg hh hi hu hv hb he hE hf ht hc hx hm
  have hs := W.flow_index hh hg.injective hu hv.le hf'
  have hk : cnt q 5 ≤ cnt q 4 :=
    card_le_card fun i hil => mem_filter.mpr ⟨mem_univ _,
      (show 4 ≤ 5 by decide).trans (mem_filter.mp hil).2⟩
  exact Or.inr ⟨ha,hs,flow_limit hk hx hc hs,hm⟩
end Forced
end Axis
end Pressure
end Quartz71
end
end

/- QuartzCongruence -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a : ℕ}
def mask (f : ℕ → Panel) : Panel →ₗ[L] Panel :=
  (MvPolynomial.basisMonomials (Fin 4) L).constr L (fun d => f (d 0) * monomial d 1)
theorem mask_one (f : ℕ → Panel) (d : Exp) :
    mask f (monomial d 1) = f (d 0)*monomial d 1 := by
  simpa only [mask,coe_basisMonomials] using
    (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
      (fun d => f (d 0) * monomial d 1) d
theorem mask_mono (f : ℕ → Panel) (d : Exp) (a : L) :
    mask f (monomial d a) = f (d 0)*monomial d a := by
  have he : monomial d a = a • (monomial d 1 : Panel) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,mask_one,mul_smul_comm]
theorem mask_sum (f : ℕ → Panel) (P : Panel) :
    mask f P = ∑ d ∈ P.support, f (d 0)*monomial d (P.coeff d) := by
  conv_lhs => rw [P.as_sum,map_sum]
  exact sum_congr rfl fun d _ => mask_mono ..
theorem mask_mul_mono (f : ℕ → Panel) (hd : d 0 = 0) (a : L) (P : Panel) :
    mask f (monomial d a * P) = monomial d a * mask f P := by
  rw [P.as_sum,mul_sum,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [monomial_mul_monomial,mask_mono,mask_mono,Finsupp.add_apply,hd,zero_add,mul_left_comm,monomial_mul_monomial]
theorem mask_mul (f : ℕ → Panel) (h : degreeOf 0 G = 0) (P : Panel) :
    mask f (G*P) = G*mask f P := by
  rw [G.as_sum,sum_mul,map_sum,sum_mul]
  exact sum_congr rfl fun d hd => mask_mul_mono f
    (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)) _ _
def changeU (U : Panel) : Panel →ₐ[L] Panel := bind₁ ![U,vVar,xVar,zVar]
theorem change_mono (U : Panel) (d : Exp) (a : L) :
    changeU U (monomial d a) = MvPolynomial.C a *
      (U^(d 0) * vVar^(d 1) * xVar^(d 2) * zVar^(d 3)) := by
  exact subst_monomial ![U,vVar,xVar,zVar] d a
theorem change_fixed (U : Panel) (h : degreeOf 0 P = 0) : changeU U P = P := by
  rw [P.as_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)
  rw [change_mono,monomial4,h₀]
  ring
theorem change_back (h : degreeOf 0 R = 0) (P : Panel) :
    changeU (uVar-R) (changeU (uVar+R) P) = P := by
  have hu : changeU (uVar-R) uVar = uVar-R := bind₁_X_right ..
  have hv : changeU (uVar-R) vVar = vVar := bind₁_X_right ..
  have hx : changeU (uVar-R) xVar = xVar := bind₁_X_right ..
  have hz : changeU (uVar-R) zVar = zVar := bind₁_X_right ..
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [change_mono,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    map_add,change_fixed _ h,hu,hv,hx,hz,sub_add_cancel,monomial4]
  have hc : changeU (uVar-R) (MvPolynomial.C (P.coeff d)) =
        MvPolynomial.C (P.coeff d) := bind₁_C_right ..
  rw [hc]
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruencePad -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a : ℕ}
def pad (F : Panel) (k : ℕ) := mask (fun i => F^(k-i))
def inflate (F : Panel) := changeU (F*uVar)
theorem inflate_mono (F : Panel) (d : Exp) (a : L) :
    inflate F (monomial d a) = F^(d 0)*monomial d a := by
  rw [inflate,change_mono,monomial4,mul_pow]
  ring
theorem pad_mono (F : Panel) (k : ℕ) (d : Exp) (a : L) :
    pad F k (monomial d a) = F^(k-d 0)*monomial d a := mask_mono ..
theorem degree_free (h : degreeOf 0 F = 0) (n : ℕ) : degreeOf 0 (F^n) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by rw [h,mul_zero]))
theorem inflate_pad (h : degreeOf 0 F = 0) (hp : degreeOf 0 P ≤ k) :
    inflate F (pad F k P) = F^k * P := by
  rw [P.as_sum,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have ha := degreeOf_le_iff.mp hp d hd
  rw [pad_mono,map_mul,inflate_mono,← mul_assoc,inflate,change_fixed _ (degree_free h _),
    ← pow_add,Nat.sub_add_cancel ha]
theorem pad_inflate (h : degreeOf 0 F = 0) (hp : degreeOf 0 P ≤ k) :
    pad F k (inflate F P) = F^k * P := by
  rw [P.as_sum,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have ha := degreeOf_le_iff.mp hp d hd
  rw [inflate_mono,pad,mask_mul _ (degree_free h _),mask_mono,
    ← mul_assoc,← pow_add,Nat.add_sub_of_le ha]
theorem inflate_ne (h : degreeOf 0 F = 0) (hf : F ≠ 0) (hp : P ≠ 0) :
    inflate F P ≠ 0 := by
  intro he
  have hh := pad_inflate h (P := P) le_rfl
  rw [he,map_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem pad_ne (h : degreeOf 0 F = 0) (hf : F ≠ 0) (hp : P ≠ 0)
    (hk : degreeOf 0 P ≤ k) : pad F k P ≠ 0 := by
  intro he
  have hh := inflate_pad h hk
  rw [he,map_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem monomial_degree (i : Fin 4) (d : Exp) (a : L) : degreeOf i (monomial d a) ≤ d i := by
  refine degreeOf_le_iff.mpr fun e he => ?_
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  · rw [mem_singleton.mp he]
theorem degree_pad (h : degreeOf i F = 0) (P : Panel) (k : ℕ) :
    degreeOf i (pad F k P) ≤ degreeOf i P := by
  rw [pad,mask_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
  intro d hd
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
    (monomial_degree ..) |>.trans ?_)
  rw [h,mul_zero,zero_add]
  exact le_degreeOf_of_mem_support i hd
theorem degree_change (hr : degreeOf i R = 0) (P : Panel) :
    degreeOf i (changeU (uVar+R) P) ≤ degreeOf i P := by
  rw [← weightedTotalDegree_piSingle,← weightedTotalDegree_piSingle]
  apply wt_subst
  intro d hd
  have hu : weightedTotalDegree (Pi.single i 1) (uVar+R) ≤
      (Pi.single i 1 : Fin 4 → ℕ) 0 := by
    refine (wt_add ..).trans ?_
    rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,hr,max_eq_left (Nat.zero_le _),
      ← weightedTotalDegree_piSingle,wt_var]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ hu)
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
  rw [← exp_weight]
  exact Finset.le_sup hd
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceCatch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a : ℕ}
def transform (B R : Panel) (k : ℕ) : Panel →ₗ[L] Panel :=
  (changeU (uVar+R)).toLinearMap.comp (pad B k)
theorem degree_transform (hb : degreeOf i B = 0) (hr : degreeOf i R = 0)
    (k : ℕ) (P : Panel) : degreeOf i (transform B R k P) ≤ degreeOf i P :=
  (degree_change hr _).trans (degree_pad hb P k)
theorem catch_common {J : Panel} (hf : F ≠ 0) (h₀ : degreeOf 0 F = 0)
    (hb : degreeOf 0 B = 0) (hr : degreeOf 0 R = 0)
    (hu : degreeOf 0 P ≤ k)
    (hc : IsRelPrime F B) (hp : IsRelPrime F P) (hj : J ∣ F^n)
    (hd : J ∣ inflate F (transform B R k P)) :
    J ∣ F^k := by
  have hj' : degreeOf 0 J = 0 := Nat.eq_zero_of_le_zero ((deg_dvd 0 hj
    (pow_ne_zero n hf)).trans (degree_free h₀ n).le)
  have hh : J ∣ F^k * transform B R k P := by
    rw [← pad_inflate h₀ ((degree_transform hb hr k P).trans hu)]
    obtain ⟨Q,hQ⟩ := hd
    rw [hQ,pad,mask_mul _ hj']
    exact dvd_mul_right ..
  have ht := map_dvd (changeU (uVar-R)) hh
  change changeU (uVar-R) J ∣ changeU (uVar-R)
    (F^k*changeU (uVar+R) (pad B k P)) at ht
  rw [change_fixed _ hj',map_mul,map_pow,change_fixed _ h₀,change_back hr] at ht
  have ha := map_dvd (inflate B) ht
  rw [map_mul,map_pow,inflate_pad hb hu] at ha
  unfold inflate at ha
  rw [change_fixed _ hj',change_fixed _ h₀] at ha
  have he : IsRelPrime (F^n) (B^k * P) := (hc.pow_right.mul_right hp).pow_left
  exact (he.of_dvd_left hj).dvd_of_dvd_mul_right ha
theorem catch_product (hf : F ≠ 0) (h₀ : degreeOf 0 F = 0)
    (hb : degreeOf 0 B = 0) (hr : degreeOf 0 R = 0) (hu : degreeOf 0 P ≤ k)
    (hc : IsRelPrime F B) (hp : IsRelPrime F P) (hk : k ≤ n)
    (hd : F^n ∣ inflate F (transform B R k P * Q)) :
    F^(n-k) ∣ inflate F Q := by
  rw [map_mul] at hd
  obtain ⟨J,M,hj,hm,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hh : J ∣ F^n := by rw [he]; exact dvd_mul_right ..
  have hd' := mul_dvd_mul (catch_common hf h₀ hb hr hu hc hp hh hj) hm
  apply (mul_dvd_mul_iff_left (pow_ne_zero k hf)).mp
  rw [← pow_add,Nat.add_sub_of_le hk,he]
  exact hd'
theorem prime_slope (hi : Irreducible P) (hv : degreeOf 1 P = 1)
    (hf : F ≠ 0) (hl : degreeOf 1 F = 0) : IsRelPrime F P := by
  apply IsRelPrime.symm
  apply hi.isRelPrime_iff_not_dvd.mpr
  intro hd
  have hdeg := deg_dvd 1 hd hf
  omega
end Congruence
end Pressure
end Quartz71
end
end
end Twice
