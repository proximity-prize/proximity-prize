-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky073
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedChoose -/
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
open Sheet
namespace Shared
open Forced
variable {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem prelarge (hg : GridData A f Γ) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 100*E ∧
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
theorem keep (D : Standard P) (hg : GridData A f Γ)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) (hx : ht P-4*d₀ ≤ 305835) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 500*E ∧
      ∀ z ∈ Δ, D.regular z ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  obtain ⟨Λ,hΛ,hs,hg'⟩ := prelarge hg hu hv hb he hE
  let Δ := Λ.filter fun z => IsRelPrime D.Q (D.N (label z))
  have ht : Δ.card+(Λ.filter fun z => ¬IsRelPrime D.Q (D.N (label z))).card = Λ.card :=
    card_filter_add_card_filter_not _
  have he' := (D.thin Λ).trans D.degQ
  refine ⟨Δ,Subset.trans (filter_subset ..) hΛ,by omega,?_⟩
  intro z hz
  obtain ⟨hz,hd⟩ := mem_filter.mp hz
  exact ⟨⟨hd,(hg' z hz).1⟩,(hg' z hz).2⟩
theorem chosen (D : Standard P) (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hf : Solves f Γ P)
    (ht : d₀+3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hc : 205367*1476+2052*min (Pressure.ht P-4*d₀) 270125 <
      cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
    (hx : cnt q 4 ≤ Pressure.ht P-4*d₀) (hm : Frequent A f Γ q E) :
    ∃ (z : K) (_ : z ∈ Γ) (W : Root P (label z)),
      W.Q = D.Q ∧ W.N = D.N (label z) ∧ W.I₀ ≠ 0 ∧ W.flow ≠ 0 ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  have hlim : Pressure.ht P-4*d₀ ≤ 305835 := by
    have ht₁ := cnt_le q 3
    have ht₂ := cnt_le q 4
    have ht₃ := cnt_le q 5
    unfold sites d₀ at *
    omega
  obtain ⟨Δ,hΔ,hsize,hlarge⟩ := keep D hg hu.le hv.le hb
    (by omega : degreeOf 3 P ≤ E) hE hlim
  obtain ⟨i,h₄,hm⟩ := hm Δ hΔ hsize
  have hd := (pow_dvd_pow _ h₄).trans (hh.vanish i)
  have hr := Flank.ready hi hu.le hv hd
  obtain ⟨z,hz,hmiss,hline⟩ := line_at P hu.le he (fun z hz => hf z (hΔ hz)) i hr hm
  obtain ⟨hcrown,htip⟩ := hlarge z hz
  obtain ⟨W,hQ,hN⟩ := D.get_root hcrown
  have hflow : W.flow ≠ 0 := fun h0 => htip (W.same hu.le hv.le hlim hd hr h0
    (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
  refine ⟨z,hΔ hz,W,hQ,hN,?_,hflow,htip⟩
  intro h0
  have hn : sample 0 (label z) (erase P (negBias P)) ≠ 0 := by
    intro hn
    exact hflow (by rw [Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
  have hk : cnt q 5 ≤ cnt q 4 :=
    card_le_card fun i hil => mem_filter.mpr ⟨mem_univ _,
      (show 4 ≤ 5 by decide).trans (mem_filter.mp hil).2⟩
  exact hc.not_ge (bias_cut hk hx ht (W.bias_index hh hg.injective hu hv.le h0 hn))
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedFinish -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
def EqualMoments (h : Input r g t B V F a w) (P : Panel) : Prop :=
  ∀ {z y : K} (hz : z ∈ t) (hy : y ∈ t) (hw : wedge B V F w P z y = 0)
    (U : Root P (label z)) (T : Root P (label y)) (hs : T.Q = U.Q),
      (Link.join h hs hw).form 0 0 = 0
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedTangent -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
def tangent (u v : Poly) :=
  J.b*(J.f^2*J.Y₀.R*(2*sample u (label z) (mixed P)) -
    J.g^2*J.W.R*(2*sample v (label y) (mixed P))) -
  J.drift u v*((J.W.R*J.up u)*J.Y₀.R + (J.Y₀.R*J.down v)*J.W.R)
def central (W : Root P (label z)) :=
  2*W.Q*sample 0 (label z) (mixed P) - W.R*W.N^2
theorem central_eq (W : Root P (label z)) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P ≤ 1) (u : Poly) :
    central W = 2*W.Q*sample u (label z) (mixed P) - W.R*(W.adjust u)^2 := by
  unfold central Root.adjust
  linear_combination -W.Q*(W.mixed_eq hu hv u)
def other := J.b*(J.f^2*J.Y₀.R*(central J.W) - J.g^2*J.W.R*(central J.Y₀))
theorem other_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.W.Q * J.tangent u v = J.other := by
  unfold other tangent
  rw [central_eq J.W hu hv u,central_eq J.Y₀ hu hv v,J.same]
  have he := J.agree u v
  have h := congrArg (fun t => J.W.R*J.Y₀.R*(J.up u + J.down v)*t) he
  dsimp only [up,down] at h ⊢
  linear_combination h
theorem tangent_at (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.tangent 0 0 = J.tangent u v := by
  apply mul_left_cancel₀ J.W.q_ne
  rw [J.other_eq hu hv,J.other_eq hu hv]
def initial (u v : Poly) :=
  6*J.b*(J.f^3*J.Y₀.R*sample u (label z) (slope P) -
    J.g^3*J.W.R*sample v (label y) (slope P)) -
  6*J.drift u v*J.g^2*J.W.R*sample v (label y) (mixed P)
theorem expanded (u v : Poly) :
    J.b*(J.form u v + 3*J.up u*J.tangent u v) =
      J.W.Q*(J.b*J.initial u v -
        J.drift u v^2*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v)) := by
  unfold form tangent blend initial
  rw [J.same]
  linear_combination (-6*J.b*J.g^2*J.W.R*sample v (label y) (mixed P) -
    J.drift u v*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v))*(J.agree u v)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedDen -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
structure Balance where
  Z₀ : Poly
  T : Poly
  divisor : J.b*Z₀ = J.W.R*J.Y₀.R
  first : J.W.Q*T = 3*J.f*J.tangent 0 0
  second : ∀ u v, J.W.adjust u*T =
    J.initial u v - J.drift u v^2*Z₀*(J.up u+2*J.down v)
theorem balance (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h : J.form 0 0 = 0) (hd : J.b ∣ J.W.R*J.Y₀.R) :
    Nonempty J.Balance := by
  obtain ⟨Z₀,hz⟩ := hd
  have hc (u v : Poly) : J.W.adjust u*(3*J.f*J.tangent 0 0) =
      J.W.Q*(J.initial u v - J.drift u v^2*Z₀*(J.up u+2*J.down v)) := by
    apply mul_left_cancel₀ J.bn
    have hv' := J.expanded u v
    rw [← J.offset hu hv,← J.tangent_at hu hv,h,hz] at hv'
    unfold up at *
    linear_combination hv'
  have hd : J.W.Q ∣ 3*J.f*J.tangent 0 0 := by
    have he := hc 0 0
    rw [Root.adjust,mul_zero,add_zero] at he
    exact (isRelPrime_iff_isCoprime.mp J.W.primitive).dvd_of_dvd_mul_left
      (he.symm ▸ dvd_mul_right _ _)
  obtain ⟨T,ht⟩ := hd
  refine ⟨⟨Z₀,T,hz.symm,ht.symm,?_⟩⟩
  intro u v
  apply mul_left_cancel₀ J.W.q_ne
  rw [mul_left_comm,← ht,hc]
theorem three_ne : (3 : Poly) ≠ 0 := by
  have hs : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  rw [← show Polynomial.C (3 : L) = 3 from map_ofNat _ _]
  exact Polynomial.C_ne_zero.mpr hs
theorem Balance.nonzero {J : Link P z y} (K₀ : J.Balance)
    (hf : J.f ≠ 0) (ht : J.tangent 0 0 ≠ 0) : K₀.T ≠ 0 := by
  have hh := mul_ne_zero (mul_ne_zero three_ne hf) ht
  rw [← K₀.first] at hh
  exact right_ne_zero_of_mul hh
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedRadius -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
def radius (W : Root P (label z)) := max W.Q.natDegree (W.N.natDegree-d₀)
theorem radius_le (W : Root P (label z)) :
    W.R.natDegree + radius W ≤ ht P-4*d₀ := by
  have h₁ := W.degQ
  have h₂ := W.degN
  unfold radius
  omega
theorem radius_eq (W : Root P (label z)) :
    W.N.natDegree ≤ d₀ + radius W ∧ W.Q.natDegree ≤ radius W := by
  unfold radius
  omega
theorem radius_right (h : J.Size a b) (hf : J.f ≠ 0) (he : J.f.natDegree = a) :
    J.Y₀.R.natDegree + radius J.W ≤ ht P-4*d₀ := by
  have h₁ := J.Y₀.degQ
  rw [J.same] at h₁
  unfold radius
  by_cases hn : J.W.N = 0
  · rw [hn,Polynomial.natDegree_zero]
    omega
  have h₂ := (terms h).2.2.1
  rw [J.up_zero,Polynomial.natDegree_mul J.Y₀.r_ne (mul_ne_zero hf hn),
    Polynomial.natDegree_mul hf hn,he] at h₂
  omega
theorem tangent_deg (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hs : J.Y₀.R.natDegree + u ≤ ht P-4*d₀)
    (hr : J.W.R.natDegree + u ≤ ht P-4*d₀) :
    (J.tangent 0 0).natDegree ≤ 2*d₀+2*(ht P-4*d₀)+2*a+b-u := by
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hu : J.W.R.natDegree ≤ ht P-4*d₀-u := by omega
  have hv : J.Y₀.R.natDegree ≤ ht P-4*d₀-u := by omega
  obtain ⟨h₁,h₃,_,_⟩ := terms h
  unfold tangent
  rw [J.drift_zero]
  apply deg_both
  · exact (deg_mul h.base.le (deg_both
      (deg_mul (deg_mul (deg_pow h.up 2) hv) (deg_mul h₂ (coeff_mixed hh (label z))))
      (deg_mul (deg_mul (deg_pow h.down 2) hu) (deg_mul h₂ (coeff_mixed hh (label y)))))).trans
        (by omega)
  · exact (deg_mul h.bias (deg_more (deg_mul h₁ hv) (deg_mul h₃ hu))).trans (by omega)
theorem initial_deg (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hs : J.Y₀.R.natDegree + u ≤ ht P-4*d₀)
    (hr : J.W.R.natDegree + u ≤ ht P-4*d₀) :
    (J.initial 0 0).natDegree ≤ 3*d₀+2*(ht P-4*d₀)+3*a+b-u := by
  have h₆ : (6 : Poly).natDegree ≤ 0 := by simp
  have hu : J.W.R.natDegree ≤ ht P-4*d₀-u := by omega
  have hv : J.Y₀.R.natDegree ≤ ht P-4*d₀-u := by omega
  unfold initial
  rw [J.drift_zero]
  apply deg_both
  · exact (deg_mul (deg_mul h₆ h.base.le) (deg_both
      (deg_mul (deg_mul (deg_pow h.up 3) hv) (coeff_slope hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 3) hu) (coeff_slope hh (label y))))).trans
        (by omega)
  · exact (deg_mul (deg_mul (deg_mul (deg_mul h₆ h.bias) (deg_pow h.down 2)) hu)
      (coeff_mixed hh (label y))).trans (by omega)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedBound -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
theorem Balance.alt (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hs : J.Y₀.R.natDegree + u ≤ ht P-4*d₀)
    (hr : J.W.R.natDegree + u ≤ ht P-4*d₀) :
    (J.W.N*C₀.T).natDegree ≤ 3*d₀+2*(ht P-4*d₀)+3*a+b-u := by
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hu : J.W.R.natDegree ≤ ht P-4*d₀-u := by omega
  have hv : J.Y₀.R.natDegree ≤ ht P-4*d₀-u := by omega
  obtain ⟨h₁,h₃,_,_⟩ := terms h
  have he := C₀.second 0 0
  rw [Root.adjust,mul_zero,add_zero,J.drift_zero,mul_assoc] at he
  rw [he]
  apply deg_both (initial_deg h hh hs hr)
  by_cases hz : C₀.Z₀*(J.up 0+2*J.down 0) = 0
  · rw [hz,mul_zero,Polynomial.natDegree_zero]
    omega
  have hd : (J.b*(C₀.Z₀*(J.up 0+2*J.down 0))).natDegree ≤
      (a+(d₀+(ht P-4*d₀)))+(ht P-4*d₀-u) := by
    rw [← mul_assoc,C₀.divisor,
      show (J.W.R*J.Y₀.R)*(J.up 0+2*J.down 0) =
        (J.W.R*J.up 0)*J.Y₀.R + 2*((J.Y₀.R*J.down 0)*J.W.R) by ring]
    exact deg_more (deg_mul h₁ hv) ((deg_mul h₂ (deg_mul h₃ hu)).trans (by omega))
  rw [Polynomial.natDegree_mul J.bn hz,h.base] at hd
  exact (deg_mul (deg_pow h.bias 2) (le_refl _)).trans (by unfold d₀ at *; omega)
theorem Balance.bound (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hf : J.f ≠ 0) (he : J.f.natDegree = a) (hT : C₀.T ≠ 0) :
    C₀.T.natDegree + 2*radius J.W ≤ 2*d₀+2*(ht P-4*d₀)+3*a+b := by
  have hs := radius_right h hf he
  have hr := radius_le J.W
  have h₃ : (3 : Poly).natDegree ≤ 0 := by simp
  have h₁ := deg_mul (deg_mul h₃ h.up) (tangent_deg h hh hs hr)
  rw [← C₀.first,Polynomial.natDegree_mul J.W.q_ne hT] at h₁
  have h₂ := C₀.alt h hh hs hr
  unfold radius at *
  by_cases hn : J.W.N = 0
  · rw [hn,Polynomial.natDegree_zero] at *
    omega
  rw [Polynomial.natDegree_mul hn hT] at h₂
  omega
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedBias -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable (W : Root P (label z))
def cleared (Q : Panel) : Poly :=
  ∑ d ∈ Q.support, Polynomial.C (Q.coeff d)*(-W.N)^(d 0)*Polynomial.X^(d 2)*
    Polynomial.C (label z)^(d 3)*W.Q^(4-d 0)
theorem clear_factor {Q : Panel}
    (h₀ : degreeOf 0 Q ≤ 4) (h₁ : degreeOf 1 Q = 0) :
    sample 0 (label z) (erase P Q) = W.R^4*cleared W Q := by
  unfold erase Map2.lift cleared
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := degreeOf_le_iff.mp h₀ _ hd
  have hz := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
  have hh : sample 0 (label z) (stem P) = W.R*(-W.N) := by
    rw [stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
    rfl
  rw [erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,← W.lead,
    mul_pow,mul_pow,show W.R^4=W.R^(d 0)*W.R^(4-d 0) by rw [← pow_add,Nat.add_sub_of_le hx]]
  simp only [sample,insert_C,insert_X,insert_Z]
  ring
theorem clear_degree {Q : Panel}
    (h₀ : degreeOf 0 Q ≤ 4) (h₁ : degreeOf 1 Q = 0) :
    (cleared W Q).natDegree ≤ ht Q + 4*radius W := by
  unfold cleared
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hx := degreeOf_le_iff.mp h₀ _ hd
  have hz := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
  have he := height_index hd
  rw [grade,hz,add_zero] at he
  have hN := (radius_eq W).1
  have hQ := (radius_eq W).2
  have hn : (-W.N).natDegree ≤ d₀+radius W := by rwa [Polynomial.natDegree_neg]
  have h := deg_mul (deg_mul (deg_mul
    ((Polynomial.natDegree_C_mul_le (Q.coeff d) _).trans (deg_pow hn (d 0)))
    (Polynomial.natDegree_X_pow (R := L) (d 2)).le)
    (deg_pow (Polynomial.natDegree_C (label z)).le (d 3))) (deg_pow hQ (4-d 0))
  refine h.trans ?_
  rw [Nat.mul_add,Nat.mul_zero,add_zero,Nat.mul_comm (d 0) d₀]
  have hi : d 0 * radius W + (4-d 0)*radius W = 4*radius W := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hx]
  omega
def force := W.I₀ * W.velocity - 6 * cleared W (negBias P)
theorem force_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) :
    W.flow = W.R^4 * force W := by
  rw [Root.flow,clear_factor W ((bias_degree (by decide) P).trans ((degree0 _).trans hu))
    (bias_low hv),force]
  ring
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedForce -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable (W : Root P (label z))
theorem force_degree (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) :
    (force W).natDegree ≤ 4*d₀+(ht P-4*d₀)+4*radius W := by
  have h₆ : (6 : Poly).natDegree ≤ 0 := by simp
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hN := (radius_eq W).1
  have hQ := (radius_eq W).2
  have hR := radius_le W
  have hh := quartic_ht hu
  have hI : W.I₀.natDegree ≤ 3*d₀+(ht P-4*d₀)+2*radius W := by
    unfold Root.I₀
    apply deg_more
    · exact deg_both
        ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label z))).trans (by omega))
        ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label z))).trans (by omega))
    · exact (deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
  have hV : W.velocity.natDegree ≤ d₀+2*radius W := by
    unfold Root.velocity
    apply deg_both
    · exact (deg_mul hN ((Polynomial.natDegree_derivative_le W.Q).trans
        ((Nat.sub_le ..).trans hQ))).trans (by omega)
    · exact (deg_mul hQ ((Polynomial.natDegree_derivative_le W.N).trans
        ((Nat.sub_le ..).trans hN))).trans (by omega)
  have hb := clear_degree W ((bias_degree (by decide) P).trans ((degree0 _).trans hu.le)) (bias_low hv)
  have hx := neg_weight P (by omega)
  exact deg_both ((deg_mul hI hV).trans (by omega)) ((deg_mul h₆ hb).trans (by omega))
theorem fourth_order {f : Poly} (hf : f ≠ 0) (s : L) :
    (f^4).rootMultiplicity s = 4 * f.rootMultiplicity s := by
  rw [show f^4=(f*f)*(f*f) by ring]
  have hh := mul_ne_zero hf hf
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hh hh),
    Polynomial.rootMultiplicity_mul hh]
  omega
theorem force_good (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    {A : Frame} {n : ℕ} (hg : W.Good A) (ht : xVar^n ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ force W := by
  by_cases hn : force W = 0
  · rw [hn]; exact dvd_zero _
  have hd := W.flow_good A hu hv hg ht (Polynomial.pow_rootMultiplicity_dvd W.R A.α)
  have hs := mul_ne_zero (pow_ne_zero 4 W.r_ne) hn
  rw [force_eq W hu hv,← Polynomial.le_rootMultiplicity_iff hs,
    Polynomial.rootMultiplicity_mul hs,fourth_order W.r_ne] at hd
  rw [← Polynomial.le_rootMultiplicity_iff hn]
  omega
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedOrder -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
variable {A : Frame} {n s r m : ℕ}
theorem Balance.good (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hg : J.W.Good A)
    (hq : xVar^(n+1+1) ∣ A.shift P) (ht : xVar^s ∣ A.shift (tip P))
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R) (hs : s ≤ r+1)
    (hm : m ≤ r+n) (hm' : m ≤ 1+(s+r)) :
    knot A^m ∣ C₀.T := by
  obtain ⟨h₁,h₂,_,_⟩ := local_terms hat hb hu hv ht hr hr' hs
  have h₆ (z : K) : knot A^n ∣ sample (near A z) (label z) (mixed P) :=
    A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
  have hc : IsCoprime (knot A) J.W.Q :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun hd => J.W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp hd))
  apply hc.pow_left.dvd_of_dvd_mul_left
  rw [C₀.first,J.tangent_at hu hv (near A z) (near A y),tangent]
  apply dvd_mul_of_dvd_right
  apply dvd_sub
  · refine (pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
    · exact product (dvd_mul_of_dvd_right hr' _) (dvd_mul_of_dvd_right (h₆ z) _)
    · exact product (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (h₆ y) _)
  · exact (pow_dvd_pow _ hm').trans (product (by rw [pow_one]; exact hat)
      (dvd_add (product h₁ hr') (product h₂ hr)))
theorem back (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hf : IsCoprime (knot A) J.f) (hg : ¬J.W.Good A) : ¬J.Y₀.Good A := by
  intro hy
  have hs : knot A ∣ J.down (near A y) :=
    dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hy) _
  have ht : knot A ∣ J.up (near A z)-J.down (near A y) := by
    apply hb.dvd_of_dvd_mul_left
    rw [J.agree]
    exact dvd_mul_of_dvd_right hat _
  exact hg (Polynomial.dvd_iff_isRoot.mp (hf.dvd_of_dvd_mul_left ((dvd_sub_left hs).mp ht)))
theorem Balance.bad (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hv : degreeOf 1 P ≤ 1) (hg : ¬J.W.Good A)
    (hq : xVar^(n+1+1) ∣ A.shift P)
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R)
    (hm : m ≤ r+(n+1)) (hm' : m ≤ 2+(r+r)) :
    knot A^m ∣ C₀.T := by
  have h₅ (z : K) : knot A^(n+1) ∣ sample (near A z) (label z) (slope P) :=
    A.contact_at Polynomial.eval_C (Root.slope_contact A hq)
  have h₆ (z : K) : knot A^n ∣ sample (near A z) (label z) (mixed P) :=
    A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
  have hc : IsCoprime (knot A) (J.W.adjust (near A z)) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun hd => hg (Polynomial.dvd_iff_isRoot.mp hd))
  have hZ : knot A^(r+r) ∣ C₀.Z₀ := by
    apply hb.pow_left.dvd_of_dvd_mul_left
    rw [C₀.divisor]
    exact product hr hr'
  apply hc.pow_left.dvd_of_dvd_mul_left
  rw [C₀.second _ (near A y),initial]
  apply dvd_sub
  · refine (pow_dvd_pow _ hm).trans (dvd_sub ?_ ?_)
    · exact dvd_mul_of_dvd_right (dvd_sub
        (product (dvd_mul_of_dvd_right hr' _) (h₅ z))
        (product (dvd_mul_of_dvd_right hr _) (h₅ y))) _
    · rw [show r+(n+1) = 1+r+n by omega]
      have hd : knot A ^ 1 ∣ 6*J.drift (near A z) (near A y)*J.g^2 := by
        rw [pow_one]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hat _) _
      exact product (product hd hr) (h₆ y)
  · exact (pow_dvd_pow _ hm').trans
      (dvd_mul_of_dvd_left (product (pow_dvd_pow_of_dvd hat 2) hZ) _)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedJoint -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
variable {A : Frame} {n s r m : ℕ}
def Balance.joint := C₀.T^2*force J.W
theorem Balance.joint_bound (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hf : IsCoprime (knot A) J.f)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^(n+1+1) ∣ A.shift P) (ht : xVar^s ∣ A.shift (tip P))
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R)
    (hs : s ≤ r+1) (hn : n ≤ 1+s)
    (hm : m ≤ (r+n)*2 + (n+1+1)) (hm' : m ≤ (s+(n+1))*2) :
    knot A^m ∣ C₀.joint := by
  by_cases hg : J.W.Good A
  · have hd := C₀.good hat hb hu hv hg hq ht hr hr' hs le_rfl (by omega : r+n ≤ 1+(s+r))
    exact (pow_dvd_pow _ hm).trans (product
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _) (force_good J.W hu hv hg hq))
  · have hy := back hat hb hf hg
    have hd := C₀.bad hat hb hv hg hq (J.W.irregular A hu hv ht hg) (J.Y₀.irregular A hu hv ht hy)
      le_rfl (by omega : s+(n+1) ≤ 2+(s+s))
    refine (pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_left ?_ _)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd _
def mass (n : ℕ) := (if 2 ≤ n then 2 else 0)+(if 3 ≤ n then 3 else 0)+
    (if 4 ≤ n then 3 else 0)+(if 5 ≤ n then 4 else 0)
theorem mass_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, mass (q i) = 2*(univ.filter fun i => 2 ≤ q i).card +
      3*(univ.filter fun i => 3 ≤ q i).card + 3*(univ.filter fun i => 4 ≤ q i).card +
      4*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [mass,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    mul_comm 2,mul_comm 3,mul_comm 4]
theorem Balance.joint_point (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hf : IsCoprime (knot A) J.f) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^n ∣ A.shift P) : knot A^mass n ∣ C₀.joint := by
  have h₀ (h₄ : 4 ≤ n) := (pow_dvd_pow _ h₄).trans hq
  have h₁ (h₄ : 4 ≤ n) : knot A^1 ∣ J.W.R := by
    rw [pow_one]; exact J.W.trace₄ A hu hv (h₀ h₄)
  have h₂ (h₄ : 4 ≤ n) : knot A^1 ∣ J.Y₀.R := by
    rw [pow_one]; exact J.Y₀.trace₄ A hu hv (h₀ h₄)
  by_cases h₅ : 5 ≤ n
  · have he : mass n = 12 := by unfold mass; split_ifs <;> omega
    have ht := (pow_dvd_pow _ h₅).trans hq
    rw [he]
    exact C₀.joint_bound (n := 3) hat hb hf hu hv ht (A.tip_dvd₅ hv ht)
      (h₁ (by omega)) (h₂ (by omega)) (by decide) (by decide) (by decide) (by decide)
  by_cases h₄ : 4 ≤ n
  · have he : mass n = 8 := by unfold mass; split_ifs <;> omega
    rw [he]
    exact C₀.joint_bound (n := 2) hat hb hf hu hv (h₀ h₄)
      (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (h₀ h₄)))
      (h₁ h₄) (h₂ h₄) (by decide) (by decide) (by decide) (by decide)
  have h₃ (d : Poly) : knot A^0 ∣ d := by rw [pow_zero]; exact one_dvd _
  by_cases h₃' : 3 ≤ n
  · have he : mass n = 5 := by unfold mass; split_ifs <;> omega
    have ht := (pow_dvd_pow _ h₃').trans hq
    rw [he]
    exact C₀.joint_bound (n := 1) hat hb hf hu hv ht
      (A.tip_dvd₃ hv ht) (h₃ _) (h₃ _) (by decide) (by decide) (by decide) (by decide)
  by_cases h₂' : 2 ≤ n
  · have he : mass n = 2 := by unfold mass; split_ifs <;> omega
    rw [he]
    exact C₀.joint_bound (n := 0) (s := 0) hat hb hf hu hv ((pow_dvd_pow _ h₂').trans hq)
      (by rw [pow_zero]; exact one_dvd _) (h₃ _) (h₃ _)
      (by decide) (by decide) (by decide) (by decide)
  · have he : mass n = 0 := by unfold mass; split_ifs <;> omega
    rw [he]
    exact h₃ _
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedLimit -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
include C₀ in
theorem Balance.limit {A : I → Frame} {q : I → ℕ} (hh : Exact A P q)
    (ha : Function.Injective fun i => (A i).α) (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (h : J.Size a b) (hat : ∀ i, J.At (A i)) (hb : ∀ i, IsCoprime (knot (A i)) J.b)
    (hf : ∀ i, IsCoprime (knot (A i)) J.f) (hfn : J.f ≠ 0) (he : J.f.natDegree = a)
    (hn : J.tangent 0 0 ≠ 0) (hw : J.W.flow ≠ 0) :
    2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤ 8*d₀+5*(ht P-4*d₀)+6*a+2*b := by
  have hT := C₀.nonzero hfn hn
  rw [force_eq J.W hu.le hv] at hw
  have hJ : C₀.joint ≠ 0 := mul_ne_zero (pow_ne_zero _ hT) (right_ne_zero_of_mul hw)
  unfold cnt
  rw [← mass_sum]
  refine (divisibility_bound ha hJ _ (fun i =>
    C₀.joint_point (hat i) (hb i) (hf i) hu.le hv (hh.vanish i))).trans ?_
  have ht' := C₀.bound h (quartic_ht hu) hfn he hT
  exact (deg_mul (deg_pow (le_refl _) 2) (force_degree J.W hu hv)).trans (by omega)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedExtra -/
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
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def Extra : Prop := d.F+d.v ≤ area (d.B-4) (d.w-1) (d.m-1)
def offset (q : I → ℕ) := cnt q 3-(sites-cnt q 2)
theorem extra_at (hm : d.Match) (he : d.Extra) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 5 ≤ i then d.p else 0) + (if i = 4 then d.p₄ else 0) + d.v ≤
    area (d.B-4) (d.w-1) (need i d.m d.u d.l - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) +
      (if 2 ≤ i then d.v else 0) := by
  by_cases h : 2 ≤ i
  · rw [if_pos h]; exact Nat.add_le_add_right (d.sub_at hm hi) _
  have hx : d.F + d.v ≤ area (d.B-4) (d.w-1) (d.m-i) :=
    he.trans (Plan.area_mono (by omega))
  have hn : need i d.m d.u d.l = d.m := by simp [need,alt,show i ≠ 4 by omega,show ¬ 5 ≤ i by omega]
  rw [hn]
  split_ifs <;> omega
theorem extra_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match) (he : d.Extra)
    {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 5 ≤ q i).card * d.p +
      (univ.filter fun i => q i = 4).card * d.p₄ + sites * d.v ≤
      (∑ i, area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y + (univ.filter fun i => 2 ≤ q i).card * d.v := by
  have hh := sum_le_sum (s := univ) fun i _ => d.extra_at hm he (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem extra_small (hm : d.Match) (he : d.Extra) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.subFees (cnt q 5) (quartic q) ≤ (d.scheme q).subFee q + offset q*d.v + cnt q 4*d.y := by
  have hx : d.subFees (cnt q 5) (quartic q) + sites*d.v ≤
      (d.scheme q).subFee q + cnt q 3*d.v + cnt q 4*d.y + cnt q 2*d.v := by
    simp only [subFees,Plate.small,cnt,quartic,Scheme.subFee,scheme,Miss.plan]
    exact d.extra_generic (by rw [IRSProfile.card_index]) hm he hq
  have h₀ : cnt q 3+cnt q 2 ≤ offset q+sites := by have := cnt_le q 2; unfold offset; omega
  have h₁ := Nat.mul_le_mul_right d.v h₀
  rw [add_mul,add_mul] at h₁
  omega
theorem extra_interior (hs : d.Safe) (hm : d.Match) (he : d.Extra)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {a H x h r : ℕ}
    (hd : d₀*d.B+x ≤ h+d₀+d₀) (hh : 4*d₀+x ≤ H)
    (hb : d.Budget r a (offset q) (cnt q 4) (cnt q 5) (quartic q) x h) :
    d.s*((d.scheme q).fullFee + a*d.upper) + (d.s+d.B)*(quartic q*d.miss) +
      r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*((d.scheme q).subFee q + a*d.lower) + quartic q*d.saved := by
  have hc := layers_cut hs.base.1 hs.base.2.2.1 hd hh
  rw [hm.base.2.2.1,hm.base.2.2.2.1] at hc
  have hl := layer_floor d.B d.w h
  rw [hm.base.1,hm.base.2.1] at hl
  have hm' := d.extra_small hm he hq
  rw [d.full hm]
  unfold Budget at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    Nat.mul_le_mul_left d.s hl]
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedCoupon -/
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
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
theorem extra_budget (hs : d.Safe) (hm : d.Match) (hex : d.Extra) {q : I → ℕ}
    (hq : ∀ i, q i ≤ 5) {a E h : ℕ} {P : Panel}
    (ha : a ≤ 21100) (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hH : 4*d₀ ≤ ht P)
    (hc : d.Accounts a (offset q) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h) :
    fits P (d.scheme q) q (d.s*E) h a d.k (Miss.fee q d.B d.w (d.s*E) d.l E) := by
  have hh : 4*d₀+(ht P-4*d₀) ≤ ht P := by omega
  change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
    (d.s*E+d.B)*(d.scheme q).fullFee + Congruence.fee d.k d.w (d.s*E+d.B) a +
    Miss.fee q d.B d.w (d.s*E) d.l E <
    d.s*E*layers d.B d.w h + (d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
    Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
  rw [d.fee_eq hm,d.rebate_eq hm,Miss.fee,Fibre.charge,hm.rank,hm.saved]
  have hg := Fibre.card d.B d.w 0 1 d.l
  rw [hm.rank,hm.saved,one_mul,zero_add,mul_one] at hg
  have hcost : quartic q*d.saved ≤ d.B*(quartic q*d.miss) := by
    rw [mul_left_comm d.B]
    exact Nat.mul_le_mul_left _ (by omega)
  exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE) hcost
    (d.extra_interior hs hm hex hq hc.1 hh hc.2.1) (d.extra_interior hs hm hex hq hc.1 hh hc.2.2)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem extra_price (hs : d.Safe) (hm : d.Match) (hex : d.Extra)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hq : ∀ i, q i ≤ 5) (hk : cnt q 5 ≤ d.hi) (hx : ht P ≤ 900000)
    (hfour : cnt q 4 ≤ d.fourthCap)
    (hc : d.Accounts a (offset q) (cnt q 4) (cnt q 5) (quartic q)
      (ht P-4*d₀) (d.altitude q a)) : Γ.card ≤ 342472*E := by
  obtain ⟨Δ,hΔ,hcost,hl,hr⟩ := d.retain hprofile hi hu.le hv he hz hk hfour
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hd := d.extra_budget hs hm hex hq ha hE (show degreeOf 3 P ≤ E by omega) (quartic_ht hu) hc
  have ht := reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
    (fun z hz' => hz z (hΔ hz')) he (d.bounds hs ha hE hx q) le_rfl hl hr hd
  exact (show Γ.card ≤ Γ.card - Δ.card + Δ.card by omega).trans
    (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate hcost ht)
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedSchedule -/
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
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionJoint : Stage := ⟨⟨85,23,62,76,193,25,0,262144,1788,85696,1633,74612,34084,126964,30705,1127,1104,114103⟩,2,50,150,2495,2231,49,30600,24863,576⟩
theorem motionJoint_safe : motionJoint.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionJoint_match : motionJoint.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionJoint_extra : motionJoint.Extra := by unfold Extra; decide +kernel
theorem joint_count {x m v n j a b : ℕ} (hb : a+980 ≤ b)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (hx : n+b ≤ x)
    (hi : 2*v+3*m+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b) :
    2*sites+3*(m-(sites-v))+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b := by
  unfold sites d₀ at *
  omega
theorem motionJoint_valid {a b m n j t x h : ℕ} (ha : a ≤ 21100)
    (hb : a+980 ≤ b) (hb' : b ≤ a+5433)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (ht : t+j=n) (hx : n+b ≤ x)
    (ho : d₀+3*x < sites+j+n+n)
    (hi : 2*sites+3*m+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b)
    (hh : motionJoint.m*target+motionJoint.u*j+motionJoint.l*t+motionJoint.k*a ≤
      h+motionJoint.u*motionJoint.μ+motionJoint.l*motionJoint.ν) :
    motionJoint.Accounts a m n j t x h := by
  simp only [Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionJoint] at *
  have hz : 131071*85+x-h-131071 = 0 := by omega
  rw [hz]
  by_cases hc : 131071*85+x ≤ h
  · rw [Nat.sub_eq_zero_of_le hc]
    exact ⟨by omega, by linarith, by linarith⟩
  · have hd : (131071*85+x-h)+h = 131071*85+x := Nat.sub_add_cancel (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedRank -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
variable {f : Decoders}
open Miss.Stage
theorem joint_price (h : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact (frame r B V F w) P q) (hp : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5)
    (ht : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hn : cnt q 4 + B.natDegree ≤ Pressure.ht P-4*d₀)
    (hr : 2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(Pressure.ht P-4*d₀)+6*a+2*B.natDegree) :
    Γ.card ≤ 342472*E := by
  have ha : a ≤ 21100 := by have := h.lower; have := h.cap; omega
  have hm := Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
  have hj : cnt q 5 ≤ cnt q 4 := by have := Miss.count_four q; omega
  have hs := joint_count (show a+980 ≤ B.natDegree by have := h.lower; omega) (cnt_le q 3) (cnt_le q 4) hj hn hr
  have hm' : offset q ≤ sites := (Nat.sub_le ..).trans (cnt_le q 3)
  have ht' := lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (cnt_le q 3) (cnt q 5)) (cnt q 4)) (cnt q 4))
  exact motionJoint.extra_price motionJoint_safe motionJoint_match motionJoint_extra h ho hΓ hg hi hu hv hh hp he hE
    hq (cnt_le q 5) hm (cnt_le q 4) (motionJoint_valid ha (show a+980 ≤ B.natDegree by have := h.lower; omega) h.upper hm' (cnt_le q 4) hj
      (Miss.count_four q) hn ht' hs (motionJoint.lower_bound q a))
theorem tangent_zero (h : Input r g t B V F a w)
    (hh : Exact (frame r B V F w) P q) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (hc : ¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
    (hw : wedge B V F w P z y = 0) (hz : z ∈ t) (hy : y ∈ t)
    (U : Root P (label z)) (T : Root P (label y)) (hs : T.Q = U.Q)
    (hf : U.flow ≠ 0) (hm : EqualMoments h P) (hd : Sheet.lift B ∣ U.R*T.R) :
    (Link.join h hs hw).tangent 0 0 = 0 := by
  obtain ⟨C₀⟩ := (Link.join h hs hw).balance hu.le hv (hm hz hy hw U T hs) hd
  have hf' : Sheet.lift (F y) ≠ 0 := by
    intro hs
    have he := lift_clean (h.safe y hy) 0
    rw [hs,Polynomial.eval_zero] at he
    exact he rfl
  have he : (Sheet.lift (F y)).natDegree = a := by rw [lift_degree,h.height y hy]
  by_contra hn
  refine hc (C₀.limit hh hg.injective hu hv (Link.join_size h hs hw hz hy)
    (Link.at_join h hs hw) (Link.base_at h hs hw) ?_ hf' he hn hf)
  intro i
  exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hd => lift_clean (h.safe y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedAvoid -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem no_common_root {Q R : Poly} (hh : ∀ x : L, Q.eval x = 0 → R.eval x ≠ 0) :
    IsCoprime Q R := by
  rw [← isRelPrime_iff_isCoprime]
  intro d hd hd'
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  by_contra he
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root d he
  have h : Polynomial.X-Polynomial.C x ∣ d := Polynomial.dvd_iff_isRoot.mpr hx
  exact hh x (Polynomial.dvd_iff_isRoot.mp (h.trans hd))
    (Polynomial.dvd_iff_isRoot.mp (h.trans hd'))
theorem regular_at {Q R : Poly} (hc : IsCoprime Q R) {x : L} (hx : Q.eval x = 0) :
    R.eval x ≠ 0 := by
  intro h
  exact Polynomial.not_isUnit_X_sub_C _
    (hc.isRelPrime (Polynomial.dvd_iff_isRoot.mpr hx) (Polynomial.dvd_iff_isRoot.mpr h))
theorem few {Q : Poly} {R : K → Poly} (Γ : Finset K) (hn : Q ≠ 0)
    (hc : IsCoprime Q (R z))
    (hd : ∀ x : L, ∃ f : Poly, f.natDegree ≤ 2 ∧ ∀ y, f.eval (label y) = (R y).eval x) :
    (Γ.filter fun y => ¬IsCoprime Q (R y)).card ≤ 2*Q.natDegree := by
  let S := Q.roots.toFinset
  let T := fun x : L => Γ.filter fun y => (R y).eval x = 0
  have he : (Γ.filter fun y => ¬IsCoprime Q (R y)) ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    by_contra h
    apply hb
    apply no_common_root
    intro x hx ht
    exact h (mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hn).mpr hx),mem_filter.mpr ⟨hy,ht⟩⟩)
  have hl (x : L) (hx : x ∈ S) : (T x).card ≤ 2 := by
    obtain ⟨f,hf,hh⟩ := hd x
    have hn' : f ≠ 0 := by
      intro h
      apply regular_at hc ((Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
      rw [← hh,h,Polynomial.eval_zero]
    refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn'
      label.injective.injOn ?_).trans hf
    intro y hy
    rw [hh]; exact (mem_filter.mp hy).2
  have hS : S.card ≤ Q.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  exact ((card_le_card he).trans card_biUnion_le).trans
    ((sum_le_sum hl).trans (by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hS))
def line (f : K → Poly) (x : L) : Poly :=
  Polynomial.C ((f 0).eval x) + Polynomial.X*Polynomial.C ((f 1-f 0).eval x)
theorem line_at (f : K → Poly) (hf : ∀ y, f y = f 0 + Polynomial.C (label y)*(f 1-f 0))
    (x : L) (y : K) : (line f x).eval (label y) = (f y).eval x := by
  conv_rhs => rw [hf y]
  rw [line,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
theorem line_deg (f : K → Poly) (x : L) : (line f x).natDegree ≤ 1 := by
  exact Link.deg_more (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedTriangle -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
def trinomial (u v : Poly) := u^2+u*v+v^2
def triangle (D : Standard P) (F : Decoders) (z y : K) :=
  trinomial (Sheet.lift (F y)*D.N (label z)) (Sheet.lift (F z)*D.N (label y))
theorem degree_two (D : Standard P) (h : Input r g t B V F a w) (z : K) (x : L) :
    ∃ f : Poly, f.natDegree ≤ 2 ∧ ∀ y, f.eval (label y) = (triangle D F z y).eval x := by
  let U := fun y => Sheet.lift (F y)*D.N (label z)
  let W := fun y => Sheet.lift (F z)*D.N (label y)
  have hu (y : K) : U y = U 0 + Polynomial.C (label y)*(U 1-U 0) := by
    unfold U
    conv_lhs => rw [h.affine y,map_add,map_mul,lift_C,map_sub]
    change (Sheet.lift (F 0) + Polynomial.C (label y) * _)*_ = _
    ring
  have hw (y : K) : W y = W 0 + Polynomial.C (label y)*(W 1-W 0) := by
    unfold W
    conv_lhs => rw [D.affine]
    rw [show label (0:K) = 0 from map_zero _,show label (1:K) = 1 from map_one _]
    ring
  refine ⟨trinomial (line U x) (line W x),?_,?_⟩
  · exact Link.deg_more (Link.deg_more (Link.deg_pow (line_deg U x) 2)
      (Link.deg_mul (line_deg U x) (line_deg W x))) (Link.deg_pow (line_deg W x) 2)
  · intro y
    change _ = (trinomial (U y) (W y)).eval x
    simp only [trinomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      line_at _ hu,line_at _ hw]
theorem triangle_few (D : Standard P) (h : Input r g t B V F a w)
    (hz : z ∈ t) (hQ : Sheet.lift B ∣ D.Q) (hc : IsRelPrime D.Q (D.N (label z)))
    (Γ : Finset K) :
    (Γ.filter fun y => ¬IsCoprime (Sheet.lift B) (triangle D F z y)).card ≤
    2*B.natDegree := by
  have hd : IsCoprime (Sheet.lift B) (D.N (label z)) :=
    (isRelPrime_iff_isCoprime.mp hc).of_isCoprime_of_dvd_left hQ
  have hh := ((h.clean z hz).map Sheet.lift).mul_right hd
  have h₃ : IsUnit (3 : Poly) := by
    have hs : (3 : L) ≠ 0 := by
      change ((3 : ℕ) : L) ≠ 0
      rw [Ne,CharP.cast_eq_zero_iff L K1.p]; decide
    rw [← show Polynomial.C (3 : L) = 3 from map_ofNat _ _]
    exact (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  rw [← lift_degree B]
  refine few (z := z) Γ ((map_ne_zero_iff _ lift_inj).mpr h.nonzero) ?_
    (degree_two D h z)
  rw [triangle,show ∀ u, trinomial u u = 3*u^2 by intro u; unfold trinomial; ring]
  exact ((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hh.pow_right
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedFactor -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Link
variable {U : Root P (label z)} {T : Root P (label y)}
theorem prime_join (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hne : z ≠ y) :
    IsCoprime (join h hs hw).b (join h hs hw).d := by
  dsimp only [join]
  convert (datum_pair h hne).neg_right using 1
  ring
theorem root_divides (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hne : z ≠ y) :
    Sheet.lift B ∣ U.Q := by
  have hc := prime_join h hs hw hne
  apply hc.dvd_of_dvd_mul_right
  change (join h hs hw).b ∣ (join h hs hw).W.Q * (join h hs hw).d
  rw [← gluing]
  exact dvd_mul_right _ _
theorem factors {J : Link P z y} (hd : IsCoprime J.b J.d)
    (ht : IsCoprime J.b (trinomial (J.up 0) (J.down 0))) (hf : J.form 0 0 = 0) :
    J.b ∣ J.W.R*J.Y₀.R := by
  have h₂ : IsUnit (2 : Poly) := by
    have hs : (2 : L) ≠ 0 := by
      change ((2 : ℕ) : L) ≠ 0
      rw [Ne,CharP.cast_eq_zero_iff L K1.p]; decide
    rw [← show Polynomial.C (2 : L) = 2 from map_ofNat _ _]
    exact (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  have hb : J.b ∣ 6*J.b := dvd_mul_left _ _
  have hh : J.b ∣ 2*J.drift 0 0*J.blend 0 0 := by
    have hl : J.b ∣ J.form 0 0 := by rw [hf]; exact dvd_zero _
    unfold form at hl
    exact (dvd_add_right (dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hb _))).mp hl
  rw [J.drift_zero] at hh
  have hu : IsCoprime J.b 2 := (isCoprime_zero_left.mpr h₂).of_isCoprime_of_dvd_left (dvd_zero _)
  have hp := (hu.mul_right hd).dvd_of_dvd_mul_left hh
  apply ht.dvd_of_dvd_mul_right
  rw [show J.W.R*J.Y₀.R*trinomial (J.up 0) (J.down 0) = J.blend 0 0 by
    unfold trinomial blend; ring]
  exact hp
theorem factors_join (D : Standard P) (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hne : z ≠ y) (hz : z ∈ t) (hy : y ∈ t)
    (hu : U.N = D.N (label z)) (ht : T.N = D.N (label y))
    (hc : IsCoprime (Sheet.lift B) (triangle D F z y)) (hm : EqualMoments h P) :
    Sheet.lift B ∣ U.R*T.R := by
  refine factors (prime_join h hs hw hne) ?_ (hm hz hy hw U T hs)
  rw [up_zero,down_zero]
  dsimp only [join]
  rw [hu,ht]
  exact hc
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedSet -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
variable {f : Decoders}
def Paired (h : Input r g t B V F a w) (D : Standard P) (U : Root P (label z))
    (y : K) : Prop :=
  y ∈ t ∧ z ≠ y ∧ ∃ (T : Root P (label y)) (_ : T.N = D.N (label y)) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0),
    (Link.join h hs hw).form 0 0 = 0 ∧ (Link.join h hs hw).tangent 0 0 = 0
theorem many (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hg : GridData (frame r B V F w) (raw f) Γ)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Exact (frame r B V F w) P q) (hx : ht P-4*d₀ ≤ 305835)
    (hc : ¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
    (hw : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0) (hm : EqualMoments h P)
    (D : Standard P) (hz : z ∈ Γ) (U : Root P (label z))
    (hQ : U.Q = D.Q) (hN : U.N = D.N (label z)) (hf : U.flow ≠ 0)
    (hl : 342472*E < Γ.card) :
    Sheet.lift B ∣ D.Q ∧ ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card+501*E ∧ ∀ y ∈ Δ, Paired h D U y := by
  obtain ⟨Λ,hΛ,hL,hg'⟩ := keep D hg hu.le hv.le hb (by omega : degreeOf 3 P ≤ E) hE hx
  have hD : Sheet.lift B ∣ D.Q := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Λ.erase z).card by
      by_cases ht : z ∈ Λ
      · rw [card_erase_of_mem ht]; omega
      rw [erase_eq_of_notMem ht]; omega)
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨T,ht,_⟩ := D.get_root (hg' y hy).1
    rw [← hQ]
    exact Link.root_divides h (U := U) (T := T) (ht.trans hQ.symm)
      (hw z (hΓ hz) y (hΓ (hΛ hy))) hne.symm
  have hu' := U.primitive
  rw [hQ,hN] at hu'
  let S := Λ.filter fun y => IsCoprime (Sheet.lift B) (triangle D F z y)
  have hS : S.card+(Λ.filter fun y => ¬IsCoprime (Sheet.lift B) (triangle D F z y)).card =
      Λ.card := card_filter_add_card_filter_not _
  have hl' := triangle_few D h (hΓ hz) hD hu' Λ
  have hx' : S.card ≤ (S.erase z).card+1 := by
    by_cases h : z ∈ S
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  refine ⟨hD,S.erase z,Subset.trans (erase_subset ..) (Subset.trans (filter_subset ..) hΛ),
    by have := h.cap; omega,?_⟩
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨hy,ht⟩ := mem_filter.mp hy
  obtain ⟨T,hq,hn⟩ := D.get_root (hg' y hy).1
  have hs := hq.trans hQ.symm
  have hw' := hw z (hΓ hz) y (hΓ (hΛ hy))
  have hd := Link.factors_join D h hs hw' hne.symm (hΓ hz) (hΓ (hΛ hy)) hN hn ht hm
  exact ⟨hΓ (hΛ hy),hne.symm,T,hn,hs,hw',hm (hΓ hz) (hΓ (hΛ hy)) hw' U T hs,
    tangent_zero h hh hg hu hv.le hc hw' (hΓ hz) (hΓ (hΛ hy)) U T hs hf hm hd⟩
end Shared
end Axis
end Pressure
end Quartz71
end
end
end Twice
