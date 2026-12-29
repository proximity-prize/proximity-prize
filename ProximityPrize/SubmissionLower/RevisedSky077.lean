-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedSky073
set_option linter.all false

set_option Elab.async false
-- Source module RevisedSky074
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedChoose -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
    (hc : 205168*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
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
end Quartz72
end
end

/- QuartzSharedFinish -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedTangent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedDen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedRadius -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedBias -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedForce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedJoint -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedLimit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedExtra -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedCoupon -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
      (ht P-4*d₀) (d.altitude q a)) : Γ.card ≤ 391972*E := by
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
end Quartz72
end
end

/- QuartzSharedSchedule -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
def motionJoint : Stage := ⟨⟨85,23,62,76,255,25,0,262144,1788,85696,1633,74612,34084,126964,30705,1127,1104,114103⟩,2,50,150,2495,2231,49,30600,24863,576⟩
theorem motionJoint_safe : motionJoint.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionJoint_match : motionJoint.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionJoint_extra : motionJoint.Extra := by unfold Extra; decide +kernel
theorem joint_count {x m v n j a b : ℕ} (hb : a+1004 ≤ b)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (hx : n+b ≤ x)
    (hi : 2*v+3*m+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b) :
    2*sites+3*(m-(sites-v))+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b := by
  unfold sites d₀ at *
  omega
theorem motionJoint_valid {a b m n j t x h : ℕ} (ha : a ≤ 21100)
    (hb : a+1004 ≤ b) (hb' : b ≤ a+5505)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (ht : t+j=n) (hx : n+b ≤ x)
    (ho : d₀+3*x < sites+j+n+n)
    (hi : 2*sites+3*m+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b)
    (hh : motionJoint.m*target+motionJoint.u*j+motionJoint.l*t+motionJoint.k*a ≤
      h+motionJoint.u*motionJoint.μ+motionJoint.l*motionJoint.ν) :
    motionJoint.Accounts a m n j t x h := by
  simp only [Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionJoint] at *
  have h₁ : 131071*85+x ≤ h+131071+131071 := by linarith
  by_cases hc : 131071*85+x ≤ h
  · rw [Nat.sub_eq_zero_of_le hc, Nat.zero_sub]
    exact ⟨h₁, by linarith, by linarith⟩
  have hd : (131071*85+x-h)+h = 131071*85+x := Nat.sub_add_cancel (le_of_not_ge hc)
  by_cases he : 131071*85+x-h ≤ 131071
  · rw [Nat.sub_eq_zero_of_le he]
    exact ⟨h₁, by linarith, by linarith⟩
  have hf : (131071*85+x-h-131071)+131071 = 131071*85+x-h :=
    Nat.sub_add_cancel (le_of_not_ge he)
  exact ⟨h₁, by linarith, by linarith⟩
end Stage
end Miss
end Pressure
end Quartz72
end
end

/- QuartzSharedRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
    Γ.card ≤ 391972*E := by
  have ha : a ≤ 21100 := by have := h.lower; have := h.cap; omega
  have hm := Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
  have hj : cnt q 5 ≤ cnt q 4 := by have := Miss.count_four q; omega
  have hs := joint_count (show a+1004 ≤ B.natDegree by have := h.lower; omega) (cnt_le q 3) (cnt_le q 4) hj hn hr
  have hm' : offset q ≤ sites := (Nat.sub_le ..).trans (cnt_le q 3)
  have ht' := lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (cnt_le q 3) (cnt q 5)) (cnt q 4)) (cnt q 4))
  exact motionJoint.extra_price motionJoint_safe motionJoint_match motionJoint_extra h ho hΓ hg hi hu hv hh hp he hE
    hq (cnt_le q 5) hm (cnt_le q 4) (motionJoint_valid ha (show a+1004 ≤ B.natDegree by have := h.lower; omega) (by have := h.upper; omega) hm' (cnt_le q 4) hj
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
end Quartz72
end
end

/- QuartzSharedAvoid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedTriangle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedFactor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzSharedSet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
    (hl : 391972*E < Γ.card) :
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
end Quartz72
end
end
end

-- Source module RevisedSky075
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
structure Fixed (h : Input r g t B V F a w) (E : ℕ) where
  f : Decoders
  Γ : Finset K
  P : Panel
  q : I → ℕ
  out : Output B V F g f w t
  sub : Γ ⊆ t
  grid : GridData (frame r B V F w) (raw f) Γ
  solves : Solves (raw f) Γ P
  irr : Irreducible P
  jet : jdeg P = 4
  slope_deg : degreeOf 1 P = 1
  cubic : degreeOf 0 (slope P) = 3
  seed : degreeOf 3 P + 4 ≤ E
  max : ∀ i, q i ≤ 5
  exact_order : Exact (frame r B V F w) P q
  ordered : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4
  high : 5903 < cnt q 4
  height_lower : cnt q 4 + B.natDegree ≤ ht P-4*d₀
  range : 205168*1476+2052*min (ht P-4*d₀) 268700 <
    cnt q 3*1476+cnt q 4*1452+cnt q 5*1428
  moment : 2*cnt q 3+cnt q 4+3*cnt q 5 ≤ 3*d₀+3*(ht P-4*d₀)
  flow : 3*cnt q 3+cnt q 4+4*cnt q 5 ≤ 4*d₀+5*(ht P-4*d₀)
  height : 32000 < ht P-4*d₀
  cost : 3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree < 2*cnt q 3+cnt q 4+2*cnt q 5
  joint : 8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree <
    2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5
  match_all : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0
  moments : EqualMoments h P
  frequent : Forced.Frequent (frame r B V F w) (raw f) Γ q E
  D : Standard P
  z : K
  chosen : z ∈ Γ
  U : Root P (label z)
  sameQ : U.Q = D.Q
  sameN : U.N = D.N (label z)
  nonzero : U.I₀ ≠ 0
  force : U.flow ≠ 0
  tip_ne : sample (raw f z) (label z) (tip P) ≠ 0
  denominator : Sheet.lift B ∣ D.Q
  Δ : Finset K
  subset : Δ ⊆ Γ
  reduction : Γ.card ≤ Δ.card + 501*E
  pairs : ∀ y ∈ Δ, Paired h D U y
  lower : 2130706434 ≤ E
  size : 391972*E < Γ.card
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedCubic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Four
variable {d : Poly} {f g : K → Poly} {S : Finset K} {A B C D : Poly}
def L₂ (A B f g : Poly) := A*f+B*g
def L₃ (A B C f g : Poly) := A*f^2+B*f*g+C*g^2
def L₄ (A B C D f g : Poly) := A*f^3+B*f^2*g+C*f*g^2+D*g^3
structure Spread (d : Poly) (f g : K → Poly) (S : Finset K) : Prop where
  unit : ∀ i ∈ S, IsCoprime d (f i)
  prime : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → IsCoprime d (f i*g j-f j*g i)
theorem Spread.mono (hs : Spread d f g S) (i : K) : Spread d f g (S.erase i) :=
  ⟨fun j h => hs.unit j (mem_of_mem_erase h),fun j h k e =>
    hs.prime j (mem_of_mem_erase h) k (mem_of_mem_erase e)⟩
theorem two (hs : Spread d f g S) (hl : 2 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₂ A B (f i) (g i)) : d ∣ A ∧ d ∣ B := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  constructor
  · apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh i hi) (g j))
      (dvd_mul_of_dvd_left (hh j hj) (g i)) using 1
    unfold L₂; ring
  · apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i))
      (dvd_mul_of_dvd_left (hh i hi) (f j)) using 1
    unfold L₂; ring
theorem three (hs : Spread d f g S) (hl : 3 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₃ A B C (f i) (g i)) : d ∣ B ∧ d ∣ C := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₂ (B*f i+C*g i) (C*f i) (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
      (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
    unfold L₂ L₃; ring
  obtain ⟨h₁,h₂⟩ := two (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hc := (hs.unit i hi).dvd_of_dvd_mul_right h₂
  exact ⟨(hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁),hc⟩
theorem four (hs : Spread d f g S) (hl : 4 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₄ A B C D (f i) (g i)) : d ∣ C := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
        (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
      (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
    unfold L₃ L₄; ring
  obtain ⟨h₁,h₂⟩ := three (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hd := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
  apply (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁
end Four
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedIdentity -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
def control (b k : Poly) (U : Root P (label z)) (f d : Poly) :=
  Four.L₄ (6*b^2*sample 0 (label z) (slope P)) (-6*b*sample 0 (label z) (mixed P))
    (3*U.R*U.N) (-U.R*k) f d
theorem cubic {k : Poly} (hk : J.W.Q = J.b*k) (hf : J.form 0 0 = 0)
    (ht : J.tangent 0 0 = 0) :
    J.Y₀.R*control J.b k J.W J.f J.d =
      J.b^2*J.W.R*(6*J.g^3*sample 0 (label y) (slope P)) := by
  have he := J.expanded 0 0
  rw [hf,ht,mul_zero,add_zero,mul_zero,eq_comm,mul_eq_zero] at he
  replace he := he.resolve_left J.W.q_ne
  have ha : J.up 0-J.down 0 = k*J.d := by
    apply mul_left_cancel₀ J.bn
    rw [J.agree,hk,J.drift_zero,mul_assoc]
  unfold tangent at ht
  unfold initial at he
  have hd : J.down 0 = J.up 0-k*J.d := by linear_combination -ha
  rw [hd,J.up_zero,J.drift_zero] at ht he
  unfold control Four.L₄
  linear_combination he - 3*J.d*ht
end Link
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedSpread -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
def drift (y : K) : Poly :=
  Sheet.lift (F C₀.z)*datum B V w y - Sheet.lift (F y)*datum B V w C₀.z
def factor (y : K) : Poly := sample 0 (label y) (crown C₀.P) / C₀.D.Q
theorem factor_eq (T : Root C₀.P (label y)) (ht : T.Q = C₀.U.Q) : C₀.factor y = T.R := by
  rw [factor,← T.lead,ht,C₀.sameQ]
  exact mul_div_cancel_right₀ _ C₀.D.nonzero
theorem factor_ne (hy : y ∈ C₀.Δ) : C₀.factor y ≠ 0 := by
  obtain ⟨_,_,T,_,ht,_⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T ht]
  exact T.r_ne
theorem spread {d : Poly} (hd : d ∣ Sheet.lift B) {S : Finset K} (hs : S ⊆ C₀.Δ) (n : ℕ) :
    Four.Spread (d^n) (fun y => Sheet.lift (F y)) C₀.drift S := by
  have hc (y : K) (hy : y ∈ t) : IsCoprime d (Sheet.lift (F y)) :=
    ((h.clean y hy).map Sheet.lift).of_isCoprime_of_dvd_left hd
  refine ⟨fun y hy => (hc y (C₀.pairs y (hs hy)).1).pow_left,?_⟩
  intro i hi j hj hne
  have ha := (datum_pair h hne).of_isCoprime_of_dvd_left hd
  have hh := ((hc C₀.z (C₀.sub C₀.chosen)).mul_right ha).pow_left (m := n)
  convert hh using 1
  unfold drift
  ring
theorem cubic_at {k : Poly} (hk : C₀.U.Q = Sheet.lift B*k) (hy : y ∈ C₀.Δ) :
    Sheet.lift B^2*C₀.U.R ∣
      C₀.factor y*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) := by
  obtain ⟨_,_,T,_,hs,hw,hf,ht⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T hs]
  exact ⟨_,(Link.join h hs hw).cubic hk hf ht⟩
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
theorem forced_power {b r f l : Poly} {x : L}
    (he : f ≠ 0) (hf : f.rootMultiplicity x < b.rootMultiplicity x) (hd : b*r ∣ f*l) :
    (Polynomial.X-Polynomial.C x)^(r.rootMultiplicity x+1) ∣ l := by
  by_cases hn : l = 0
  · rw [hn]; exact dvd_zero _
  have hh := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero he hn) hd x
  rw [Polynomial.rootMultiplicity_mul (ne_zero_of_dvd_ne_zero (mul_ne_zero he hn) hd),
      Polynomial.rootMultiplicity_mul (mul_ne_zero he hn)] at hh
  rw [← Polynomial.le_rootMultiplicity_iff hn]
  omega
theorem control_prime {d : Poly} (hd : d ∣ Sheet.lift B) :
    IsCoprime d (3*C₀.U.N) := by
  have hc : d ∣ C₀.U.Q := hd.trans (C₀.sameQ.symm ▸ C₀.denominator)
  have hn := C₀.U.primitive.isCoprime.of_isCoprime_of_dvd_left hc
  have h₃ : IsUnit (3 : Poly) := by
    have hs : (3 : L) ≠ 0 := by
      change ((3 : ℕ) : L) ≠ 0
      rw [Ne,CharP.cast_eq_zero_iff L K1.p]; decide
    rw [← show Polynomial.C (3 : L) = 3 from map_ofNat _ _]
    exact (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  exact ((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hn
theorem limit_at {x : L} (hx : x ∈ (Sheet.lift B).roots.toFinset) :
    (C₀.Δ.filter fun y => (C₀.factor y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x).card ≤ 3 := by
  let d := Polynomial.X-Polynomial.C x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hd : d ∣ Sheet.lift B :=
    Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
  let S := C₀.Δ.filter fun y => (C₀.factor y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  obtain ⟨k,hk⟩ : Sheet.lift B ∣ C₀.U.Q := by rw [C₀.sameQ]; exact C₀.denominator
  have hl (y : K) (hy : y ∈ S) :
      d^(C₀.U.R.rootMultiplicity x+1) ∣ Link.control (Sheet.lift B) k C₀.U
        (Sheet.lift (F y)) (C₀.drift y) := by
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    exact forced_power (C₀.factor_ne hy) hf (C₀.cubic_at hk hy)
  by_contra hm
  have he : 4 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge hm)
  have hc := Four.four (C₀.spread hd (S := S) (filter_subset ..) _) he hl
  apply Polynomial.pow_rootMultiplicity_not_dvd C₀.U.r_ne x
  apply (C₀.control_prime hd).pow_left.dvd_of_dvd_mul_right
  convert hc using 1
  ring
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedSquare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
def Ω := C₀.Δ.filter fun y => Sheet.lift B^2 ∣ C₀.factor y
theorem many_squares : C₀.Δ.card ≤ C₀.Ω.card + 3*B.natDegree := by
  let S := (Sheet.lift B).roots.toFinset
  let T (x : L) := C₀.Δ.filter fun y => (C₀.factor y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have he : C₀.Δ ⊆ C₀.Ω ∪ S.biUnion T := by
    intro y hy
    rw [mem_union]
    by_cases hs : y ∈ S.biUnion T
    · exact Or.inr hs
    refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
    rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.factor_ne hy),
      Multiset.le_iff_count]
    intro x
    rw [Polynomial.count_roots,Polynomial.count_roots]
    by_cases hx : x ∈ S
    · exact le_of_not_gt (fun hh => hs
        (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
    · have hh : ¬ (Sheet.lift B^2).IsRoot x := by
        intro he
        apply hx
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
        rw [Polynomial.IsRoot.def,Polynomial.eval_pow] at he
        exact sq_eq_zero_iff.mp he
      rw [Polynomial.rootMultiplicity_eq_zero hh]
      exact Nat.zero_le _
  have hS : S.card ≤ B.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (lift_degree B).le)
  refine (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum (fun x hx => C₀.limit_at hx)).trans
    (by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hS))
theorem paid (hy : y ∈ C₀.Ω) :
    ∃ (T : Root C₀.P (label y)), T.Q = C₀.U.Q ∧ T.N = C₀.D.N (label y) ∧ Sheet.lift B^2 ∣ T.R := by
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  obtain ⟨_,_,T,hN,hQ,_⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T hQ] at hb
  exact ⟨T,hQ,hN,hb⟩
theorem square_cost : C₀.Γ.card ≤ C₀.Ω.card + 502*E := by
  have h₁ := C₀.many_squares
  have h₂ := C₀.reduction
  have h₃ := C₀.lower
  have h₄ := h.cap
  omega
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedAll -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Four
variable {d : Poly} {f g : K → Poly} {S : Finset K} {A B C D : Poly}
theorem all_three (hs : Spread d f g S) (hl : 3 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₃ A B C (f i) (g i)) : d ∣ A ∧ d ∣ B ∧ d ∣ C := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₂ (B*f i+C*g i) (C*f i) (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
      (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
    unfold L₂ L₃; ring
  obtain ⟨h₁,h₂⟩ := two (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hc := (hs.unit i hi).dvd_of_dvd_mul_right h₂
  have hb := (hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁)
  refine ⟨?_,hb,hc⟩
  exact (hs.unit i hi).pow_right.dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
    ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp (hh i hi)))
theorem complete (hs : Spread d f g S) (hl : 4 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₄ A B C D (f i) (g i)) : d ∣ A ∧ d ∣ B ∧ d ∣ C ∧ d ∣ D := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
        (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
      (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
    unfold L₃ L₄; ring
  obtain ⟨h₀,h₁,h₂⟩ := all_three (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hd := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
  have hc := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁)
  have hb := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp h₀))
  refine ⟨?_,hb,hc,hd⟩
  exact (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
        ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (hh i hi))))
end Four
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedPhase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
def phase (y : K) : Poly :=
  6*C₀.D.Q^2*sample 0 (label y) (slope C₀.P) - 6*C₀.D.Q*C₀.D.N (label y) *
    sample 0 (label y) (mixed C₀.P) + 2*C₀.factor y*C₀.D.N (label y)^3
theorem phase_eq (T : Root C₀.P (label y)) (ht : T.Q = C₀.U.Q)
    (hn : T.N = C₀.D.N (label y)) : C₀.phase y = T.I₀ := by
  rw [phase,Root.I₀,C₀.factor_eq T ht,hn,ht,C₀.sameQ]
theorem scale (hy : y ∈ C₀.Δ) :
    Sheet.lift (F y)^3*C₀.factor y*C₀.U.I₀ =
      Sheet.lift (F C₀.z)^3*C₀.U.R*C₀.phase y := by
  obtain ⟨_,_,T,hN,hs,hw,hf,_⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T hs,C₀.phase_eq T hs hN]
  exact (Link.join h hs hw).phase_of_form C₀.jet.le C₀.slope_deg.le hf
theorem phase_ne (hy : y ∈ C₀.Δ) : C₀.phase y ≠ 0 := by
  have he : Sheet.lift (F y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe y (C₀.pairs y hy).1) 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have hs := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 he) (C₀.factor_ne hy)) C₀.nonzero
  rw [C₀.scale hy] at hs
  exact right_ne_zero_of_mul hs
theorem phase_cubic {k : Poly} (hk : C₀.U.Q = Sheet.lift B*k) (hy : y ∈ C₀.Δ) :
    Sheet.lift B^2*C₀.U.I₀ ∣
      C₀.phase y*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) := by
  refine ⟨6*Sheet.lift (F y)^3*sample 0 (label y) (slope C₀.P),?_⟩
  apply mul_left_cancel₀ (C₀.factor_ne hy)
  have hs := C₀.scale hy
  obtain ⟨_,_,T,hN,ht,hw,hf,ht'⟩ := C₀.pairs y hy
  have he := (Link.join h ht hw).cubic (k := k) hk hf ht'
  change T.R*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) =
    Sheet.lift B^2*C₀.U.R*(6*Sheet.lift (F C₀.z)^3*sample 0 (label y) (slope C₀.P)) at he
  rw [← C₀.factor_eq T ht] at he
  linear_combination C₀.phase y * he - 6*Sheet.lift B^2*sample 0 (label y) (slope C₀.P)*hs
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedPhases -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
theorem phase_limit {x : L} (hx : x ∈ (Sheet.lift B).roots.toFinset) :
    (C₀.Δ.filter fun y => (C₀.phase y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x).card ≤ 3 := by
  let d := Polynomial.X-Polynomial.C x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hd : d ∣ Sheet.lift B :=
    Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
  let S := C₀.Δ.filter fun y => (C₀.phase y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  obtain ⟨k,hk⟩ : Sheet.lift B ∣ C₀.U.Q := by rw [C₀.sameQ]; exact C₀.denominator
  have hl (y : K) (hy : y ∈ S) :
      d^(C₀.U.I₀.rootMultiplicity x+1) ∣ Link.control (Sheet.lift B) k C₀.U
        (Sheet.lift (F y)) (C₀.drift y) := by
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    exact forced_power (C₀.phase_ne hy) hf (C₀.phase_cubic hk hy)
  by_contra hm
  have he : 4 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge hm)
  obtain ⟨h₀,h₁,h₂,_⟩ := Four.complete (C₀.spread hd (S := S) (filter_subset ..) _) he hl
  have hr : d^(C₀.U.I₀.rootMultiplicity x+1) ∣ C₀.U.R := by
    apply (C₀.control_prime hd).pow_left.dvd_of_dvd_mul_right
    convert h₂ using 1
    ring
  apply Polynomial.pow_rootMultiplicity_not_dvd C₀.nonzero x
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left h₀ (k^2))
      (dvd_mul_of_dvd_left h₁ (k*C₀.U.N))) (dvd_mul_of_dvd_left hr (2*C₀.U.N^3)) using 1
  rw [Root.I₀,hk]
  ring
def Φ := C₀.Δ.filter fun y => Sheet.lift B^2 ∣ C₀.phase y
theorem many_phases : C₀.Δ.card ≤ C₀.Φ.card + 3*B.natDegree := by
  let S := (Sheet.lift B).roots.toFinset
  let T (x : L) := C₀.Δ.filter fun y => (C₀.phase y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have he : C₀.Δ ⊆ C₀.Φ ∪ S.biUnion T := by
    intro y hy
    rw [mem_union]
    by_cases hs : y ∈ S.biUnion T
    · exact Or.inr hs
    refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
    rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.phase_ne hy),
      Multiset.le_iff_count]
    intro x
    rw [Polynomial.count_roots,Polynomial.count_roots]
    by_cases hx : x ∈ S
    · exact le_of_not_gt (fun hh => hs
        (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
    · have hh : ¬ (Sheet.lift B^2).IsRoot x := by
        intro he
        apply hx
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
        rw [Polynomial.IsRoot.def,Polynomial.eval_pow] at he
        exact sq_eq_zero_iff.mp he
      rw [Polynomial.rootMultiplicity_eq_zero hh]
      exact Nat.zero_le _
  have hS : S.card ≤ B.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (lift_degree B).le)
  refine (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum (fun x hx => C₀.phase_limit hx)).trans
    (by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hS))
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedDebit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
theorem debit {R : Poly} {n : ℕ} (hn : R ≠ 0) (hd : Sheet.lift B^n ∣ R)
    (m : I → ℕ) (hm : ∀ i, Link.knot (frame r B V F w i)^m i ∣ R)
    (hs : Function.Injective fun i => (frame r B V F w i).α)
    (hc : (i : I) → (Sheet.lift B).eval (frame r B V F w i).α ≠ 0) :
    (∑ i, m i) + n*B.natDegree ≤ R.natDegree := by
  obtain ⟨S,he⟩ := hd
  have hS := right_ne_zero_of_mul (he.symm.trans_ne hn)
  have ho := left_ne_zero_of_mul (he.symm.trans_ne hn)
  have hm' (i : I) : Link.knot (frame r B V F w i)^m i ∣ S := by
    have h₁ : IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift B) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
        (fun hd => hc i (Polynomial.dvd_iff_isRoot.mp hd))
    exact h₁.pow.dvd_of_dvd_mul_left (he ▸ hm i)
  have ht := divisibility_bound hs hS m hm'
  rw [he,Polynomial.natDegree_mul ho hS,Polynomial.natDegree_pow,lift_degree]
  omega
theorem secure :
    ∃ y ∈ C₀.Δ, ∃ (T : Root C₀.P (label y)), T.Q = C₀.U.Q ∧ Sheet.lift B^2 ∣ T.R ∧
      Sheet.lift B^2 ∣ T.I₀ ∧ T.I₀ ≠ 0 := by
  have hu : C₀.Ω ∪ C₀.Φ ⊆ C₀.Δ := union_subset (filter_subset ..) (filter_subset ..)
  have hi : 0 < (C₀.Ω ∩ C₀.Φ).card := by
    have h₀ := card_le_card hu
    have h₁ := card_union_add_card_inter C₀.Ω C₀.Φ
    have h₂ := C₀.many_squares
    have h₃ := C₀.many_phases
    have h₄ := C₀.reduction
    have h₅ := C₀.lower
    have h₆ := C₀.size
    have h₇ := h.cap
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hi
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  obtain ⟨T,hT,hN,hd⟩ := C₀.paid hy₁
  obtain ⟨hy,hp⟩ := mem_filter.mp hy₂
  have hn := C₀.phase_ne hy
  rw [C₀.phase_eq T hT hN] at hp hn
  exact ⟨y,hy,T,hT,hd,hp,hn⟩
theorem height_paid : cnt C₀.q 4 + 2*B.natDegree + Link.radius C₀.U ≤ ht C₀.P-4*d₀ := by
  obtain ⟨y,hy,T,hT,hd,_,_⟩ := C₀.secure
  have hs : ∑ i, (if 4 ≤ C₀.q i then 1 else 0) = cnt C₀.q 4 := by
    simp only [cnt,Finset.card_filter]
  have hc (i : I) : Link.knot (frame r B V F w i)^(if 4 ≤ C₀.q i then 1 else 0) ∣ T.R := by
    split
    · rename_i hi
      rw [pow_one]
      exact T.trace₄ _ C₀.jet.le C₀.slope_deg.le ((pow_dvd_pow _ hi).trans (C₀.exact_order.vanish i))
    · rw [pow_zero]
      exact one_dvd _
  have h₀ := debit T.r_ne hd _ hc C₀.grid.injective (lift_clean h.sites)
  rw [hs] at h₀
  have hz := C₀.sub C₀.chosen
  have hy' := (C₀.pairs y hy).1
  have h₁ := Link.join_size h hT (C₀.match_all C₀.z hz y hy') hz hy'
  have hf : Sheet.lift (F y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe y hy') 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have he : (Sheet.lift (F y)).natDegree = a := by rw [lift_degree,h.height _ hy']
  exact (Nat.add_le_add_right h₀ _).trans (Link.radius_right h₁ hf he)
theorem triple_height : cnt C₀.q 4 + 3*B.natDegree ≤ ht C₀.P-4*d₀ := by
  have h₀ := Polynomial.natDegree_le_of_dvd C₀.denominator C₀.D.nonzero
  rw [lift_degree,← C₀.sameQ] at h₀
  have h₁ := (Link.radius_eq C₀.U).2
  have h₂ := C₀.height_paid
  omega
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzFixedMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Root
theorem local_test {A : I → Frame} {q : I → ℕ} (W : Root P (label z))
    (hh : Exact A P q) (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) :
    ∀ i, Link.knot (A i)^Root.stars (q i) ∣ W.test := by
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : stars (q i) = 6 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test_six (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : stars (q i) = 3 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : stars (q i) = 2 := by unfold stars; split_ifs; omega
    rw [he]
    exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : stars (q i) = 0 := by unfold stars; split_ifs; omega
    rw [he,pow_zero]
    exact one_dvd _
theorem moment_paid :
    2*cnt C₀.q 3 + cnt C₀.q 4 + 3*cnt C₀.q 5 + 6*B.natDegree ≤
    3*d₀ + 3*(ht C₀.P-4*d₀) := by
  obtain ⟨y,hy,T,hT,hd,hp,hn⟩ := C₀.secure
  have hh : Sheet.lift B ^ 6 ∣ T.test := by
    rw [show 6=2*2+2 by decide,pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hp
  unfold cnt
  rw [← Root.star_sum]
  exact (debit (T.test_ne hn) hh _ (local_test T C₀.exact_order C₀.jet C₀.slope_deg.le)
    C₀.grid.injective (lift_clean h.sites)).trans (T.degree_test (quartic_ht C₀.jet))
theorem local_flow {A : Frame} {n : ℕ} (W : Root P (label z)) (T : Root P (label y))
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hh : xVar^n ∣ A.shift P) (hg : ¬ W.Good A → ¬ T.Good A) :
    Link.knot A ^ charge n ∣ T.R^4 * Link.force W := by
  have hd (h₀ : 4 ≤ n) := (pow_dvd_pow _ h₀).trans hh
  have hr (h₀ : 4 ≤ n) : Link.knot A ∣ T.R := T.trace₄ A hu hv (hd h₀)
  by_cases h₅ : 5 ≤ n
  · have he : charge n = 8 := by unfold charge; split_ifs <;> omega
    rw [he]
    by_cases h₀ : W.Good A
    · rw [show 8=4+4 by decide,pow_add]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (hr (by omega)) _)
        (Link.force_good W hu hv h₀ (hd (by omega)))
    have ht := T.irregular A hu hv (A.tip_dvd₅ hv ((pow_dvd_pow _ h₅).trans hh)) (hg h₀)
    rw [show 8=2*4 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _
  by_cases h₄ : 4 ≤ n
  · have he : charge n = 4 := by unfold charge; split_ifs <;> omega
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hr h₄) _) _
  by_cases h₃ : 3 ≤ n
  · have he : charge n = 3 := by unfold charge; split_ifs; omega
    rw [he]
    have ht := (pow_dvd_pow _ h₃).trans hh
    by_cases h₀ : W.Good A
    · exact dvd_mul_of_dvd_right (Link.force_good W hu hv h₀ ht) _
    have hx := T.irregular A hu hv (A.tip_dvd₃ hv ht) (hg h₀)
    rw [pow_one] at hx
    exact (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _)
  · have he : charge n = 0 := by unfold charge; split_ifs; omega
    rw [he,pow_zero]
    exact one_dvd _
theorem flow_paid :
    3*cnt C₀.q 3 + cnt C₀.q 4 + 4*cnt C₀.q 5 + 8*B.natDegree ≤
    4*d₀ + 5*(ht C₀.P-4*d₀) := by
  obtain ⟨y,hy,T,hT,hd,_,_⟩ := C₀.secure
  have hz := C₀.sub C₀.chosen
  have hy' := (C₀.pairs y hy).1
  have hw := C₀.match_all C₀.z hz y hy'
  have h₁ := Link.join_size h hT hw hz hy'
  have hf : Sheet.lift (F y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe y hy') 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have he : (Sheet.lift (F y)).natDegree = a := by rw [lift_degree,h.height _ hy']
  have ht : T.R.natDegree + Link.radius C₀.U ≤ ht C₀.P-4*d₀ :=
    Link.radius_right h₁ hf he
  have hq := C₀.force
  rw [Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
  have hn := mul_ne_zero (pow_ne_zero 4 T.r_ne) (right_ne_zero_of_mul hq)
  have hh : Sheet.lift B ^ 8 ∣ T.R^4 * Link.force C₀.U := by
    rw [show 8=2*4 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
  unfold cnt
  rw [← Root.charge_sum]
  refine (debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
  · intro i
    refine local_flow C₀.U T C₀.jet.le C₀.slope_deg.le (C₀.exact_order.vanish i) ?_
    have hl : IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F y)) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
        (fun hd => lift_clean (h.safe y hy') i (Polynomial.dvd_iff_isRoot.mp hd))
    have hb := Link.back (Link.at_join h hT hw i) (Link.base_at h hT hw i) hl
    exact hb
  · exact (Link.deg_mul (Link.deg_pow (le_refl _) 4)
      (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzProjectGap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
abbrev Window (l r : ℕ) := Fin 5 × Fin 2 × Fin l × Fin r
def exp (k : ℕ) (i : Window l r) : Exp :=
  vector i.1.val i.2.1.val i.2.2.1.val (k+i.2.2.2.val)
def block (P : Panel) (l r k : ℕ) : Polynomial.degreeLT L k →ₗ[L] (Window l r → L) where
  toFun a i := (zp a.val * P).coeff (exp k i)
  map_add' a b := by
    funext i
    simp only [Submodule.coe_add,map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Pi.add_apply]
  map_smul' c a := by
    funext i
    simp only [Submodule.coe_smul_of_tower,RingHom.id_apply,Pi.smul_apply]
    rw [← Polynomial.C_mul',map_mul,zp_C,mul_assoc,C_mul',coeff_smul]
theorem gap (P : Panel) (hk : 5*(2*(l*r)) < k) :
    ∃ A : Polynomial L, A ≠ 0 ∧ A.natDegree < k ∧
      ∀ i : Window l r, (zp A * P).coeff (exp k i) = 0 := by
  have hd : finrank L (Window l r → L) < finrank L (Polynomial.degreeLT L k) := by
    rw [(Polynomial.degreeLTEquiv L k).finrank_eq,finrank_pi,finrank_pi]
    simpa only [Window,Fintype.card_prod,Fintype.card_fin] using hk
  obtain ⟨a,ha,hna⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := block P l r k) hd)
  have hn : a.val ≠ 0 := fun hh => hna (Subtype.ext hh)
  exact ⟨a.val,hn,(Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    (Polynomial.mem_degreeLT.mp a.property),fun i => congrFun (LinearMap.mem_ker.mp ha) i⟩
theorem zp_ne {A : Polynomial L} (ha : A ≠ 0) : zp A ≠ 0 := by
  intro he
  apply ha
  apply Polynomial.funext
  intro z
  have hx := insert_zp 0 0 z A
  rw [he,map_zero] at hx
  rw [Polynomial.eval_zero]
  exact Polynomial.C_eq_zero.mp hx.symm
theorem zp_caps (A : Polynomial L) :
    jdeg (zp A) = 0 ∧ degreeOf 1 (zp A) = 0 ∧ ht (zp A) = 0 := by
  refine ⟨zp_jdeg _,Nat.eq_zero_of_le_zero ((degree1 _).trans (zp_jdeg A).le),?_⟩
  exact zp_wt _ (by decide) _
theorem blank (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : ht P < l)
    {A : Polynomial L} (hc : ∀ i : Window l r, (zp A * P).coeff (exp k i) = 0)
    (hd : d ∈ (zp A * P).support) : d 3 < k ∨ k+r ≤ d 3 := by
  by_contra! he
  obtain ⟨h₀,h₁,h₂⟩ := zp_caps A
  have h₃ := (le_degreeOf_of_mem_support 0 hd).trans ((degree0 _).trans
    (show jdeg (zp A*P) ≤ 4 from (weightedTotalDegree_mul_le ..).trans
      (show jdeg (zp A)+jdeg P ≤ 4 by omega)))
  have h₄ := (le_degreeOf_of_mem_support 1 hd).trans ((degreeOf_mul_le ..).trans
    (show degreeOf 1 (zp A)+degreeOf 1 P ≤ 1 by omega))
  have h₅ := (height_index hd).trans_lt ((weightedTotalDegree_mul_le ..).trans_lt
    (show ht (zp A)+ht P < l by omega))
  unfold grade at h₅
  let i : Window l r :=
    (⟨d 0,by omega⟩,⟨d 1,by omega⟩,⟨d 2,by omega⟩,⟨d 3-k,by omega⟩)
  have ei : exp k i = d := by
    dsimp only [exp,i]
    rw [Nat.add_sub_of_le he.1,← vector_repr d]
  exact (mem_support_iff.mp hd) (ei ▸ hc i)
end Projection
end Pressure
end Quartz72
end
end

/- QuartzProjectCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
def part (P : Panel) (s : Exp → Prop) : Panel :=
  ∑ d ∈ P.support.filter s, monomial d (P.coeff d)
theorem slice_mem {s : Exp → Prop} (hd : d ∈ (part P s).support) : d ∈ P.support ∧ s d := by
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  rw [support_monomial] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · rw [mem_singleton.mp hm]
    exact mem_filter.mp he
theorem parts (P : Panel) (s : Exp → Prop) :
    P = part P s + part P (fun d => ¬ s d) := by
  rw [part,part,sum_filter_add_sum_filter_not]
  exact P.as_sum
theorem zdiv : zVar^n ∣ P ↔ ∀ d ∈ P.support, n ≤ d 3 := by
  constructor
  · rintro ⟨Q,rfl⟩ d hd
    obtain ⟨a,ha,b,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [zVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
    rw [ha,Finsupp.add_apply,Finsupp.single_eq_same]
    exact Nat.le_add_right ..
  · intro h
    rw [P.as_sum]
    refine Finset.dvd_sum fun d hd => ?_
    rw [monomial4]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (h d hd)) _) _
theorem zsmall (hk : 0 < k) :
    degreeOf 3 (part P (fun d => d 3 < k)) < k := by
  have h : degreeOf 3 (part P (fun d => d 3 < k)) ≤ k-1 := by
    apply degreeOf_le_iff.mpr
    intro d hd
    have hd' : d 3 < k := (slice_mem hd).2
    omega
  omega
theorem sub_caps (hs : Q.support ⊆ P.support) :
    ht Q ≤ ht P ∧ jdeg Q ≤ jdeg P ∧ degreeOf 1 Q ≤ degreeOf 1 P ∧
    degreeOf 3 Q ≤ degreeOf 3 P := by
  exact ⟨ht_le.mpr fun _ hd => height_index (hs hd),jdeg_le.mpr fun _ hd => jdeg_index (hs hd),
    degreeOf_le_iff.mpr fun _ hd => le_degreeOf_of_mem_support _ (hs hd),
    degreeOf_le_iff.mpr fun _ hd => le_degreeOf_of_mem_support _ (hs hd)⟩
theorem cut (hk : 0 < k) (hb : ∀ d ∈ P.support, d 3 < k ∨ k+r ≤ d 3) :
    ∃ R Q, P = R + zVar^(k+r)*Q ∧ degreeOf 3 R < k ∧
    R.support ⊆ P.support ∧ (zVar^(k+r)*Q).support ⊆ P.support := by
  let s := fun d : Exp => d 3 < k
  have hh : zVar^(k+r) ∣ part P (fun d => ¬ s d) := by
    refine zdiv.mpr fun d hd => ?_
    exact (hb d (slice_mem hd).1).resolve_left (slice_mem hd).2
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨part P s,Q,?_,zsmall hk,fun _ hd => (slice_mem hd).1,?_⟩
  · rw [← hQ]
    exact parts _ _
  rw [← hQ]
  exact fun _ hd => (slice_mem hd).1
end Projection
end Pressure
end Quartz72
end
end

/- QuartzProjectContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
theorem seed_scale (P : Panel) : degreeOf 3 (scale P) ≤ degreeOf 3 P := by
  rw [← weightedTotalDegree_piSingle]
  unfold scale
  apply wt_subst
  intro d hd
  let w : Fin 4 → ℕ := Pi.single 3 1
  have hs : weightedTotalDegree w (xVar*uVar) ≤ 0 := by
    refine (weightedTotalDegree_mul_le ..).trans ?_
    rw [wt_var,wt_var]
    decide
  have hv : weightedTotalDegree w (uVar+xVar*vVar) ≤ 0 := by
    refine (wt_add ..).trans (max_le ?_ ((weightedTotalDegree_mul_le ..).trans ?_))
    · rw [wt_var]; decide
    · rw [wt_var,wt_var]; decide
  change d 0*weightedTotalDegree w (xVar*uVar) + d 1*weightedTotalDegree w (uVar+xVar*vVar) +
    d 2*weightedTotalDegree w xVar + d 3*weightedTotalDegree w zVar ≤ degreeOf 3 P
  rw [Nat.eq_zero_of_le_zero hs,Nat.eq_zero_of_le_zero hv,wt_var,wt_var]
  simpa [w] using (le_degreeOf_of_mem_support 3 hd)
theorem divide_split (hn : xVar^n ∣ P+zVar^k*Q) (he : degreeOf 3 P < k) :
    xVar^n ∣ Q := by
  have hh : xVar^n ∣ zVar^k*Q := by
    refine divide_iff.mpr fun d hd => ?_
    have hm : d ∉ P.support := fun hh => he.not_ge
      ((zdiv.mp (dvd_mul_right ..) _ hd).trans (le_degreeOf_of_mem_support 3 hh))
    apply divide_iff.mp hn
    rw [add_comm]
    exact support_sdiff_support_subset_support_add _ _ (mem_sdiff.mpr ⟨hd,hm⟩)
  have hz : ¬ xVar^(0+1) ∣ zVar^k := by
    rw [pow_one]
    intro hd
    have h := deg_dvd 2 hd (pow_ne_zero k (X_ne_zero _))
    rw [xVar,zVar,degreeOf_X_self,degreeOf_pow_eq _ _ _ (X_ne_zero _)] at h
    simp [degreeOf_X] at h
  exact divide_product (n := 0) (m := n) (by rw [pow_zero]; exact one_dvd _) hz hh
theorem inherits {b : Polynomial L} (h : zp b * P = R + zVar^(k+4)*Q)
    (he : degreeOf 3 R < k) (hj : jdeg R ≤ 4) (A : Frame)
    (hd : xVar^n ∣ A.shift P) : xVar^n ∣ A.shift Q := by
  have hh := congrArg A.shift h
  rw [map_mul,map_add,map_mul,map_pow,A.shift_z] at hh
  have hl := dvd_mul_of_dvd_right hd (A.shift (zp b))
  rw [hh] at hl
  refine divide_split hl ?_
  rw [A.shift_scale]
  exact (seed_scale _).trans_lt ((A.move_seed _).trans_lt (by omega))
end Projection
end Pressure
end Quartz72
end
end

/- QuartzProjectLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
structure Companion (P : Panel) where
  Q : Panel
  independent : ¬ P ∣ Q
  jet : jdeg Q ≤ 4
  slope : degreeOf 1 Q ≤ 1
  seed : degreeOf 3 Q < degreeOf 3 P
  height : ht Q ≤ ht P
  contact : ∀ (A : Frame) (n : ℕ), xVar^n ∣ A.shift P → xVar^n ∣ A.shift Q
theorem companion (hn : P ≠ 0) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hh : ht P < 900001) (he : 40000004 ≤ degreeOf 3 P) :
    Nonempty (Companion P) := by
  obtain ⟨b,hb,hl,hg⟩ := gap P (l := 900001) (r := 4) (k := 40000000) (by decide)
  have h₀ : zp b * P ≠ 0 := mul_ne_zero (zp_ne hb) hn
  have hd : ∀ d ∈ (zp b*P).support, d 3 < 40000000 ∨ 40000000+4 ≤ d 3 := fun _ => blank hu hv hh hg
  obtain ⟨R,Q,hq,hR,h₁,h₂⟩ := cut (by decide : 0 < 40000000) hd
  obtain ⟨hr,hr',hrv,hrs⟩ := sub_caps h₁
  obtain ⟨htt,hj,hv',hs⟩ := sub_caps h₂
  obtain ⟨h₃,h₄,h₅⟩ := zp_caps b
  have hj' : jdeg (zp b * P) = jdeg P := by
    rw [jdeg,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₃,zero_add]
    rfl
  have ht' : ht (zp b * P) = ht P := by
    rw [ht,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₅,zero_add]
    rfl
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at hq
    rw [← hq,degreeOf_mul_eq (zp_ne hb) hn] at hR
    omega
  have hd' : degreeOf 3 Q < degreeOf 3 P := by
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (zp_ne hb) hn,
      degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
    have hs' := zp_degree b
    omega
  have hpn : zVar^(40000000+4)*Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
  refine ⟨⟨Q,fun hd => hd'.not_ge (deg_dvd 3 hd hQ),?_,?_,hd',?_,?_⟩⟩
  · have hs : jdeg Q ≤ jdeg (zVar^(40000000+4)*Q) := by
      rw [jdeg,jdeg,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (hj.trans (hj'.le.trans hu))
  · exact (deg_dvd 1 (dvd_mul_left ..) hpn).trans
      (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
  · have hs : ht Q ≤ ht (zVar^(40000000+4)*Q) := by
      rw [ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (htt.trans ht'.le)
  · exact fun A _ => inherits hq hR (hr'.trans (hj'.le.trans hu)) A
end Projection
end Pressure
end Quartz72
end
end

/- QuartzIntersect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H J : Law} {i : Fin 4} {d : Exp4} {x y u v s q D E : ℕ}
theorem Input.pair (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hir : Irreducible H)
    (hv : degreeOf 1 H = 1) (hw : degreeOf 1 J ≤ 1) (hnd : ¬ H ∣ J)
    (hx : jetDegree H ≤ x) (hy : jetDegree J ≤ y)
    (hp : 1 ≤ x) (hq : 1 ≤ y) (hD : x + y - 1 ≤ D) (hlo : 2 ≤ D) (hhi : D ≤ 448)
    (hm : degreeOf 2 H + degreeOf 2 J < p) (he : seedDegree H + seedDegree J ≤ E)
    (hH : Counts g Γ H) (hJ : Counts g Γ J) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E :=
  h.value_small hΓ (eliminate_ne hir hv hnd) ((eliminate_degree0 hx hy hp hq).trans hD)
    (eliminate_omit hv.le hw) ((eliminate_degree H J 2).trans_lt hm)
    ((eliminate_height H J).trans he) hlo hhi (eliminate_counts hH hJ)
theorem Input.critical (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hir : Irreducible H)
    (hv : degreeOf 1 H = 1) (hp : 0 < degreeOf i H) (hq : degreeOf i H < p)
    (hx : jetDegree H ≤ x) (hlo : 2 ≤ x) (hhi : x ≤ 224)
    (hm : 2 * degreeOf 2 H < p) (he : seedDegree H ≤ E)
    (hH : Counts g Γ H) (hJ : Counts g Γ (pderiv i H)) :
    10000 * Γ.card ≤ 10000 * (2*x-1) + 10000 * (2*E) + 89000 * (2*x-2) * (2*E) := by
  rw [show 2*x-2 = (2*x-1)-1 by omega]
  refine h.pair hΓ hir hv ((degreeOf_pderiv_le ..).trans hv.le) (pderiv_proper hp hq)
    hx ((jetDegree_pderiv ..).trans hx) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_ ?_ hH hJ
  · have := degreeOf_pderiv_le i 2 H
    omega
  · have h' : seedDegree (pderiv i H) ≤ seedDegree H :=
      Nat.add_le_add (degreeOf_pderiv_le ..) (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))
    omega
theorem Input.critical_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hp : 0 < degreeOf i H) (hq : degreeOf i H < p)
    (hx : jetDegree H ≤ 6) (hm : degreeOf 2 H ≤ 30000) (he : degreeOf 3 H ≤ 30)
    (hH : Counts g Γ H) (hJ : Counts g Γ (pderiv i H)) :
    Γ.card ≤ 12*10^12 := by
  have h' := h.critical hΓ hir hv hp hq hx (by decide) (by decide)
    (by unfold Soft.Twist.p; omega) (E := 30000 + p * 30)
    (Nat.add_le_add hm (Nat.mul_le_mul_left _ he)) hH hJ
  unfold Soft.Twist.p at h'
  omega
theorem Input.critical_slope (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hv : degreeOf 1 H = 1) (hx : jetDegree H ≤ x) (hlo : 2 ≤ D)
    (hhi : D ≤ 448) (hx' : x ≤ D+1) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E)
    (hJ : Counts g Γ (pderiv 1 H)) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E := by
  refine h.value_small hΓ (pderiv_ne (i := 1) (by omega) (by rw [hv]; decide))
    ((slope_degree H).trans (by omega)) (slope_omit hv.le)
    ((degreeOf_pderiv_le ..).trans_lt hm) ?_ hlo hhi hJ
  exact (Nat.add_le_add (degreeOf_pderiv_le ..)
    (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))).trans he
end Quartz72
end
end

/- QuartzProjectShort -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {H : Law} {f : Decoders}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem short_price (h : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hh : Irreducible H) (hv : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (hu : jetDegree H ≤ 4)
    (ha : degreeOf 2 H ≤ 450000) (hs : seedDegree H ≤ E)
    (he : 2130706434 ≤ E) (hc : Counts g Γ H)
    (hn : P ≠ 0) (hv' : degreeOf 1 P ≤ 1)
    (hj : jdeg P ≤ 4) (hm : degreeOf 3 P < 1000000000)
    (hf : Solves (raw f) Γ P) : Γ.card ≤ 110*E := by
  have ht := bank_transfer h ho
  have hb := ht.toBase
  have hl := hb.base_linear
  let J := (bank B V F w).map2.lift (jdeg P+degreeOf 1 P) P
  have hd : degreeOf 3 J ≤ 1000000004 :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (by omega)
  have hvJ := (place_deg₁ J).trans ((hl.slope _ P).trans hv')
  have huJ := (place_jdeg J).trans ((hl.jet _ P).trans hj)
  have hsJ := (place_seed J).trans hd
  have hnd : ¬ H ∣ place J := by
    intro hd
    obtain ⟨Q,hQ⟩ := hd
    have hn' : place J ≠ 0 := place_ne (hb.lift_ne hn le_rfl)
    have hs' : degreeOf 3 H ≤ degreeOf 3 (place J) := by
      rw [hQ] at hn' ⊢
      rw [degreeOf_mul_eq hh.ne_zero (right_ne_zero_of_mul hn')]
      exact Nat.le_add_right ..
    rw [place_deg₃] at hs'
    omega
  have hd' : degreeOf 2 H + degreeOf 2 (place J) < p := by
    unfold seedDegree at hsJ
    unfold Soft.Twist.p
    omega
  have hc' := h.pair hΓ hh hv hvJ hnd hu huJ (D := 7) (E := 2*E)
    (by decide) (by decide) (by decide) (by decide) (by decide) hd'
    (by omega) hc (place_count (ht.back hΓ hf))
  omega
def Tall (h : Input r g t B V F a w) (E : ℕ) : Prop :=
  ∀ C : Fixed h E, 1000000000 ≤ degreeOf 3 C.P → False
theorem Fixed.long {h : Input r g t B V F a w} (C : Fixed h E)
    (hs : 1000000000 ≤ degreeOf 3 C.P) : Nonempty (Projection.Companion C.P) := by
  refine Projection.companion C.irr.ne_zero C.jet.le C.slope_deg.le ?_ (by omega)
  have ht := C.ordered
  have ht₁ := cnt_le C.q 3
  have ht₂ := cnt_le C.q 4
  have ht₃ := cnt_le C.q 5
  unfold sites d₀ at *
  omega
end Shared
end Axis
end Pressure
end Quartz72
end
end

end

-- Source module RevisedSky076
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzProjectLoan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
variable {A : I → Frame} {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
def Allowed (A : I → Frame) (P : Panel) (u : Polynomial L) (z : L) (m : I → ℕ) : Prop :=
  ∀ i, ∃ D : Frame, D.α = (A i).α ∧ D.hit u z ∧ xVar^(m i) ∣ D.shift P
def Loan (A : I → Frame) (P : Panel) (u : Polynomial L) (z : L) : Prop :=
  ∀ (m : I → ℕ), Allowed A P u z m → ∑ i, m i ≤ ht P
theorem Companion.loan (J : Companion P) (hg : GridData A f Γ) {z : K} (hz : z ∈ Γ)
    (hn : sample (f z) (label z) J.Q ≠ 0) : Loan A P (f z) (label z) := by
  intro m hm
  refine (degree_floor hg.injective (hg.degree z hz) hn m ?_).trans J.height
  intro i
  obtain ⟨D,hd,hu,hh⟩ := hm i
  rw [← hd]
  exact D.contact_at hu (J.contact D _ hh)
theorem Companion.charge (J : Companion P) (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hp : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hE : 2130706434 ≤ E) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 109*E ∧ ∀ z ∈ Δ, Loan A P (f z) (label z) := by
  let Ω := Γ.filter fun z => sample (f z) (label z) J.Q = 0
  let Δ := Γ.filter fun z => ¬sample (f z) (label z) J.Q = 0
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hs : Ω.card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  refine ⟨Δ,hΔ,?_,fun z hz => J.loan hg (hΔ hz) (mem_filter.mp hz).2⟩
  have hd := (cancel_seed P J.slope).trans
    (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
  have hc := hg.values hΩ (cancel_ne hi hv J.slope J.independent)
    (cancel_low hv.le _ _) (cancel_degree₄ hu.le J.jet J.slope) hd
    (by decide) (by decide) (fun z hz =>
      cancel_zero J.slope (hp z (hΩ hz)) (mem_filter.mp hz).2)
  omega
theorem Allowed.zero (A : Frame) (P : Panel) (u : Polynomial L) (z : L) :
    ∃ D : Frame, D.α = A.α ∧ D.hit u z ∧ xVar^0 ∣ D.shift P := by
  exact ⟨⟨A.α,u.eval A.α,0⟩,rfl,by simp [Frame.hit,Frame.c],by rw [pow_zero]; exact one_dvd _⟩
end Projection
end Pressure
end Quartz72
end
end

/- QuartzAlternateOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
structure Branch (P : Panel) (A D : Frame) : Prop where
  ready : Ready (A.move P)
  same : D.α = A.α
  root : ∀ z : L, (top (A.move P)).eval z * (D.c z - A.c z) = (line (A.move P)).eval z
  active : line (A.move P) ≠ 0
theorem Branch.hit (b : Branch P A D) {u : Polynomial L}
    (hs : sample u z P = 0) (hm : ¬ A.hit u z) (hn : (line (A.move P)).eval z ≠ 0) :
    D.hit u z := by
  have ht := residual_root b.ready hs hm
  have he := left_ne_zero_of_mul (ht.trans_ne hn)
  rw [Frame.hit,b.same]
  exact sub_left_inj.mp (mul_left_cancel₀ he (ht.trans (b.root z).symm))
theorem Branch.pulse (b : Branch P A D) (h : xVar^(n+1+1) ∣ D.shift P)
    (hn : (line (A.move P)).eval z ≠ 0) :
    (line (A.move P)).eval z +
      ((line (A.move P)).eval z + (turn (A.move P)).eval z*(D.c z-A.c z))*
        ((n:L)+1) = 0 := by
  let v := Polynomial.C (D.c z)
  let u := v + (Polynomial.X-Polynomial.C D.α)^(n+1)
  have hu : D.hit u z := by simp [Frame.hit,u,v]
  have hv : D.hit v z := Polynomial.eval_C
  have hs := Root.translate (D.contact_at hu h)
  have ht := Root.translate (D.contact_at hv h)
  rw [b.same,← moved A] at hs ht
  have hd : delta A u z - delta A v z = Polynomial.X^(n+1)*1 := by
    rw [delta,delta,sub_sub_sub_cancel_right,← map_sub,show u-v = _ from add_sub_cancel_left ..,
      Polynomial.taylor_pow,b.same,Polynomial.taylor_X_sub_C,mul_one]
  have h₀ : (delta A u z).eval 0 = D.c z-A.c z := by
    rw [delta_zero,← b.same,show u.eval D.α = D.c z from hu]
  have hl := b.root z
  rw [← h₀] at hl
  have hx := obstruction b.ready hd hs ht (right_ne_zero_of_mul (hl.trans_ne hn))
    (by simp) hl
  rw [mul_comm,hl,h₀] at hx
  exact hx
theorem Branch.upper (b : Branch P A D) : ¬ xVar^3 ∣ D.shift P := by
  intro h
  obtain ⟨z,hz⟩ : ∃ z : L, (line (A.move P)).eval z ≠ 0 := by
    by_contra! h
    exact b.active (Polynomial.funext fun z => by rw [h,Polynomial.eval_zero])
  have h₀ := b.pulse (n := 0) ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans h) hz
  have h₁ := b.pulse (n := 1) h hz
  push_cast at h₀ h₁
  apply hz
  linear_combination 2*h₀-h₁
end Alternate
end Pressure
end Quartz72
end
end

/- QuartzAlternate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
def zeroX : Panel →ₐ[L] Panel := bind₁ ![uVar,vVar,0,zVar]
theorem remainder (P : Panel) : xVar ∣ P-zeroX P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [zeroX]
  | add P Q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P i hp =>
    rw [map_mul]
    have ht : xVar ∣ MvPolynomial.X i - zeroX (MvPolynomial.X i) := by
      fin_cases i <;> simp [zeroX,uVar,vVar,xVar,zVar]
    rw [show P*MvPolynomial.X i-zeroX P*zeroX (MvPolynomial.X i) =
      (P-zeroX P)*MvPolynomial.X i + zeroX P*(MvPolynomial.X i-zeroX (MvPolynomial.X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ht _)
theorem Branch.translate (b : Branch P A D) (u : Fin 4 → L) :
    eval u (zeroX (D.shift P)) =
      (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0))
        (u 3) (A.move P)).eval 0 := by
  let l := ((eval u).comp zeroX.toRingHom).comp D.shift.toRingHom
  let r := ((Polynomial.evalRingHom 0).comp
    (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0)) (u 3))).comp A.move.toRingHom
  have he : l = r := by
    apply ringHom_ext
    · intro a
      simp [l,r,zeroX,insert_C]
    · intro i
      fin_cases i
      · change eval u (zeroX (D.shift uVar)) =
          (insert _ _ _ (A.move uVar)).eval 0
        rw [Frame.move_u,map_add,insert_U,Frame.insert_center,Frame.shift_u,
          Frame.center,Frame.c,Frame.c]
        simp [zeroX,uVar,vVar,xVar,zVar]
      · change eval u (zeroX (D.shift vVar)) =
          (insert _ _ _ (A.move vVar)).eval 0
        rw [Frame.move_v,insert_V,Frame.shift_v]
        simp [zeroX,uVar,vVar,xVar,zVar]
      · change eval u (zeroX (D.shift xVar)) =
          (insert _ _ _ (A.move xVar)).eval 0
        rw [Frame.move_x,map_add,insert_X,insert_C,Frame.shift_x,b.same]
        simp [zeroX,uVar,vVar,xVar,zVar]
      · change eval u (zeroX (D.shift zVar)) =
          (insert _ _ _ (A.move zVar)).eval 0
        rw [Frame.move_z,insert_Z,Frame.shift_z]
        simp [zeroX,uVar,vVar,xVar,zVar]
  exact DFunLike.congr_fun he P
theorem Branch.lower (b : Branch P A D) : xVar^1 ∣ D.shift P := by
  have hh : zeroX (D.shift P) = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [b.translate,b.ready.value,Polynomial.eval_C,b.root,sub_self,mul_zero,map_zero]
  have hr := remainder (D.shift P)
  rwa [pow_one,← sub_zero (D.shift P),← hh]
theorem Branch.exact (b : Branch P A D) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 ∧ xVar^n ∣ D.shift P ∧ ¬ xVar^(n+1) ∣ D.shift P := by
  by_cases h : xVar^2 ∣ D.shift P
  · exact ⟨2,by decide,by decide,h,b.upper⟩
  · exact ⟨1,by decide,by decide,b.lower,h⟩
end Alternate
end Pressure
end Quartz72
end
end

/- QuartzAlternateLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
theorem leading (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) :
    W.R.derivative.eval A.α * W.Q.eval A.α = 6*(turn (A.move P)).eval z ∧
    W.R.derivative.eval A.α * W.N.eval A.α =
        2*(line (A.move P)).eval z - 6*(turn (A.move P)).eval z*A.c z := by
  have hr : W.R.eval A.α = 0 := Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
  have he (u : Polynomial L) := tip_derivative W hu hv h u
  simp only [W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    hr,zero_mul,add_zero,Root.adjust] at he
  have h₀ := he 0
  have h₁ := he 1
  rw [Polynomial.eval_zero] at h₀
  rw [Polynomial.eval_one] at h₁
  constructor
  · linear_combination h₁ - h₀
  · linear_combination h₀
theorem fits (W : Root P z) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) (h : Ready (A.move P)) :
    W.Q.eval A.α * (line (A.move P)).eval z =
      3*(turn (A.move P)).eval z * (W.N.eval A.α + W.Q.eval A.α*A.c z) := by
  obtain ⟨h₁,h₂⟩ := leading W hu hv ht h
  apply mul_left_cancel₀ Rigid.double_nz
  linear_combination W.N.eval A.α*h₁ - W.Q.eval A.α*h₂
theorem many_zero {Δ : Finset K} {s : Polynomial L}
    (hh : s.natDegree < Δ.card) (hs : ∀ y ∈ Δ, s.eval (label y) = 0) : s = 0 := by
  by_contra hn
  have hd : Δ.image label ⊆ s.roots.toFinset := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hs _ hx))
  have hc := (card_le_card hd).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' s))
  rw [card_image_of_injective _ label.injective] at hc
  exact hh.not_ge hc
end Alternate
end Pressure
end Quartz72
end
end

/- QuartzAlternateFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Alternate
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Axis.Shared (Fixed)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {h : Input r g t B V F a w} {E : ℕ} (C₀ : Fixed h E)
theorem derived (hs : turn (A.move C₀.P) ≠ 0)
    (ht : xVar^4 ∣ A.shift C₀.P) :
    C₀.D.Q.eval A.α ≠ 0 := by
  intro hz
  apply hs
  apply many_zero (Δ := C₀.Δ)
  · have hr := C₀.reduction
    have hd := C₀.size
    have he := C₀.lower
    exact (Apex.face_degree ..).trans_lt ((A.move_seed _).trans_lt
      ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
  · intro y hy
    obtain ⟨_,_,T,_,hs,_,_⟩ := C₀.pairs y hy
    have ht' := (leading T C₀.jet.le C₀.slope_deg.le ht
      (ready C₀.irr C₀.jet.le C₀.slope_deg ht)).1
    rw [hs,C₀.sameQ,hz,mul_zero,eq_comm] at ht'
    exact (mul_eq_zero.mp ht').resolve_left Rigid.six_nz
def other (A : Frame) (c : L) : Frame :=
  ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α + A.c₀),
    A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α + A.c₁)⟩
theorem other_at (z c : L) (hs : C₀.D.Q.eval A.α ≠ 0) :
    C₀.D.Q.eval A.α * ((other C₀ A c).c z - A.c z) =
      3*c*((C₀.D.N z).eval A.α + C₀.D.Q.eval A.α*A.c z) := by
  rw [C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C]
  simp only [other,Frame.c]
  field_simp
  ring
theorem branch (ht : xVar^4 ∣ A.shift C₀.P)
    (hk : line (A.move C₀.P) ≠ 0) (hv : top (A.move C₀.P) ≠ 0)
    {c : L} (hn : c ≠ 0)
    (hc : turn (A.move C₀.P) = Polynomial.C c * top (A.move C₀.P)) :
    Branch C₀.P A (other C₀ A c) := by
  have hh := ready C₀.irr C₀.jet.le C₀.slope_deg ht
  have hs := derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
  let D := other C₀ A c
  let R := Polynomial.C (D.c₀-A.c₀) + Polynomial.C (D.c₁-A.c₁) * Polynomial.X
  have hd : R.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le
    (by simp) (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,Polynomial.natDegree_X]))
  have he (z : L) : R.eval z = D.c z - A.c z := by
    simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Frame.c]
    ring
  refine ⟨hh,rfl,?_,hk⟩
  have hzero : top (A.move C₀.P)*R - line (A.move C₀.P) = 0 := by
    apply many_zero (Δ := C₀.Δ)
    · have hr := C₀.reduction
      have hl := C₀.size
      have hE := C₀.lower
      have hm := (A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
      have hv' := (Apex.face_degree (A.move C₀.P) 4 0 0).trans hm
      have hk' := (Apex.face_degree (A.move C₀.P) 2 1 1).trans hm
      unfold top line
      exact (Polynomial.natDegree_sub_le ..).trans_lt
        (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
    · intro y hy
      obtain ⟨_,_,T,hT,hQ,_,_⟩ := C₀.pairs y hy
      have hp := fits T C₀.jet.le C₀.slope_deg.le ht hh
      rw [hT,hQ,C₀.sameQ,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
      rw [Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
      apply mul_left_cancel₀ hs
      change _ * (_*((other C₀ A c).c _ - _)) = _
      linear_combination (top (A.move C₀.P)).eval (label y) * other_at C₀ (label y) c hs - hp
  intro z
  have hp := congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
  rw [Polynomial.eval_mul,he] at hp
  exact hp
end Alternate
end Pressure
end Quartz72
end
end

/- QuartzPulseDifference -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
variable {u v d : Polynomial L} {g : ℕ}
def mode (P : Panel) (i : ℕ) :=
  Polynomial.C ((i:L)+1)*top P + Polynomial.C (i:L)*turn P
theorem mode_at (P : Panel) (i : ℕ) (z : L) :
    (mode P i).eval z = ((i:L)+1)*(top P).eval z + (i:L)*(turn P).eval z := by
  rw [mode,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C]
theorem principal (h : Ready P) (hu : u-v = Polynomial.X^(n+1)*d)
    (hl : (top P).eval z*u.eval 0 = (line P).eval z) :
    (sample u z P).coeff (n+1) - (sample v z P).coeff (n+1) =
      d.eval 0 * (u.eval 0)^3 * (mode P (n+1)).eval z := by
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
  have he : (sample u z P-sample v z P -
      Polynomial.X*((small P z u-small P z v) + (ramp P z u-ramp P z v)*v.derivative)) -
      Polynomial.X^2*(sample u z Q-sample v z Q) =
      Polynomial.X^(n+1) * (d*difference P z u v + ramp P z u*leading n d) := by
    simp only [sample]
    rw [hQ u u.derivative,hQ v v.derivative]
    rw [pow_succ]
    linear_combination lower_diff P z u v + difference P z u v*hu +
      Polynomial.X*ramp P z u*hh
  have hc (p : Polynomial L) (hp : Polynomial.X^(n+1+1) ∣ p) :
      p.coeff (n+1) = 0 := Polynomial.X_pow_dvd_iff.mp hp _ (by omega)
  have he' := congrArg (fun p : Polynomial L => p.coeff (n+1)) he
  simp only [Polynomial.coeff_sub,hc _ h₁,hc _ h₂,sub_zero,Polynomial.coeff_X_pow_mul',
    le_refl,ite_true,tsub_self,Polynomial.coeff_zero_eq_eval_zero] at he'
  have h₀ : u.eval 0 = v.eval 0 := by
    have hh := congrArg (Polynomial.eval 0) hu
    apply sub_eq_zero.mp
    simpa using hh
  rw [he',mode_at]
  simp only [difference,ramp,leading,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,← h₀,
    ← hl,Nat.cast_add,Nat.cast_one]
  ring
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseMode -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
variable {u v d : Polynomial L} {g : ℕ}
variable {E i : ℕ}
def den (P : Panel) (g : ℕ) : Polynomial L :=
  line P ^ 3 * ∏ j ∈ Icc 1 g, mode P j
def quotient (P : Panel) (g i : ℕ) : Polynomial L :=
  ∏ j ∈ (Icc 1 g).erase i, mode P j
theorem den_eq (hi : i ∈ Icc 1 g) :
    den P g = line P^3 * mode P i * quotient P g i := by
  rw [den,quotient,mul_assoc,mul_prod_erase _ _ hi]
theorem mode_degree (he : degreeOf 3 P ≤ E) (i : ℕ) : (mode P i).natDegree ≤ E := by
  refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((Apex.face_degree ..).trans he)
  · exact (Polynomial.natDegree_C_mul_le ..).trans ((Apex.face_degree ..).trans he)
theorem den_degree (he : degreeOf 3 P ≤ E) (g : ℕ) :
    (den P g).natDegree ≤ (g+3)*E := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [add_comm g,add_mul,Polynomial.natDegree_pow]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ((Apex.face_degree ..).trans he))
    ((Polynomial.natDegree_prod_le ..).trans ?_)
  simpa only [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    using sum_le_sum (s := Icc 1 g) (fun i _ => mode_degree he i)
theorem quotient_degree (he : degreeOf 3 P ≤ E) (hi : i ∈ Icc 1 g) :
    (quotient P g i).natDegree ≤ (g-1)*E := by
  refine (Polynomial.natDegree_prod_le ..).trans ?_
  simpa only [sum_const,smul_eq_mul,card_erase_of_mem hi,Nat.card_Icc,Nat.add_sub_cancel]
    using sum_le_sum (s := (Icc 1 g).erase i) (fun j _ => mode_degree he j)
theorem solved (h : Ready P) (hl : (top P).eval z*u.eval 0 = (line P).eval z)
    (hs : sample u z P = 0) (hi : i ∈ Icc 1 g) :
    (top P).eval z * (den P g).eval z * u.coeff i =
      - (quotient P g i).eval z * ((top P).eval z)^4 *
        (sample (u.erase i) z P).coeff i := by
  obtain _|n := i
  · simp at hi
  have he : u-u.erase (n+1) = Polynomial.X^(n+1)*Polynomial.C (u.coeff (n+1)) := by
    rw [sub_eq_iff_eq_add,mul_comm,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.monomial_add_erase]
  have hh := principal h he hl
  rw [hs,Polynomial.coeff_zero,zero_sub,Polynomial.eval_C] at hh
  rw [den_eq hi,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,← hl]
  linear_combination -(quotient P g (n+1)).eval z * ((top P).eval z)^4 * hh
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
structure Scale (ι : Type) where
  z : ι → L
  D : Polynomial L
  R : ℕ
  bound : D.natDegree ≤ R
namespace Scale
variable {s : Scale ι}
def Cover (s : Scale ι) (n b : ℕ) (u : ι → L) : Prop :=
  ∃ p : Polynomial L, p.natDegree ≤ n*s.R + b ∧
    ∀ i, p.eval (s.z i) = (s.D.eval (s.z i))^n * u i
theorem base (s : Scale ι) {p : Polynomial L} (hb : p.natDegree ≤ b) :
    s.Cover 0 b (fun i => p.eval (s.z i)) := by
  exact ⟨p,by simpa using hb,by simp⟩
theorem scalar (s : Scale ι) (x : L) : s.Cover 0 0 (fun _ => x) := by
  exact ⟨Polynomial.C x,by simp,by simp⟩
theorem Cover.enlarge (hu : s.Cover n b u) (hn : n ≤ m) (hb : b ≤ a) : s.Cover m a u := by
  obtain ⟨p,hp,he⟩ := hu
  refine ⟨s.D^(m-n)*p,Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [Polynomial.natDegree_pow]
    have hd := Nat.mul_le_mul_left (m-n) s.bound
    rw [Nat.sub_mul _ _ s.R] at hd
    have hm := Nat.mul_le_mul_right s.R hn
    omega
  · rw [Polynomial.eval_mul,Polynomial.eval_pow,he,← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
theorem Cover.mono (hu : s.Cover n b u) (he : ∀ i, u i = v i) : s.Cover n b v :=
  funext he ▸ hu
theorem zero (s : Scale ι) (n b : ℕ) : s.Cover n b (fun _ => 0) :=
  (s.scalar 0).enlarge (Nat.zero_le _) (Nat.zero_le _)
theorem Cover.add (hu : s.Cover n b u) (hv : s.Cover n b v) :
    s.Cover n b (fun i => u i + v i) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  refine ⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,fun i => ?_⟩
  rw [Polynomial.eval_add,he,hf,mul_add]
theorem Cover.mul (hu : s.Cover n b u) (hv : s.Cover m a v) :
    s.Cover (n+m) (b+a) (fun i => u i * v i) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  refine ⟨p*q,Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [add_mul]
    omega
  · rw [Polynomial.eval_mul,he,hf,pow_add]
    ring
theorem Cover.neg (hu : s.Cover n b u) : s.Cover n b (fun i => -u i) := by
  simpa using ((s.scalar (-1)).mul hu)
theorem Cover.pow (hu : s.Cover n b u) (j : ℕ) : s.Cover (j*n) (j*b) (fun i => u i ^ j) := by
  induction j with
  | zero => simpa using s.scalar 1
  | succ j ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hu
theorem sum {α : Type} (T : Finset α) (F : α → ι → L)
    (hu : ∀ j ∈ T, s.Cover n b (F j)) : s.Cover n b (fun i => ∑ j ∈ T, F j i) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using s.zero n b
  | @insert a T ha ih =>
    simp only [sum_insert ha]
    exact (hu a (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseSeries -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
structure Growth where
  J : ℕ
  cost : ℕ → ℕ
  super : ∀ i j, i+j ≤ J → cost i + cost j ≤ cost (i+j)
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
def Series (s : Scale ι) (c : Growth) (n b : ℕ) (F : ι → Polynomial L) : Prop :=
  ∀ j, j ≤ c.J → s.Cover (c.cost j+n) b (fun i => (F i).coeff j)
theorem Series.enlarge (hF : s.Series c n b F) (hn : n ≤ m) (hb : b ≤ a) :
    s.Series c m a F := fun j hj => (hF j hj).enlarge (Nat.add_le_add_left hn _) hb
theorem Series.mono (hF : s.Series c n b F) (he : ∀ i, F i = G i) : s.Series c n b G :=
  funext he ▸ hF
theorem const (hu : s.Cover n b u) : s.Series c n b (fun i => Polynomial.C (u i)) := by
  intro j _
  by_cases hj : j = 0
  · subst j
    simpa only [Polynomial.coeff_C_zero] using hu.enlarge (Nat.le_add_left n (c.cost 0)) le_rfl
  · simpa only [Polynomial.coeff_C,if_neg (Ne.symm hj),if_neg hj] using s.zero (c.cost j+n) b
theorem fixed (s : Scale ι) (p : Polynomial L) : s.Series c 0 0 (fun _ => p) :=
  fun j _ => (s.scalar (p.coeff j)).enlarge (Nat.zero_le _) le_rfl
theorem Series.mul (hF : s.Series c n b F) (hG : s.Series c m a G) :
    s.Series c (n+m) (b+a) (fun i => F i * G i) := by
  intro j hj
  simp only [Polynomial.coeff_mul]
  refine Scale.sum (Finset.antidiagonal j)
    (fun d i => (F i).coeff d.1 * (G i).coeff d.2) ?_
  intro d hd
  have h := Finset.mem_antidiagonal.mp hd
  have hc := c.super d.1 d.2 (h.le.trans hj)
  rw [h] at hc
  exact ((hF d.1 (by omega)).mul (hG d.2 (by omega))).enlarge (by omega) le_rfl
theorem Series.pow (hF : s.Series c n b F) (j : ℕ) :
    s.Series c (j*n) (j*b) (fun i => F i ^ j) := by
  induction j with
  | zero => simpa using s.fixed (c := c) 1
  | succ j ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul hF
theorem series_sum {α : Type} (T : Finset α) (G : α → ι → Polynomial L)
    (hu : ∀ j ∈ T, s.Series c n b (G j)) :
    s.Series c n b (fun i => ∑ j ∈ T, G j i) := by
  intro j hj
  simp only [Polynomial.finsetSum_coeff]
  exact Scale.sum T (fun d i => (G d i).coeff j) fun d hd => hu d hd j hj
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
theorem read (hU : s.Series c 0 E (fun i => Polynomial.C (a i)*F i))
    (hV : s.Series c q E (fun i => Polynomial.C (a i)*(Polynomial.X^t*G i)))
    (ha : s.Cover 0 E a)
    (hu : jdeg P ≤ B) (hv : degreeOf 1 P * q ≤ w) (he : degreeOf 3 P ≤ e)
    (hx : ∀ d ∈ P.support, t*d 1 ≤ d 2) :
    s.Series c w (e+B*E)
      (fun i => Polynomial.C (a i)^B * insert (F i) (G i) (s.z i) P) := by
  have hz := const (c := c) (s.base (p := Polynomial.X) (by simp : (Polynomial.X : Polynomial L).natDegree ≤ 1))
  rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum,insert_monomial]
  refine series_sum P.support (fun d i => Polynomial.C (a i)^B * (Polynomial.C (P.coeff d) *
    (F i^(d 0) * G i^(d 1) * Polynomial.X^(d 2) * Polynomial.C (s.z i)^(d 3)))) ?_
  intro d hd
  have hd₀ := jdeg_le.mp hu d hd
  have hd₁ := (Nat.mul_le_mul_right q (le_degreeOf_of_mem_support 1 hd)).trans hv
  have hd₃ := (le_degreeOf_of_mem_support 3 hd).trans he
  have hc := (const (c := c) (s.scalar (P.coeff d))).mul
    (((((hU.pow (d 0)).mul (hV.pow (d 1))).mul
      ((const ha).pow (B-(d 0+d 1)))).mul (s.fixed (Polynomial.X^(d 2-t*d 1)))).mul
      (hz.pow (d 3)))
  refine (hc.enlarge ?_ ?_).mono ?_
  · simpa using hd₁
  · have h₀ := Nat.mul_le_mul_right E hd₀
    simp only [Nat.add_mul,Nat.sub_mul,zero_add,add_zero,mul_one] at h₀ ⊢
    omega
  · intro i
    rw [Polynomial.eval_X,mul_pow,mul_pow,mul_pow,← pow_mul]
    conv_rhs =>
      rw [← Nat.sub_add_cancel hd₀,pow_add,pow_add,
        ← Nat.sub_add_cancel (hx d hd),pow_add]
    ring
theorem derivative_bound (hh : Ready P) :
    ∀ d ∈ P.support, 1*d 1 ≤ d 2 := by
  intro d hd
  by_contra! he
  have hu := jdeg_le.mp hh.jet d hd
  have hv := degreeOf_le_iff.mp hh.slope d hd
  have hz := Apex.face_ne hd
  rw [show d 1 = 1 by omega,show d 2 = 0 by omega] at hz
  exact hz (Apex.lead_face hh.slope ((pow_dvd_pow _ (show d 0+1 ≤ 4 by omega)).trans hh.order))
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseStep -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
def prior (j : ℕ) : Growth where
  J := j
  cost i := if i = j then 2*i-2 else 2*i-1
  super := by intro i k h; split_ifs <;> omega
def twice (j : ℕ) : Growth where
  J := j
  cost i := 2*i
  super := by intro i k h; omega
theorem earlier (hh : ∀ k < j, s.Cover (2*k-1) E (fun i => a i * (F i).coeff k)) :
    s.Series (prior j) 0 E (fun i => Polynomial.C (a i)*(F i).erase j) := by
  intro k hk
  change k ≤ j at hk
  rcases lt_or_eq_of_le hk with h|rfl
  · simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_erase,prior,ite_eq_right h.ne,add_zero]
      using hh k h
  · simp only [Polynomial.coeff_C_mul,Polynomial.coeff_erase,ite_true,mul_zero]
    exact s.zero _ _
theorem Series.euler (hh : s.Series c 0 E (fun i => Polynomial.C (a i)*F i)) :
    s.Series c 0 E (fun i => Polynomial.C (a i)*(Polynomial.X*(F i).derivative)) := by
  intro j hj
  obtain _|k := j
  · simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero]
    exact s.zero _ _
  · have he := (hh _ hj).mul (s.scalar ((k:L)+1))
    simpa only [Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,
      mul_assoc,add_zero] using he
theorem later (hh : ∀ k ≤ j+1, s.Cover (2*k-1) E (fun i => a i * (F i).coeff k)) :
    s.Series (twice j) 0 E (fun i => Polynomial.C (a i)*F i) ∧
    s.Series (twice j) 1 E (fun i => Polynomial.C (a i)*(Polynomial.X^0*(F i).derivative)) := by
  constructor
  · intro k hk
    change k ≤ j at hk
    simp only [Polynomial.coeff_C_mul]
    exact (hh k (by omega)).enlarge (by simp only [twice]; omega) le_rfl
  · intro k hk
    change k ≤ j at hk
    have he := (hh (k+1) (by omega)).mul (s.scalar ((k:L)+1))
    simpa only [Polynomial.coeff_C_mul,pow_zero,one_mul,Polynomial.coeff_derivative,
      mul_assoc,add_zero,twice,show 2*(k+1)-1 = 2*k+1 by omega] using he
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseRule -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
theorem earlier_read (h : Ready P) (he : degreeOf 3 P ≤ E)
    (ha : s.Cover 0 E a)
    (hh : ∀ k < j, s.Cover (2*k-1) E (fun i => a i * (F i).coeff k)) :
    s.Cover (2*j-2) (E+4*E)
      (fun i => (a i)^4 * (sample ((F i).erase j) (s.z i) P).coeff j) := by
  have hu := earlier hh
  have hv := hu.euler
  have hm := read (t := 1) (G := fun i => Polynomial.derivative ((F i).erase j)) (q := 0)
    hu (by simpa only [pow_one] using hv) ha h.jet
    (w := 0) (by simp) he (derivative_bound h)
  have hr := hm j le_rfl
  simp only [prior,ite_true,add_zero] at hr
  refine hr.mono fun i => ?_
  rw [← map_pow,Polynomial.coeff_C_mul]
  rfl
theorem Cover.successor {a : ℕ} (hv : s.Cover n b v)
    (hb : b ≤ s.R + a) (hu : ∀ i, v i = s.D.eval (s.z i) * u i) :
    s.Cover (n+1) a u := by
  obtain ⟨p,hp,he⟩ := hv
  refine ⟨p,by rw [Nat.succ_mul]; omega,fun i => ?_⟩
  rw [he,hu,pow_succ,mul_assoc]
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseCurve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
variable {g : ℕ}
theorem recurrence (h : Ready P) (he : degreeOf 3 P ≤ E)
    (hD : s.D = den P g) (hR : s.R = (g+3)*E)
    (hl : ∀ i, (top P).eval (s.z i)*(F i).eval 0 = (line P).eval (s.z i))
    (hs : ∀ i, sample (F i) (s.z i) P = 0) (hj : j ≤ g) :
    s.Cover (2*j-1) E (fun i => (top P).eval (s.z i)*(F i).coeff j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hzero : j = 0
    · subst j
      refine (s.base ((Apex.face_degree P 2 1 1).trans he)).mono fun i => ?_
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact (hl _).symm
    have hm : j ∈ Icc 1 g := mem_Icc.mpr ⟨by omega,hj⟩
    have ha : s.Cover 0 E (fun i => (top P).eval (s.z i)) :=
      s.base ((Apex.face_degree ..).trans he)
    have hx := earlier_read h he ha (F := F) (j := j) (fun k hk => ih k hk (by omega))
    have hr := (s.base (quotient_degree he hm)).neg.mul hx
    rw [zero_add] at hr
    rw [show 2*j-1 = 2*j-2+1 by omega]
    refine hr.successor ?_ (fun i => ?_)
    · have hh := Nat.mul_le_mul_right E (show 1 ≤ g by omega)
      rw [hR,Nat.add_mul,Nat.sub_mul]
      omega
    · rw [hD]
      linear_combination -(solved h (hl i) (hs i) hm)
theorem test {Q : Panel} (h : Ready P) (he : degreeOf 3 P ≤ E)
    (hD : s.D = den P g) (hR : s.R = (g+3)*E)
    (hl : ∀ i, (top P).eval (s.z i)*(F i).eval 0 = (line P).eval (s.z i))
    (hs : ∀ i, sample (F i) (s.z i) P = 0) (hj : j < g)
    (hu : jdeg Q ≤ B) (hv : degreeOf 1 Q ≤ w) (hq : degreeOf 3 Q ≤ e) :
    s.Cover (2*j+w) (e+B*E) (fun i =>
      (top P).eval (s.z i)^B * (sample (F i) (s.z i) Q).coeff j) := by
  have ha : s.Cover 0 E (fun i => (top P).eval (s.z i)) :=
    s.base ((Apex.face_degree ..).trans he)
  obtain ⟨hU,hV⟩ := later (F := F) (a := fun i => (top P).eval (s.z i)) (j := j)
    (fun k hk => recurrence h he hD hR hl hs (hk.trans hj))
  have hr := read hU hV ha hu (by simpa only [mul_one] using hv) hq (by simp)
  refine (hr j le_rfl).mono fun i => ?_
  dsimp only
  rw [← map_pow,Polynomial.coeff_C_mul]
  rfl
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseCode -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {ι : Type} {u v : ι → L} {a b m n j k : ℕ}
namespace Scale
variable {s : Scale ι} {c : Growth} {F G : ι → Polynomial L}
variable {P : Panel} {t q E B w e : ℕ} {a : ι → L}
open Module
def evaluate (s : Scale ι) (d : ℕ) : Polynomial.degreeLT L (d+1) →ₗ[L] (ι → L) where
  toFun p i := p.val.eval (s.z i)
  map_add' p q := by
    funext i
    simp [Polynomial.eval_add]
  map_smul' c p := by
    funext i
    simp [Polynomial.eval_smul]
def code (s : Scale ι) (d : ℕ) := LinearMap.range (s.evaluate d)
instance finite (s : Scale ι) (d : ℕ) : Module.Finite L (s.code d) := by
  unfold code
  infer_instance
theorem rank (s : Scale ι) (d : ℕ) : finrank L (s.code d) ≤ d+1 := by
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [(Polynomial.degreeLTEquiv L (d+1)).finrank_eq,finrank_pi,Fintype.card_fin]
theorem Cover.member (hu : s.Cover n b u) :
    (fun i => (s.D.eval (s.z i))^n * u i) ∈ s.code (n*s.R+b) := by
  obtain ⟨p,hp,he⟩ := hu
  refine ⟨⟨p,Polynomial.mem_degreeLT.mpr ?_⟩,funext he⟩
  by_cases hn : p = 0
  · rw [hn,Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hp)
def scaleAt (s : Scale ι) (F : ι → Polynomial L) (a : ι → L) (j w B : ℕ) :
    Panel →ₗ[L] (ι → L) where
  toFun Q i := (s.D.eval (s.z i))^(2*j+w) * (a i ^ B * (sample (F i) (s.z i) Q).coeff j)
  map_add' Q R := by
    funext i
    simp only [map_add,Polynomial.coeff_add,mul_add,Pi.add_apply]
  map_smul' c Q := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [← C_mul',map_mul,sample,insert_C,Polynomial.coeff_C_mul]
    ring
end Scale
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseSite -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Module
variable {f : K → Polynomial L} {Γ : Finset K} {g E B w S h j : ℕ}
structure Site (P : Panel) (A : Frame) (f : K → Polynomial L) (Γ : Finset K) (E g : ℕ) : Prop where
  ready : 0 < g → Ready (A.move P)
  degree : degreeOf 3 (A.move P) ≤ E
  solves : Solves f Γ P
namespace Site
def misses (A : Frame) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun y => ¬A.hit (f y) (label y)
def trajectory (A : Frame) (f : K → Polynomial L) (Γ : Finset K) (y : misses A f Γ) :=
  delta A (f y) (label y)
variable (H : Site P A f Γ E g)
def scale : Scale (misses A f Γ) where
  z y := label y
  D := den (A.move P) g
  R := (g+3)*E
  bound := den_degree H.degree _
def symbol (P : Panel) (A : Frame) (f : K → Polynomial L) (Γ : Finset K)
    (y : misses A f Γ) := (top (A.move P)).eval (label y)
theorem read {Q : Panel} (hQ : Q ∈ box B w S h) (hj : j < g) :
    H.scale.scaleAt (trajectory A f Γ) (symbol P A f Γ) j w B (A.move Q) ∈
      H.scale.code ((2*j+w)*((g+3)*E)+(S+B+B*E)) := by
  have hu : jdeg Q ≤ B := jdeg_le.mpr fun d hd => (mem_box.mp hQ d hd).1
  have hv : degreeOf 1 Q ≤ w := degreeOf_le_iff.mpr fun d hd => (mem_box.mp hQ d hd).2.1
  have he : degreeOf 3 Q ≤ S := degreeOf_le_iff.mpr fun d hd => (mem_box.mp hQ d hd).2.2.1.le
  have hr := H.ready (Nat.zero_le j |>.trans_lt hj)
  refine Scale.Cover.member (Scale.test (s := H.scale) (F := trajectory A f Γ)
    hr H.degree rfl rfl ?_ ?_ hj ((A.move_jdeg Q).trans hu) ((A.move_slope Q).trans hv)
    ((A.move_seed Q).trans (Nat.add_le_add he hu)))
  · intro i
    rw [trajectory,delta_zero]
    obtain ⟨hi,hmiss⟩ := mem_filter.mp i.property
    exact residual_root hr (H.solves _ hi) hmiss
  · intro i
    rw [trajectory,show H.scale.z i = label i from rfl,moved,H.solves _ (mem_filter.mp i.property).1,map_zero]
end Site
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzPulseReport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Module
variable {f : K → Polynomial L} {Γ : Finset K} {g E B w S h j : ℕ}
namespace Site
variable (H : Site P A f Γ E g)
def cost (B w S E g : ℕ) : ℕ :=
  g*(S+B+B*E+1)+(g*(g-1)+g*w)*((g+3)*E)
abbrev Report (B w S : ℕ) (H : Site P A f Γ E g) :=
  (j : Fin g) → H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))
instance finite (B w S : ℕ) : Module.Finite L (Report B w S H) := by
  unfold Report
  infer_instance
theorem twice_index (g : ℕ) : 2*(∑ j : Fin g, j.val) = g*(g-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) g]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [sum_range_succ,mul_add,ih,Nat.add_sub_cancel]
    cases g with
    | zero => simp
    | succ g => rw [Nat.add_sub_cancel]; ring
theorem rank (B w S : ℕ) : finrank L (Report B w S H) ≤ cost B w S E g := by
  let _ : ∀ j : Fin g, Module.Free L (H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))) :=
    fun _ => inferInstance
  rw [finrank_pi_fintype]
  refine (sum_le_sum (s := univ) fun (j : Fin g) _ =>
    H.scale.rank ((2*j.val+w)*((g+3)*E)+(S+B+B*E))).trans ?_
  have he := twice_index g
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_add_distrib,← mul_sum,he]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cost]
  exact le_of_eq (by ring)
def report (B w S h : ℕ) : box B w S h →ₗ[L] Report B w S H :=
  LinearMap.pi fun j =>
    ((H.scale.scaleAt (trajectory A f Γ) (symbol P A f Γ) j.val w B).comp
      (A.move.toLinearMap.comp (box B w S h).subtype)).codRestrict _
      fun Q => H.read Q.property j.isLt
def mark (P : Panel) (g : ℕ) : Polynomial L := top P * den P g
theorem contact {Q : box B w S h} (hq : H.report B w S h Q = 0) {y : K} (hy : y ∈ Γ)
    (hm : ¬A.hit (f y) (label y)) (hn : (mark (A.move P) g).eval (label y) ≠ 0) :
    (Polynomial.X-Polynomial.C A.α)^g ∣ sample (f y) (label y) Q.val := by
  let i : misses A f Γ := ⟨y,mem_filter.mpr ⟨hy,hm⟩⟩
  apply Sheet.remove_taylor
  rw [← moved,Polynomial.X_pow_dvd_iff]
  intro j hj
  have hh := congrFun (congrArg Subtype.val (congrFun hq ⟨j,hj⟩)) i
  change (den (A.move P) g).eval (label y) ^ (2*j+w) *
    ((top (A.move P)).eval (label y) ^ B *
      (sample (delta A (f y) (label y)) (label y) (A.move Q.val)).coeff j) = 0 at hh
  rw [mark,Polynomial.eval_mul] at hn
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (pow_ne_zero _ (right_ne_zero_of_mul hn)))).resolve_left
    (pow_ne_zero _ (left_ne_zero_of_mul hn))
end Site
end Pulse
end Pressure
end Quartz72
end
end

/- QuartzDiscount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Discount
variable {M N D : Type} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
  [AddCommGroup D] [Module L D]
def inner (f : (M × N) →ₗ[L] D) := f.comp (LinearMap.inr L M N)
abbrev Space (f : (M × N) →ₗ[L] D) := D ⧸ LinearMap.range (inner f)
def outer (f : (M × N) →ₗ[L] D) : M →ₗ[L] Space f :=
  (LinearMap.range (inner f)).mkQ.comp (f.comp (LinearMap.inl L M N))
theorem lift {f : (M × N) →ₗ[L] D} {x : M} (hz : outer f x = 0) :
    ∃ y : N, f (x,y) = 0 := by
  change (LinearMap.range (inner f)).mkQ (f (x,0)) = 0 at hz
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨y,hy⟩ := hz
  change f (0,y) = f (x,0) at hy
  exact ⟨-y,by rw [show (x,-y) = (x,0)-(0,y) by simp,map_sub,hy,sub_self]⟩
theorem rank [Module.Finite L D] (f : (M × N) →ₗ[L] D)
    (hi : ∀ y : N, f (0,y) = 0 → y = 0) :
    finrank L (Space f) + finrank L N = finrank L D := by
  have h : Function.Injective (inner f) := by
    intro y z he
    apply sub_eq_zero.mp
    apply hi
    change inner f (y-z) = 0
    rw [map_sub,he,sub_self]
  rw [← LinearMap.finrank_range_of_inj h]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.range (inner f))
end Discount
end Pressure
end Quartz72
end
end

/- QuartzDiscountTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Discount
variable {M N D : Type} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
  [AddCommGroup D] [Module L D]
open Congruence
variable {P Q : Panel} {p : Scheme} {A A' : I → Frame} {q q' : I → ℕ}
  {J : Switch} {a b u w S h l : ℕ} {v : I → ℕ}
def combined (P : Panel) (p : Scheme) (v q q' : I → ℕ) (S h a u extra : ℕ) : Prop :=
  let r : Scheme := ⟨p.B,p.w,v⟩
  (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) +
    (S+p.B)*(p.fullFee + r.fullFee) + fee u p.w (S+p.B) a + extra <
  S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*(p.subFee q + r.subFee q') +
    rebate u p.w (S-degreeOf 3 P) a
theorem with_shadow (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q)
    (hb : Bounds p P u S h) [Module.Finite L D] [Module.Finite L N]
    (chk : box p.B p.w S h →ₗ[L] D) (hd : finrank L D ≤ l)
    (T : (box p.B p.w S h × M) →ₗ[L] N) (hiT : ∀ y, T (0,y) = 0 → y = 0)
    (hm : (S-degreeOf 3 P-p.B)*(Scheme.mk p.B p.w v).subFee q' ≤ finrank L M)
    (hn : finrank L N ≤ (S+p.B)*(Scheme.mk p.B p.w v).fullFee)
    (hc : combined P p v q q' S h a u l) :
    ∃ Q : box p.B p.w S h, ∃ y : M, ¬P ∣ Q.val ∧ trained₄ A q p P Q.val ∧
      T (Q,y) = 0 ∧ residue J P Q.val p.B u ∧ chk Q = 0 := by
  have hf : fits P p q S h a u (finrank L (Space T × D)) := by
    have hrk := Discount.rank T hiT
    unfold fits
    rw [finrank_prod]
    unfold combined at hc
    dsimp only at hc
    rw [Nat.mul_add (S+p.B),Nat.mul_add (S-degreeOf 3 P-p.B)] at hc
    omega
  obtain ⟨Q,hQ,ht,hs,hchk⟩ := Congruence.train hJ hi hj hv hh hb
    ((outer T).prod chk) hf
  obtain ⟨y,hy⟩ := lift (f := T) (x := Q) (congrArg Prod.fst hchk)
  exact ⟨Q,y,hQ,ht,hy,hs,congrArg Prod.snd hchk⟩
set_option profiler true in
set_option maxHeartbeats 1250000 in
theorem train (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hh' : Exact A' P q')
    (hb : Bounds p P u S h) [Module.Finite L D]
    (chk : box p.B p.w S h →ₗ[L] D) (hd : finrank L D ≤ l)
    (hc : combined P p v q q' S h a u l) :
    ∃ Q : box p.B p.w S h, ¬P ∣ Q.val ∧ trained₄ A q p P Q.val ∧
      trained₄ A' q' ⟨p.B,p.w,v⟩ P Q.val ∧ residue J P Q.val p.B u ∧ chk Q = 0 := by
  let r : Scheme := ⟨p.B,p.w,v⟩
  have hr : r.regular := hb.regular
  let T : (box p.B p.w S h × r.Extra P q' S) →ₗ[L] r.Report S := Scheme.gridMap hr hj.le hv.le A' q' S h
  obtain ⟨Q,y,hQ,ht,hy,hs,hchk⟩ := @with_shadow (r.Extra P q' S) (r.Report S) D inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance P p A q q' J a u S h l v
    hJ hi hj hv hh hb inferInstance inferInstance chk hd T
    (Scheme.gate_test hh' (hp := hr) (hu := hj.le) (hv := hv.le) (h := h) (S := S))
    (r.extra_rank P q' S).ge (r.report_rank S) hc
  refine ⟨Q,hQ,ht,?_,hs,hchk⟩
  intro i
  have hz := Scheme.gate_zero (hp := hr) (hu := hj.le) (hv := hv.le)
    (x := (Q,y)) (A := A') (q := q') hy i
  rw [Scheme.gate_value,trim_zero] at hz
  exact ⟨_,hz⟩
end Discount
end Pressure
end Quartz72
end
end

/- QuartzPulseGroup -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Pulse
open Axis Axis.Flank Germ
variable {P Q : Panel} {A D : Frame} {z : L} {n : ℕ}
open Module
variable {f : K → Polynomial L} {Γ : Finset K} {E B w S h j : ℕ}
variable {F : I → Frame} {v : I → ℕ} (H : ∀ i, Site P (F i) f Γ E (v i))
abbrev Reports (B w S : ℕ) := (i : I) → Site.Report B w S (H i)
instance finite (B w S : ℕ) : Module.Finite L (Reports H B w S) := by
  unfold Reports
  infer_instance
def prices (v : I → ℕ) (B w S E : ℕ) : ℕ := ∑ i, Site.cost B w S E (v i)
theorem rank (B w S : ℕ) : finrank L (Reports H B w S) ≤ prices v B w S E := by
  let _ : ∀ i : I, Module.Free L (Site.Report B w S (H i)) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  exact sum_le_sum fun i _ => (H i).rank B w S
def gate (B w S h : ℕ) : box B w S h →ₗ[L] Reports H B w S :=
  LinearMap.pi fun i => (H i).report B w S h
def trained (P Q : Panel) (F : I → Frame) (f : K → Polynomial L) (Γ : Finset K)
    (v : I → ℕ) := ∀ y ∈ Γ, ∀ i, ¬(F i).hit (f y) (label y) →
    (Site.mark ((F i).move P) (v i)).eval (label y) ≠ 0 →
    (Polynomial.X-Polynomial.C (F i).α)^(v i) ∣ sample (f y) (label y) Q
theorem gate_zero {Q : box B w S h} (hq : gate H B w S h Q = 0) :
    trained P Q.val F f Γ v := fun y hy i =>
  (H i).contact (Q := Q) (congrFun hq i) hy
end Pulse
end Pressure
end Quartz72
end
end
end

-- Source module RevisedSky077
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDeck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
inductive Tag where
  | n₀ | n₁ | n₂ | n₃ | mobile | once | twice | forced | five
deriving DecidableEq
namespace Tag
def main : Tag → ℕ
  | n₀ => 0 | n₁ => 1 | n₂ => 2 | n₃ => 3 | five => 5 | _ => 4
def second : Tag → ℕ
  | once => 1 | twice => 2 | c => c.main
def credit : Tag → ℕ
  | once => 1 | twice => 2 | _ => 0
def moving (c : Tag) : Prop := c = mobile
def simple (c : Tag) : Prop := c = once ∨ c = twice
def high (c : Tag) : Prop := c = forced ∨ c = five
end Tag
structure Mobile (P : Panel) : Prop where
  line_ne : line P ≠ 0
  top_ne : top P ≠ 0
  modes : ∀ j ∈ Icc 1 128, mode P j ≠ 0
theorem Mobile.mark_ne (hm : Mobile P) (hg : g ≤ 128) : Site.mark P g ≠ 0 := by
  refine mul_ne_zero hm.top_ne (mul_ne_zero (pow_ne_zero 3 hm.line_ne) ?_)
  refine Finset.prod_ne_zero_iff.mpr fun j hj => hm.modes j ?_
  exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hg⟩
theorem mark_degree (he : degreeOf 3 P ≤ E) (g : ℕ) :
    (Site.mark P g).natDegree ≤ (g+4)*E := by
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
    ((Apex.face_degree P 4 0 0).trans he) (den_degree he g)).trans (by rw [Nat.add_mul,Nat.add_mul]; omega))
structure Entry (P : Panel) (A : Frame) (n : ℕ) where
  tag : Tag
  D : Frame
  same : D.α = A.α
  main : tag.main = n
  action : xVar^tag.second ∣ D.shift P
  sharp : ¬xVar^(tag.second+1) ∣ D.shift P
  mobile : tag.moving → Mobile (A.move P)
  branch : tag.simple → Branch P A D
  forced : tag.high → line (A.move P) = 0 ∨ top (A.move P) = 0
theorem mode_scalar {j : ℕ} (hj : j ∈ Icc 1 128) (hz : mode P j = 0) :
    ∃ c : L, c ≠ 0 ∧ turn P = Polynomial.C c * top P := by
  have hj₀ := mem_Icc.mp hj
  have h₁ : (j:L) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j < 2130706433; omega)
  have h₂ : (j:L)+1 ≠ 0 := by
    rw [← Nat.cast_succ,Ne,CharP.cast_eq_zero_iff L K1.p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j+1 < 2130706433; omega)
  refine ⟨-((j:L)+1)/(j:L),div_ne_zero (neg_ne_zero.mpr h₂) h₁,?_⟩
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h₁)
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ h₁,map_neg,neg_mul]
  exact eq_neg_of_add_eq_zero_right hz
end Deck
end Pressure
end Quartz72
end
end

/- A quartic contact has two possibilities. If the first two recurrence
coefficients are available, Pulse supplies both coefficients of a missed
solution. In the resonant case its second center is affine in the label,
so the box shifts without clearing a new denominator. -/
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Axis Axis.Flank Germ Sheet Alternate
open Axis.Shared (Standard)
variable {P Q : Panel} {A D : Frame} {z : L} {n h E : ℕ} {f : K → Polynomial L}
  {Γ : Finset K}
structure Supply (P : Panel) (E : ℕ) where
  D : Standard P
  Δ : Finset K
  lots : E+1 < Δ.card
  reg : ∀ y ∈ Δ, D.regular y
  irr : Irreducible P
  jet : jdeg P = 4
  slope_deg : degreeOf 1 P = 1
  seed : degreeOf 3 P + 4 ≤ E

namespace Supply
variable (C₀ : Supply P E)
theorem derived (hs : turn (A.move P) ≠ 0)
    (ht : xVar^4 ∣ A.shift P) :
    C₀.D.Q.eval A.α ≠ 0 := by
  intro hz
  apply hs
  apply many_zero (Δ := C₀.Δ)
  · have he := C₀.lots
    exact (Apex.face_degree ..).trans_lt ((A.move_seed _).trans_lt
      ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
  · intro y hy
    obtain ⟨T,hs,_⟩ := C₀.D.get_root (C₀.reg y hy)
    have ht' := (leading T C₀.jet.le C₀.slope_deg.le ht
      (ready C₀.irr C₀.jet.le C₀.slope_deg ht)).1
    rw [hs,hz,mul_zero,eq_comm] at ht'
    exact (mul_eq_zero.mp ht').resolve_left Rigid.six_nz
def other (A : Frame) (c : L) : Frame :=
  ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α + A.c₀),
    A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α + A.c₁)⟩
theorem other_at (z c : L) (hs : C₀.D.Q.eval A.α ≠ 0) :
    C₀.D.Q.eval A.α * ((other C₀ A c).c z - A.c z) =
      3*c*((C₀.D.N z).eval A.α + C₀.D.Q.eval A.α*A.c z) := by
  rw [C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C]
  simp only [other,Frame.c]
  field_simp
  ring
theorem branch (ht : xVar^4 ∣ A.shift P)
    (hk : line (A.move P) ≠ 0) (hv : top (A.move P) ≠ 0)
    {c : L} (hn : c ≠ 0)
    (hc : turn (A.move P) = Polynomial.C c * top (A.move P)) :
    Branch P A (other C₀ A c) := by
  have hh := ready C₀.irr C₀.jet.le C₀.slope_deg ht
  have hs := derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
  let D := other C₀ A c
  let R := Polynomial.C (D.c₀-A.c₀) + Polynomial.C (D.c₁-A.c₁) * Polynomial.X
  have hd : R.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le
    (by simp) (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,Polynomial.natDegree_X]))
  have he (z : L) : R.eval z = D.c z - A.c z := by
    simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Frame.c]
    ring
  refine ⟨hh,rfl,?_,hk⟩
  have hzero : top (A.move P)*R - line (A.move P) = 0 := by
    apply many_zero (Δ := C₀.Δ)
    · have hl := C₀.lots
      have hm := (A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
      have hv' := (Apex.face_degree (A.move P) 4 0 0).trans hm
      have hk' := (Apex.face_degree (A.move P) 2 1 1).trans hm
      unfold top line
      exact (Polynomial.natDegree_sub_le ..).trans_lt
        (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
    · intro y hy
      obtain ⟨T,hQ,hT⟩ := C₀.D.get_root (C₀.reg y hy)
      have hp := fits T C₀.jet.le C₀.slope_deg.le ht hh
      rw [hT,hQ,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
      rw [Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
      apply mul_left_cancel₀ hs
      change _ * (_*((other C₀ A c).c _ - _)) = _
      linear_combination (top (A.move P)).eval (label y) * other_at C₀ (label y) c hs - hp
  intro z
  have hp := congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
  rw [Polynomial.eval_mul,he] at hp
  exact hp
end Supply
open Pulse
def marker (R : Panel) :=
  if Site.mark R 2 = 0 then if top R = 0 then line R else top R else Site.mark R 2
theorem marker_ne {R : Panel} (hr : Ready R) : marker R ≠ 0 := by
  unfold marker
  split
  · split
    · rename_i hh
      exact hr.nonempty.resolve_right (not_not.mpr hh)
    · assumption
  · assumption
theorem marker_degree {R : Panel} (he : degreeOf 3 R ≤ E) :
    (marker R).natDegree ≤ 6*E := by
  unfold marker
  split
  · split
    · exact ((Apex.face_degree ..).trans he).trans (by omega)
    · exact ((Apex.face_degree ..).trans he).trans (by omega)
  · exact Deck.mark_degree he 2
theorem available (C₀ : Supply P E) (ht : xVar^4 ∣ A.shift P)
    (hh : Site.mark (A.move P) 2 = 0) :
    ∃ D : Frame, D.α = A.α ∧ ∀ (u : Polynomial L) (z : L), sample u z P = 0 →
      ¬A.hit u z → (marker (A.move P)).eval z ≠ 0 → D.hit u z := by
  have hr := ready C₀.irr C₀.jet.le C₀.slope_deg ht
  by_cases hv : top (A.move P) = 0
  · refine ⟨A,rfl,fun u z hs hm hk => ?_⟩
    rw [marker,if_pos hh,if_pos hv] at hk
    have hu := residual_root hr hs hm
    rw [hv,Polynomial.eval_zero,zero_mul] at hu
    exact False.elim (hk hu.symm)
  by_cases hk : line (A.move P) = 0
  · refine ⟨A,rfl,fun u z hs hm hd => ?_⟩
    rw [marker,if_pos hh,if_neg hv] at hd
    have hu := residual_root hr hs hm
    rw [hk,Polynomial.eval_zero] at hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hd)
  have hz : ∃ j ∈ Icc 1 2, Pulse.mode (A.move P) j = 0 := by
    by_contra! hn
    exact mul_ne_zero hv (mul_ne_zero (pow_ne_zero _ hk) (Finset.prod_ne_zero_iff.mpr hn)) hh
  obtain ⟨j,hj,hj'⟩ := hz
  obtain ⟨c,hc,hc'⟩ := Deck.mode_scalar (show j ∈ Icc 1 128 from
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (by decide)⟩) hj'
  have hb := C₀.branch ht hk hv hc hc'
  refine ⟨_,hb.same,fun u z hs hm hd => ?_⟩
  rw [marker,if_pos hh,if_neg hv] at hd
  exact hb.hit hs hm ((residual_root hr hs hm).symm.trans_ne
    (mul_ne_zero hd (sub_ne_zero.mpr hm)))
abbrev Width (E : ℕ) := (264*E+84)*49
abbrev Domain (E h : ℕ) := box 84 23 (264*E) h
abbrev Pad (E : ℕ) := Fin (Width E) → L
theorem site (C₀ : Supply P E) (ht : xVar^4 ∣ A.shift P)
    (hz : Solves f Γ P) (hE : 2130706434 ≤ E) (h : ℕ) :
    ∃ chk : Domain E h →ₗ[L] Pad E, ∀ Q, chk Q = 0 → ∀ y ∈ Γ,
      ¬A.hit (f y) (label y) → (marker (A.move P)).eval (label y) ≠ 0 →
      (Polynomial.X-Polynomial.C A.α)^2 ∣ sample (f y) (label y) Q.val := by
  have hw : finrank L (Pad E) = Width E := by rw [finrank_pi L,Fintype.card_fin]
  by_cases hm : Site.mark (A.move P) 2 = 0
  · obtain ⟨D,hd,hr⟩ := available C₀ ht hm
    let J : Domain E h →ₗ[L] hub 84 23 (264*E+84) 2 :=
      ((trim 2).comp (D.shift.toLinearMap.comp (Domain E h).subtype)).codRestrict _
        fun Q => D.shift_room (box_strip Q.property) _
    have ha : area 84 23 2 = 49 := by decide +kernel
    have hle : finrank L (hub 84 23 (264*E+84) 2) ≤ finrank L (Pad E) := by
      rw [hw,Width,← ha]
      exact hub_rank ..
    obtain ⟨φ,hφ⟩ := finrank_le_iff_exists_linearMap.mp hle
    refine ⟨φ.comp J,fun Q hQ y hy hh hk => ?_⟩
    have he : J Q = 0 := hφ (hQ.trans (map_zero φ).symm)
    have he' : xVar^2 ∣ D.shift Q.val := trim_zero.mp (congrArg Subtype.val he)
    rw [← hd]
    exact D.contact_at (hr _ _ (hz y hy) hh hk) he'
  · let H : Site P A f Γ E 2 :=
      ⟨fun _ => ready C₀.irr C₀.jet.le C₀.slope_deg ht,
        (A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed),hz⟩
    have hle : finrank L (Site.Report 84 23 (264*E) H) ≤ finrank L (Pad E) := by
      rw [hw]
      exact (H.rank ..).trans (by unfold Site.cost Width; omega)
    obtain ⟨φ,hφ⟩ := finrank_le_iff_exists_linearMap.mp hle
    refine ⟨φ.comp (H.report 84 23 (264*E) h),fun Q hQ y hy hh hk => ?_⟩
    rw [marker,if_neg hm] at hk
    exact H.contact (Q := Q) (hφ (hQ.trans (map_zero φ).symm)) hy hh hk

abbrev Slots (q : I → ℕ) (E : ℕ) :=
  ({i : I // i ∈ univ.filter (fun i => q i = 4)}) → Pad E
theorem slots_rank (q : I → ℕ) (E : ℕ) :
    finrank L (Slots q E) = (264*E+84)*(quartic q*49) := by
  unfold Slots
  rw [finrank_pi_fintype]
  simp only [Pad,finrank_pi,Fintype.card_fin,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul,Width,quartic]
  ring
theorem collect {A : I → Frame} {q : I → ℕ} (C₀ : Supply P E)
    (hp : Exact A P q) (hz : Solves f Γ P) (hE : 2130706434 ≤ E) (h : ℕ) :
    ∃ chk : Domain E h →ₗ[L] Slots q E, ∀ Q, chk Q = 0 → ∀ i, q i = 4 →
      ∀ y ∈ Γ, ¬(A i).hit (f y) (label y) → (marker ((A i).move P)).eval (label y) ≠ 0 →
      (Polynomial.X-Polynomial.C (A i).α)^2 ∣ sample (f y) (label y) Q.val := by
  let S := univ.filter fun i => q i = 4
  have ht (i : S) : xVar^4 ∣ (A i).shift P := by
    have hi : q i = 4 := (mem_filter.mp i.property).2
    exact (pow_dvd_pow _ hi.ge).trans (hp.vanish i)
  choose chk hchk using fun i : S => site C₀ (ht i) hz hE h
  refine ⟨LinearMap.pi chk,fun Q hQ i hi => ?_⟩
  let j : S := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact hchk j Q (congrFun hQ j)
end Miss.Motion
end Pressure
end Quartz72
end
end
/- QuartzMissFailure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
variable {f : K → Polynomial L} {Γ : Finset K}
def failure (P : Panel) (A : I → Frame) (q : I → ℕ) (g : Polynomial L) (z : L)
    (i : I) := q i = 4 ∧ ¬(A i).hit g z ∧ (marker ((A i).move P)).eval z = 0
def lost (P : Panel) (A : I → Frame) (q : I → ℕ) (g : Polynomial L) (z : L) :=
  (univ.filter (failure P A q g z)).card
def bad (ν : ℕ) (P : Panel) (A : I → Frame) (q : I → ℕ)
    (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => ν < lost P A q (f z) (label z)
theorem failure_bound (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hf : Solves f Γ P) (i : I) :
    (Γ.filter fun z => failure P A q (f z) (label z) i).card ≤
      if 5 ≤ Axis.Forced.bump q i then 6*E else 0 := by
  by_cases hq : q i = 4
  · rw [ite_eq_left (show 5 ≤ Axis.Forced.bump q i by rw [Axis.Forced.bump,hq])]
    have hm := ready hi hu hv (A := A i) ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))
    have hd := ((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
    refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (marker_ne hm)
        label.injective.injOn ?_).trans (marker_degree hd)
    exact fun _ hz => (mem_filter.mp hz).2.2.2
  · simp [failure,hq]
theorem bad_price (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hf : Solves f Γ P) (ν : ℕ) :
    (ν+1)*(bad ν P A q f Γ).card ≤ cnt q 4 * (6*E) := by
  rw [← Axis.Forced.bump_eq]
  exact charge_select Γ (Axis.Forced.bump q)
    (fun z => failure P A q (f z) (label z)) (failure_bound hi hu hv he hh hf)
end Miss.Motion
end Pressure
end Quartz72
end
end

/- QuartzMissCredit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
variable {f : Polynomial L}
def weight (P : Panel) (A : I → Frame) (q : I → ℕ) (f : Polynomial L) (z : L)
    (m u r : ℕ) (i : I) :=
  (if (A i).hit f z then (m + if 5 ≤ q i then u else 0) else 0) +
    if failure P A q f z i then 0 else alt (q i) r
theorem balance (P : Panel) (A : I → Frame) (q : I → ℕ) (f : Polynomial L) (z : L)
    (b w m u r : ℕ) :
    (boost q b w m u).credit A f z + r*quartic q =
      (∑ i, weight P A q f z m u r i) + r*lost P A q f z := by
  unfold Scheme.credit quartic lost
  rw [Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : failure P A q f z i
  · simp [weight,boost,h,h.1]
  · by_cases he : q i = 4 <;> simp [weight,boost,h,alt,he]
theorem credit (hs : target ≤ score A f z) (hl : lost₄ A f z q ≤ μ)
    (hr : lost P A q f z ≤ ν) (m u r : ℕ) :
    m*target + u*(cnt q 5-μ) + r*(quartic q-ν) ≤
      ∑ i, weight P A q f z m u r i := by
  rw [Nat.mul_sub r]
  apply gain_arith (balance P A q f z 0 0 m u r) (gain_floor hs hl 0 0 m u)
    (Nat.mul_le_mul_left r hr)
  exact Nat.mul_le_mul_left _ (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) (he : sample f z P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ A q (plan q b w m u r) P Q)
    (hg : ∀ i, q i = 4 → ¬(A i).hit f z → (marker ((A i).move P)).eval z ≠ 0 →
      (Polynomial.X-Polynomial.C (A i).α)^r ∣ sample f z Q) (i : I) :
    (Polynomial.X - Polynomial.C (A i).α)^(weight P A q f z m u r i) ∣ sample f z Q := by
  by_cases hm : (A i).hit f z
  · obtain ⟨M,hM⟩ := ht i
    have hx := (A i).contact_at hm hM
    rw [map_sub,map_mul,he,zero_mul,sub_zero] at hx
    rw [weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
      fun h => h.2.1 hm)]
    exact hx
  · by_cases h₄ : q i = 4
    · by_cases hd : (marker ((A i).move P)).eval z = 0
      · rw [weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
          zero_add,pow_zero]
        exact one_dvd _
      · rw [weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
          fun h => hd h.2.2),zero_add]
        simpa only [alt,h₄,ite_true] using hg i h₄ hm hd
    · simp [weight,hm,alt,h₄]
end Miss.Motion
end Pressure
end Quartz72
end
end

/- QuartzMissTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem fixed (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (ha : Function.Injective fun i => (frame r B V F w i).α)
    (hz : z ∈ t) (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hex : Exact (frame r B V F w) P q)
    (he : sample (raw f z) (label z) P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
    (hr : residue (bank B V F w) P Q b k)
    (hg : ∀ i, q i = 4 → ¬(frame r B V F w i).hit (raw f z) (label z) →
      (marker ((frame r B V F w i).move P)).eval (label z) ≠ 0 →
      (Polynomial.X-Polynomial.C (frame r B V F w i).α)^l ∣ sample (raw f z) (label z) Q)
    (hl : lost₄ (frame r B V F w) (raw f z) (label z) q ≤ μ)
    (hm : lost P (frame r B V F w) q (raw f z) (label z) ≤ ν)
    (hx : Pressure.ht Q < depth q m u l k a μ ν) : sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hd := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hj hq he
  rw [bank_value hh] at hd
  have hy := floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
    _ (order hi hj.le hv hex he hq ht hg)
  rw [lift_degree,hh.height z hz] at hy
  exact hx.not_ge ((Nat.add_le_add_right (credit (ho.hits hh hz) hl hm _ _ _) _).trans hy)
end Miss.Motion
end Pressure
end Quartz72
end
end
/- QuartzMissReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem reach (C₀ : Supply P E) (hE : 2130706434 ≤ E) (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hb : Bounds (plan q 84 23 m u 2) P k (264*E) h)
    (hd : h ≤ depth q m u 2 k a μ ν)
    (hl : ∀ z ∈ Γ, lost₄ (frame r B V F w) (raw f z) (label z) q ≤ μ)
    (hm : ∀ z ∈ Γ, lost P (frame r B V F w) q (raw f z) (label z) ≤ ν)
    (hc : fits P (plan q 84 23 m u 2) q (264*E) h a k ((264*E+84)*(quartic q*49))) :
    let n := 84+3*23
    let c := 264*E+23*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨chk,hchk⟩ := collect C₀ hprofile hz hE h
  rw [← slots_rank] at hc
  obtain ⟨V₀,hnd,hq,hr,ht⟩ := @Congruence.train P a k (264*E) _ h
    (plan q 84 23 m u 2) q (frame r B V F w) (layout hh ho) hi hu hv hprofile hb
    (Slots q E) inferInstance inferInstance inferInstance chk hc
  let Q := V₀.val
  have hQ : Q ∈ box 84 23 (264*E) h := V₀.property
  have hne : Q ≠ 0 := by
    intro hzQ
    apply hnd
    change P ∣ Q
    rw [hzQ]
    exact dvd_zero _
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have he' := (cancel_seed P h₁).trans
    (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P ≤ E by omega)))
  have hn : 2 ≤ 84+3*23 := by decide
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
  intro z hz₀
  exact cancel_zero h₁ (hz z hz₀)
    (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr
      (fun i hi => hchk V₀ ht i hi z hz₀) (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end Miss.Motion
end Pressure
end Quartz72
end
end

/- QuartzMissPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
def BudgetShift (r a m b j n x h : ℕ) : Prop :=
  d.s*(d.allFees j n + d₀*d.H + a*d.upper) + (d.s+d.B)*(n*d.miss) +
    r*(d.c*h + d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀)) + m*d.v + b*d.y) + 1000000 ≤
  d.s*(d.C*h) + r*(d.subFees j n + d₀*d.t + d.c*(4*d₀+x) + a*d.lower) + n*(d.B*d.miss)
def AccountsShift (a m b j n x h : ℕ) : Prop :=
  d₀*d.B+x ≤ h+d₀+d₀ ∧ d.BudgetShift d.s a m b j n x h ∧ d.BudgetShift (d.s-1) a m b j n x h
def ValidShift : Prop :=
  ∀ (a m n j t x h : ℕ),
    d.lo ≤ j → j ≤ d.hi → a ≤ 21100 → Motion a m n j x → t+j = n →
    d.m*target+d.u*j+d.l*t+d.k*a ≤ h+d.u*d.μ+d.l*d.ν →
    d.AccountsShift a m n j t x h
theorem interiorShift (hs : d.Safe) (hm : d.Match)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {a H x h r : ℕ}
    (hd : d₀*d.B+x ≤ h+d₀+d₀) (hh : 4*d₀+x ≤ H)
    (hb : d.BudgetShift r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h) :
    d.s*((d.scheme q).fullFee + a*d.upper) + (d.s+d.B)*(quartic q*d.miss) +
      r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*((d.scheme q).subFee q + a*d.lower) + quartic q*(d.B*d.miss) := by
  have hc := layers_cut hs.base.1 hs.base.2.2.1 hd hh
  rw [hm.base.2.2.1,hm.base.2.2.2.1] at hc
  have hl := layer_floor d.B d.w h
  rw [hm.base.1,hm.base.2.1] at hl
  have hm' := d.small hm hq
  rw [d.full hm]
  unfold BudgetShift at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    Nat.mul_le_mul_left d.s hl]
theorem budgetShift (hs : d.Safe) (hm : d.Match) {q : I → ℕ}
    (hq : ∀ i, q i ≤ 5) {a E h : ℕ} {P : Panel}
    (ha : a ≤ 21100) (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hH : 4*d₀ ≤ ht P)
    (hc : d.AccountsShift a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h) :
    fits P (d.scheme q) q (d.s*E) h a d.k (((d.s*E+d.B)*(quartic q*d.miss))) := by
  have hh : 4*d₀+(ht P-4*d₀) ≤ ht P := by omega
  change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
    (d.s*E+d.B)*(d.scheme q).fullFee + Congruence.fee d.k d.w (d.s*E+d.B) a +
    ((d.s*E+d.B)*(quartic q*d.miss)) <
    d.s*E*layers d.B d.w h + (d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
    Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
  rw [d.fee_eq hm,d.rebate_eq hm]
  have hc' : quartic q*(d.B*d.miss) ≤ d.B*(quartic q*d.miss) := by
    rw [mul_left_comm]
  have heq : (d.s*E+d.B+d.B*E)*(quartic q*d.miss) - E*(quartic q*(d.B*d.miss)) =
      (d.s*E+d.B)*(quartic q*d.miss) := by
    rw [add_mul (d.s*E+d.B)]
    have ht : d.B*E*(quartic q*d.miss) = E*(quartic q*(d.B*d.miss)) := by ring
    rw [ht,Nat.add_sub_cancel]
  rw [← heq]
  exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE) hc'
    (d.interiorShift hs hm hq hc.1 hh hc.2.1) (d.interiorShift hs hm hq hc.1 hh hc.2.2)
def motionOne : Stage := ⟨⟨84,23,61,164,264,0,0,95,1764,83656,1610,72749,32872,280372,29578,1104,1081,254058⟩,2,26,311,2447,2185,49,8424,5819,576⟩
theorem motionOne_safe : motionOne.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionOne_match : motionOne.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionOne_valid : motionOne.ValidShift := by
  simp only [ValidShift,Motion,AccountsShift,BudgetShift,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionOne]
  intro a m n j t x h hlo hhi ha hv ht hh
  omega
end Stage
end Miss
end Pressure
end Quartz72
end
end

/- QuartzMissPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
open Axis
open Stage
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem retain {A : I → Frame} {g : K → Polynomial L} (hh : Exact A P q)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hf : Solves g Γ P) (hk : cnt q 5 ≤ motionOne.hi) (hn : cnt q 4 ≤ motionOne.fourthCap) :
    ∃ Δ ⊆ Γ, Γ.card-Δ.card ≤ (motionOne.dropped+2523)*E ∧
      (∀ z ∈ Δ, lost₄ A (g z) (label z) q ≤ motionOne.μ) ∧
      (∀ z ∈ Δ, lost P A q (g z) (label z) ≤ motionOne.ν) := by
  let Λ := Γ.filter fun z => ¬motionOne.μ < lost₄ A (g z) (label z) q
  let Δ := Λ.filter fun z => ¬motionOne.ν < lost P A q (g z) (label z)
  have hΛ : Λ ⊆ Γ := filter_subset ..
  have hΔ : Δ ⊆ Λ := filter_subset ..
  have h₁ : (bad₄ motionOne.μ A q g Γ).card + Λ.card = Γ.card :=
    card_filter_add_card_filter_not _
  have h₂ : (bad motionOne.ν P A q g Λ).card + Δ.card = Λ.card :=
    card_filter_add_card_filter_not _
  refine ⟨Δ,hΔ.trans hΛ,?_,fun _ hz => le_of_not_gt (mem_filter.mp (hΔ hz)).2,
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2⟩
  have ht := motionOne.toPlate.discard hh hi hu hv he hf hk
  have hs := bad_price hi hu hv he hh (Γ := Λ) (f := g)
    (fun z hz => hf z (hΛ hz)) motionOne.ν
  have hb := Nat.mul_le_mul_right (6*E) hn
  change 312 * _ ≤ _ at hs
  change _ ≤ 131168*(6*E) at hb
  rw [add_mul]
  omega
end Miss.Motion
end Pressure
end Quartz72
end
end

/- QuartzMissPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
open Axis
open Stage
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
open Axis.Shared
theorem close (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hb : degreeOf 0 (slope P) = 3)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5)
    (C : Centered P)
    (hord : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hn : cnt q 4 ≤ ht P-4*d₀)
    (hr : cnt q 3+cnt q 5+cnt q 4 ≤ d₀+B.natDegree+a+2*(ht P-4*d₀))
    (hj : cnt q 5 ≤ 95) (hl : 391972*E < Γ.card) :
    Γ.card ≤ 391972*E := by
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hc := Stage.motion (cnt_le q 3) hn hord
    (show B.natDegree ≤ a+5505 by have := hh.upper; omega) hr
  have hx := Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) hord
  have hn' : cnt q 4 ≤ motionOne.fourthCap := by
    exact le_min (cnt_le q 4) ((hc.2.1.trans hc.2.2.1).trans (Nat.add_le_add_left hj _))
  obtain ⟨D⟩ := standard C
  obtain ⟨Λ,_,hs,hreg⟩ := keep D hg hu.le hv.le hb
    (by omega : degreeOf 3 P ≤ E) hE (hc.2.2.1.trans (by omega))
  let C₀ : Supply P E := ⟨D,Λ,by omega,fun y hy => (hreg y hy).1,hi,hu,hv,he⟩
  obtain ⟨Δ,hΔ,hcost,hu',hv'⟩ := retain hprofile hi hu.le hv he hz hj hn'
  have hva := motionOne_valid _ _ _ _ _ _ _ (Nat.zero_le _) hj ha hc
    (count_four q) (motionOne.lower_bound q a)
  have hd := motionOne.budgetShift motionOne_safe motionOne_match hq ha hE
    (show degreeOf 3 P ≤ E by omega) (quartic_ht hu) hva
  have ht := reach (m := 61) (u := 164) (k := 26) (h := motionOne.altitude q a)
    C₀ hE hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
    (fun z hz' => hz z (hΔ hz')) he (motionOne.bounds motionOne_safe ha hE hx q)
    le_rfl hu' hv' hd
  exact (show Γ.card ≤ Γ.card - Δ.card + Δ.card by omega).trans
    (Plate.rate (s := 264) (w := 23) hE (show 84+3*23 ≤ 448 by decide)
      (show (10000+89000*(84+3*23-1))*(264+23)+10000*(motionOne.dropped+2523)
        ≤ 10000*391970 by decide) hcost ht)
end Miss.Motion
end Pressure
end Quartz72
end
end

/- QuartzProjectTall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {H : Law} {f : Decoders}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem center_tall (h : Input r g t B V F a w) (hE : 2130706434 ≤ E)
    (hc : Tall h E) (ho : Output B V F g f w t) (hΓ : Γ ⊆ t)
    (hg : GridData (frame r B V F w) (raw f) Γ) (hp : Solves (raw f) Γ P)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P + 4 ≤ E)
    (htall : 1000000000 ≤ degreeOf 3 P)
    (hq : ∀ i, q i ≤ 5) (hh : Exact (frame r B V F w) P q) (C : Centered P)
    (ht : d₀+3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4) :
    Γ.card ≤ 391972*E := by
  rcases index_or_price hg hi hu hv hb he hE hp hq hh ht with hcost|⟨hn,hx,_,hz⟩
  · exact hcost.trans (Nat.mul_le_mul_right _ (by decide))
  by_cases hl : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205168*1476+2052*min (Pressure.ht P-4*d₀) 268700
  · exact (hg.wide_sharp hi hu hv hh hp hE (by omega) hq hl).trans
      (Nat.mul_le_mul_right _ (by decide))
  by_cases hbad : Γ.card ≤ 391972*E
  · exact hbad
  have hw : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0 := by
    by_contra! hneg
    obtain ⟨z,hz',y,hy',hw⟩ := hneg
    have hm := wedge_cap h hh hu.le hv.le hz' hy' hw
    apply hbad
    by_cases hj0 : cnt q 5 ≤ 95
    · exact Miss.Motion.close h ho hΓ hg hi hu hv hb hh hp he hE hq C ht hx hm hj0
        (lt_of_not_ge hbad)
    · exact Miss.Stage.moving hj0 h ho hΓ hg hi hu hv hh hp he hE hq ht hx hm
  rcases fixed_cap h hΓ hg hh (show degreeOf 3 P ≤ E by omega) hE hu.le hv.le hb hw
    with hsmall|hnx
  · omega
  by_cases hrow : 2*cnt q 3+cnt q 4+2*cnt q 5 ≤
      3*d₀+2*(Pressure.ht P-4*d₀)+3*a+B.natDegree
  · exact price h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hrow
  have hc' : EqualMoments h P := fun h₁ h₂ hw U T hs =>
    compatible h hh hg hu hv.le hrow hw h₁ h₂ U T hs
  rcases Forced.pressure hg hh hi hu hv hb he hE hp hq ht (lt_of_not_ge hl) hn.le hx hz
    with hs|⟨h₁,h₂,h₃,hf⟩
  · exact hs
  obtain ⟨D⟩ := standard C
  obtain ⟨z,hz,U,hU,hN,hI,hf',htip⟩ := chosen D hg hh hi hu hv hb he hE hp ht
    (lt_of_not_ge hl) hx hf
  by_cases hjoint : 2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(Pressure.ht P-4*d₀)+6*a+2*B.natDegree
  · exact joint_price h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hjoint
  have hlim : Pressure.ht P-4*d₀ ≤ 305835 := by
    have ht₁ := cnt_le q 3
    have ht₂ := cnt_le q 4
    have ht₃ := cnt_le q 5
    unfold sites d₀ at *
    omega
  obtain ⟨hd,Δ,hΔ,hs,hy⟩ := many h hΓ hg hu hv hb he hE hh hlim hjoint hw hc' D hz U hU hN hf'
    (lt_of_not_ge hbad)
  exact False.elim <| hc ⟨f,Γ,P,q,ho,hΓ,hg,hp,hi,hu,hv,hb,he,hq,hh,ht,hn,hnx,lt_of_not_ge hl,h₁,h₂,h₃,
    lt_of_not_ge hrow,lt_of_not_ge hjoint,hw,hc',hf,D,z,hz,U,hU,hN,hI,hf',htip,hd,Δ,hΔ,hs,hy,hE,
    lt_of_not_ge hbad⟩ htall
end Shared
end Axis
end Pressure
end Quartz72
end
end
/- QuartzProjectReduction -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {H : Law} {f : Decoders}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem piece_tall (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Irreducible H) (hvH : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (huH : jetDegree H ≤ 4)
    (ha : degreeOf 2 H ≤ 450000) (hs : seedDegree H ≤ E)
    (hc : Counts g Γ H) (hl : Tall h E) :
    Γ.card ≤ 391972*E := by
  by_cases hb : degreeOf 0 (slope P) ≤ 2
  · refine quartic_piece ho h hΓ hg hp hi hu hv hb he hE (by decide) ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ hn
    omega
  have hud := slope_deg P
  have hu' : jdeg P = 4 := by omega
  have hb' : degreeOf 0 (slope P) = 3 := by omega
  by_cases htall : degreeOf 3 P < 1000000000
  · exact (short_price h ho hΓ hh hvH hw huH ha hs hE hc hi.ne_zero hv.le hu htall hp).trans
      (Nat.mul_le_mul_right E (by decide))
  by_cases ht : ∀ a b c, Pressure.triangle P a b c = 0
  · rcases center_or_small hg hu hb' he hE ht with hsmall|hcenter
    · omega
    obtain ⟨C⟩ := hcenter
    obtain ⟨q,hq,hq'⟩ := exists_profile₄ (frame r B V F w) hi hu hv
    rcases lt_or_ge (d₀+3*(Pressure.ht P-4*d₀))
        (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hlim|hlim
    · exact center_tall h hE hl ho hΓ hg hp hi hu' hv hb' he (le_of_not_gt htall) hq hq' C hlim
    · exact hg.ordered hi hu' hv hb' he hE hp hq hq' hlim
  · push Not at ht
    obtain ⟨a,b,c,ht⟩ := ht
    exact hg.nonaffine hi hu' hv hb' he hE hp ht
theorem grid_tall (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hf : Solves (raw f) Γ P) (hn : P ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Irreducible H) (hvH : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (huH : jetDegree H ≤ 4)
    (ha : degreeOf 2 H ≤ 450000) (hs : seedDegree H ≤ E)
    (hc : Counts g Γ H) (hl : Tall h E) :
    Γ.card ≤ (391972+28)*E := by
  rw [Nat.add_mul]
  by_cases hz : degreeOf 1 P = 0
  · have hm : degreeOf 3 P ≤ E := by omega
    have hc := hg.values (Subset.refl _) hn hz ((degree0 P).trans hu) hm
      (by decide) (by decide) hf
    omega
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show degreeOf 1 P = 1 by omega)
  have hR := right_ne_zero_of_mul hn
  have hj : jdeg Q + jdeg R ≤ 4 := by
    rw [← show jdeg (Q*R) = jdeg Q + jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
    exact hu
  rw [degreeOf_mul_eq hi.ne_zero hR] at he hv
  have hzR : degreeOf 1 R = 0 := by omega
  let Δ := Γ.filter fun z => sample (raw f z) (label z) Q = 0
  let Ω := Γ.filter fun z => ¬sample (raw f z) (label z) Q = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ' : Solves (raw f) Δ Q := fun _ hz => (mem_filter.mp hz).2
  have hΩ' : Solves (raw f) Ω R := by
    intro z hz
    have hs := hf z (hΩ hz)
    rw [map_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
  have hr := hg.values hΩ hR hzR ((degree0 R).trans (show jdeg R ≤ 4 by omega))
    (show degreeOf 3 R ≤ E by omega) (by decide) (by decide) hΩ'
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  have hprice := piece_tall ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
    (by omega) hE hh hvH hw huH ha hs (fun z hz => hc z (hΔ hz)) hl
  omega
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzProjectDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {E : ℕ}
theorem tall_bound (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hE : 2130706434 ≤ E) (hn : Irreducible H)
    (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (ha : degreeOf 2 H ≤ 450000)
    (he : seedDegree H + 9 ≤ E) (hc : Counts g Γ H) (hl : Axis.Shared.Tall h E) :
    Γ.card ≤ 392000*E := by
  obtain ⟨f,hf⟩ := output_exists h
  have ht := bank_transfer h hf
  have hs : degreeOf 0 (pderiv 1 H) ≤ 3 := by
    have := slope_degree H
    omega
  obtain ⟨P,hp,hu,hv',hb,hz,hP⟩ := raw_quartic hn.ne_zero
    (ha.trans_lt (by decide)) hx hv.le hs le_rfl hc
  obtain ⟨Q,hq,hj,hl',_,hd,hQ⟩ :=
    ht.shift₄ hΓ hp hv' hu hb (show degreeOf 3 P+9 ≤ E by omega) hP
  have hg : GridData (frame r B V F w) (raw f) t :=
    ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => hf.degree h hz,
      fun _ hz => hf.hits h hz,ht.valuePrices h⟩
  exact Axis.Shared.grid_tall hf h hΓ (hg.mono hΓ) hQ hq hj hl' hd hE hn hv hw hx ha
    (by omega) hc hl
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.quartic_of_tall (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (ha : degreeOf 2 H ≤ 450000) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H)
    (hl : Pressure.Axis.Shared.Tall h (p*b+(degreeOf 2 H+100))) :
    Γ.card ≤ 392000*(p*b+(degreeOf 2 H+100)) := by
  exact Pressure.tall_bound h hΓ (by unfold Soft.Twist.p; omega) hn hx hv hw ha
    (by unfold seedDegree Soft.Twist.p; omega) hc hl
end Quartz72
end
end

/- QuartzDeckType -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {h : Input r g t B V F a w} (C₀ : Axis.Shared.Fixed h E)
theorem simple_entry (hb : Branch P A D) : Nonempty (Entry P A 4) := by
  obtain ⟨n,hlo,hhi,h₀,h₁⟩ := hb.exact
  rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
  · exact ⟨⟨.once,D,hb.same,rfl,h₀,h₁,by simp [Tag.moving],fun _ => hb,by simp [Tag.high]⟩⟩
  · exact ⟨⟨.twice,D,hb.same,rfl,h₀,h₁,by simp [Tag.moving],fun _ => hb,by simp [Tag.high]⟩⟩
theorem classify (hn : n ≤ 5)
    (h₀ : xVar^n ∣ A.shift C₀.P) (h₁ : ¬xVar^(n+1) ∣ A.shift C₀.P) :
    Nonempty (Entry C₀.P A n) := by
  interval_cases n
  · exact ⟨⟨.n₀,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · exact ⟨⟨.n₁,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · exact ⟨⟨.n₂,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · exact ⟨⟨.n₃,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · by_cases hf : line (A.move C₀.P) = 0 ∨ top (A.move C₀.P) = 0
    · exact ⟨⟨.forced,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],fun _ => hf⟩⟩
    by_cases hd : ∃ D, Branch C₀.P A D
    · obtain ⟨D,hD⟩ := hd
      exact simple_entry hD
    have hm : Mobile (A.move C₀.P) := by
      obtain ⟨hk,hl⟩ := not_or.mp hf
      refine ⟨hk,hl,fun j hj hz => ?_⟩
      obtain ⟨c,hc,ht⟩ := mode_scalar hj hz
      exact hd ⟨_,branch C₀ h₀ hk hl hc ht⟩
    exact ⟨⟨.mobile,A,rfl,rfl,h₀,h₁,fun _ => hm,by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · refine ⟨⟨.five,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],fun _ => Or.inl ?_⟩⟩
    rw [A.shift_scale] at h₀
    exact Apex.vanish_high (r := 4) ((A.move_slope _).trans C₀.slope_deg.le) h₀ (by decide)
theorem classify_all : Nonempty (∀ i, Entry C₀.P (frame r B V F w i) (C₀.q i)) := by
  exact ⟨fun i => Classical.choice
    (classify C₀ (C₀.max i) (C₀.exact_order.vanish i) (C₀.exact_order.exactOrder i))⟩
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckMiss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
namespace Entry
variable (e : Entry P A n) {u : Polynomial L}
def fixedMark (P : Panel) (A : Frame) : Polynomial L :=
  if line (A.move P) = 0 then top (A.move P) else line (A.move P)
theorem fixedMark_ne (hh : Ready (A.move P)) : fixedMark P A ≠ 0 := by
  rw [fixedMark]
  split
  · exact hh.nonempty.resolve_left (not_not.mpr ‹_›)
  · assumption
theorem fixedMark_bound (he : degreeOf 3 (A.move P) ≤ E) :
    (fixedMark P A).natDegree ≤ E := by
  rw [fixedMark]
  split <;> exact (Apex.face_degree ..).trans he
theorem forced_miss (hs : sample u z P = 0) (hf : e.tag.high) (hh : Ready (A.move P))
    (hm : ¬A.hit u z) : (fixedMark P A).eval z = 0 := by
  have he := residual_root hh hs hm
  rcases e.forced hf with hk|hl
  · rw [fixedMark,ite_eq_left hk]
    rw [hk,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hm)
  · rw [hl,Polynomial.eval_zero,zero_mul] at he
    rw [fixedMark]
    split
    · rw [hl,Polynomial.eval_zero]
    · exact he.symm
def stationary (e : Entry P A n) (u : Polynomial L) (z : L) : Prop :=
  ¬A.hit u z ∧ (e.tag.simple ∨ e.tag.high) ∧ (fixedMark P A).eval z = 0
def variableMiss (g : ℕ) (u : Polynomial L) (z : L) : Prop :=
  ¬A.hit u z ∧ e.tag.moving ∧ (Site.mark (A.move P) g).eval z = 0
theorem at_branch (hs : sample u z P = 0) (hf : e.tag.simple) (hm : ¬A.hit u z)
    (hx : ¬e.stationary u z) : e.D.hit u z := by
  refine (e.branch hf).hit hs hm ?_
  intro hz
  apply hx
  exact ⟨hm,Or.inl hf,by rw [fixedMark,ite_eq_right (e.branch hf).active,hz]⟩
theorem order_ge (hf : e.tag.simple ∨ e.tag.high ∨ e.tag.moving) : 4 ≤ n := by
  rw [← e.main]
  unfold Tag.simple Tag.high Tag.moving at hf
  rcases hf with (h|h)|(h|h)|h <;> rw [h] <;> decide
theorem ready_here (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : xVar^n ∣ A.shift P) (hf : e.tag.simple ∨ e.tag.high ∨ e.tag.moving) :
    Ready (A.move P) :=
  ready hi hu hv ((pow_dvd_pow _ (e.order_ge hf)).trans hh)
theorem alt_credit (hs : sample u z P = 0) (hm : ¬A.hit u z) (hx : ¬e.stationary u z) :
    ∃ D : Frame, D.α = A.α ∧ D.hit u z ∧ xVar^e.tag.credit ∣ D.shift P := by
  by_cases hf : e.tag.simple
  · have ht : e.tag.credit = e.tag.second := by
      rcases hf with h|h <;> rw [h] <;> rfl
    exact ⟨_,e.same,e.at_branch hs hf hm hx,ht ▸ e.action⟩
  · have ht : e.tag.credit = 0 := by
      cases h : e.tag <;> simp [h,Tag.simple,Tag.credit] at hf ⊢
    rw [ht]
    exact Projection.Allowed.zero A P u z
end Entry
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckPlan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
structure Plan where
  B : ℕ
  w : ℕ
  m : ℕ
  k : ℕ
  bM : ℕ
  b₁ : ℕ
  b₂ : ℕ
  b₄ : ℕ
  b₅ : ℕ
namespace Plan
variable (d : Plan) (c : Tag)
def bonus : Tag → ℕ
  | .mobile => d.bM
  | .once => d.b₁
  | .twice => d.b₂
  | .forced => d.b₄
  | .five => d.b₅
  | _ => 0
def gain := d.bonus c + d.k*c.credit
def pay := d.m + d.gain c - d.k*c.main
def pulse := if c.moving then d.bM else 0
def backup := if c.simple then d.bonus c else 0
def penalty := max (max (d.gain .once) (d.gain .twice)) (max d.b₄ d.b₅)
theorem ordinary (h : ¬ c.simple) (h' : ¬ c.moving) (h'' : ¬ c.high) :
    d.bonus c = 0 := by
  cases c <;> simp [Tag.simple,Tag.moving,Tag.high,bonus] at *
theorem stationary (h : c.simple ∨ c.high) : d.gain c ≤ d.penalty := by
  rcases h with (rfl|rfl)|(rfl|rfl)
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · simp only [gain,bonus,Tag.credit,mul_zero,add_zero]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · simp only [gain,bonus,Tag.credit,mul_zero,add_zero]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
def primary (t : I → Tag) : Scheme := ⟨d.B,d.w,fun i => d.pay (t i)⟩
def alternate (t : I → Tag) : Scheme := ⟨d.B,d.w,fun i => d.backup (t i)⟩
variable (e : Entry P A n) (u : Polynomial L) (z : L)
def borrow := if A.hit u z then n else if e.stationary u z then 0 else e.tag.credit
def earn := if A.hit u z then d.pay e.tag else
  if e.stationary u z ∨ e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem point :
    (if A.hit u z then d.m else 0) + d.gain e.tag ≤
    d.earn e u z + d.k*borrow e u z +
      (if e.stationary u z then d.penalty else 0) +
      (if e.variableMiss d.bM u z then d.bM else 0) := by
  by_cases hh : A.hit u z
  · rw [ite_eq_left hh,earn,ite_eq_left hh,borrow,ite_eq_left hh,pay,e.main]
    omega
  rw [ite_eq_right hh,earn,ite_eq_right hh,borrow,ite_eq_right hh,zero_add]
  by_cases hx : e.stationary u z
  · simp only [ite_eq_left hx]
    have hp := d.stationary _ hx.2.1
    omega
  simp only [ite_eq_right hx,add_zero]
  by_cases hy : e.variableMiss d.bM u z
  · rw [ite_eq_left hy]
    have hb : e.tag = .mobile := hy.2.1
    rw [gain,hb,bonus]
    omega
  · rw [ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
    omega
end Plan
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckCards -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {n g l E : ℕ} {z : L}
variable {u : Polynomial L} {f : K → Polynomial L} {Γ : Finset K} {d : Plan}
def Cards (P : Panel) (A : I → Frame) (q : I → ℕ) := ∀ i, Entry P (A i) (q i)
namespace Cards
variable (R : Cards P A q)
def tags (i : I) := (R i).tag
def alt (i : I) := (R i).D
def second (i : I) := (R.tags i).second
def mobile (d : Plan) (i : I) := d.pulse (R.tags i)
theorem exact : Exact R.alt P R.second :=
  ⟨fun i => (R i).action,fun i => (R i).sharp⟩
def stationary (u : Polynomial L) (z : L) (i : I) := (R i).stationary u z
def drift (d : Plan) (u : Polynomial L) (z : L) (i : I) := (R i).variableMiss d.bM u z
def fixedLoss (u : Polynomial L) (z : L) := (univ.filter (R.stationary u z)).card
def movingLoss (d : Plan) (u : Polynomial L) (z : L) := (univ.filter (R.drift d u z)).card
theorem sites (d : Plan) (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hp : Solves f Γ P)
    (i : I) : Pulse.Site P (A i) f Γ E (R.mobile d i) := by
  refine ⟨?_,((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he),hp⟩
  intro hn
  have hm : (R i).tag.moving := by
    by_contra h
    simp [mobile,tags,Plan.pulse,h] at hn
  exact (R i).ready_here hi hu hv (hh.vanish i) (Or.inr (Or.inr hm))
theorem allowed (hh : Exact A P q) (hp : sample u z P = 0) :
    Projection.Allowed A P u z (fun i => Plan.borrow (R i) u z) := by
  intro i
  dsimp only [Plan.borrow]
  split
  · exact ⟨A i,rfl,by assumption,hh.vanish i⟩
  · split
    · exact Projection.Allowed.zero _ _ _ _
    · exact (R i).alt_credit hp (by assumption) (by assumption)
def pay (d : Plan) (u : Polynomial L) (z : L) (i : I) := d.earn (R i) u z
def gain (d : Plan) := ∑ i, d.gain (R.tags i)
theorem sum_condition (d : Plan) (u : Polynomial L) (z : L) :
    d.m * score A u z + R.gain d ≤
      (∑ i, R.pay d u z i) + d.k * (∑ i, Plan.borrow (R i) u z) +
        d.penalty*R.fixedLoss u z + d.bM*R.movingLoss d u z := by
  have ht := Finset.sum_le_sum (s := univ) (fun i _ => d.point (R i) u z)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at ht
  unfold score gain pay movingLoss fixedLoss stationary drift tags
  rw [Nat.mul_comm d.m,Nat.mul_comm d.penalty,Nat.mul_comm d.bM]
  exact ht
end Cards
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {n g l E : ℕ} {z : L}
variable {u : Polynomial L} {f : K → Polynomial L} {Γ : Finset K} {d : Plan}
namespace Cards
variable (R : Cards P A q)
theorem trained_at {p : Scheme} (ht : trained₄ A q p P Q) (hp : sample u z P = 0)
    (i : I) (hh : (A i).hit u z) :
    (Polynomial.X - Polynomial.C (A i).α)^p.need i ∣ sample u z Q := by
  obtain ⟨M,hM⟩ := ht i
  have he := (A i).contact_at hh hM
  rwa [map_sub,map_mul,hp,zero_mul,sub_zero] at he
theorem contact (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) {y : K} (hy : y ∈ Γ) (hp : sample (f y) (label y) P = 0)
    (ht : trained₄ A q (d.primary R.tags) P Q)
    (ht' : trained₄ R.alt R.second (d.alternate R.tags) P Q)
    (hm : Pulse.trained P Q A f Γ (R.mobile d)) (i : I) :
    (Polynomial.X-Polynomial.C (A i).α)^(R.pay d (f y) (label y) i) ∣ sample (f y) (label y) Q := by
  let e := R i
  rw [pay,Plan.earn]
  split
  · exact trained_at ht hp i (by assumption)
  · rename_i hmiss
    split
    · rw [pow_zero]; exact one_dvd _
    · rename_i hn
      obtain ⟨hx,hy'⟩ := not_or.mp hn
      by_cases hs : e.tag.simple
      · have hd := trained_at ht' hp i (e.at_branch hp hs hmiss hx)
        have ha : (R.alt i).α = (A i).α := e.same
        have hb : (d.alternate R.tags).need i = d.bonus (R i).tag :=
          ite_eq_left hs
        rwa [ha,hb] at hd
      by_cases hm' : e.tag.moving
      · have hz : (Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y) ≠ 0 := by
          have hd : R.mobile d i = d.bM := ite_eq_left hm'
          rw [hd]
          exact fun hh => hy' ⟨hmiss,hm',hh⟩
        have hh := hm y hy i hmiss hz
        have hb : R.mobile d i = d.bonus (R i).tag := by
          unfold mobile tags Plan.pulse
          change (if e.tag.moving then d.bM else 0) = d.bonus e.tag
          rw [ite_eq_left hm',show e.tag = .mobile from hm']
          rfl
        rwa [hb] at hh
      have hf : ¬ e.tag.high := by
        intro he
        have hr := e.ready_here hi hu hv (hh.vanish i) (.inr (.inl he))
        exact hx ⟨hmiss,.inr he,e.forced_miss hp he hr hmiss⟩
      rw [d.ordinary _ hs hm' hf,pow_zero]
      exact one_dvd _
theorem credit {μ ν : ℕ} (hh : Exact A P q) (hp : sample u z P = 0)
    (ha : target ≤ score A u z) (hl : Projection.Loan A P u z)
    (hs : R.fixedLoss u z ≤ μ) (hm : R.movingLoss d u z ≤ ν) :
    d.m*target + R.gain d ≤ (∑ i, R.pay d u z i) + d.k*ht P + d.penalty*μ + d.bM*ν := by
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left d.m ha) _).trans
    ((R.sum_condition d u z).trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left d.k (hl _ (R.allowed hh hp))) _) (Nat.mul_le_mul_left _ hs))
        (Nat.mul_le_mul_left _ hm)))
end Cards
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckLoss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {n g l E : ℕ} {z : L}
variable {u : Polynomial L} {f : K → Polynomial L} {Γ : Finset K} {d : Plan}
namespace Cards
variable (R : Cards P A q)
def count (t : I → Tag) (s : Tag → Prop) := (univ.filter fun i => s (t i)).card
def still (c : Tag) : Prop := c.simple ∨ c.high
theorem debit {s : Tag → Prop} (U : K → I → Prop)
    {m : ℕ} (hh : ∀ i, (Γ.filter fun y => U y i).card ≤ if s (R.tags i) then E else 0) :
    (m+1)*(Γ.filter fun y => m < (univ.filter (U y)).card).card ≤ count R.tags s * E := by
  let j (i : I) := if s (R.tags i) then 5 else 0
  have he (i : I) : 5 ≤ j i ↔ s (R.tags i) := by by_cases h : s (R.tags i) <;> simp [j,h]
  unfold count
  simpa only [he] using charge_select Γ j U (m := m) (E := E)
    (fun i => by simpa only [he] using hh i)
theorem fixed_debit (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (f : K → Polynomial L)
    (Γ : Finset K) (μ : ℕ) :
    (μ+1)*(Γ.filter fun y => μ < R.fixedLoss (f y) (label y)).card ≤
      count R.tags still * E := by
  refine R.debit (fun y => R.stationary (f y) (label y)) ?_
  intro i
  split
  · rename_i hf
    have hp : (R i).tag.simple ∨ (R i).tag.high ∨ (R i).tag.moving :=
      Or.imp_right Or.inl hf
    have hr := (R i).ready_here hi hu hv (hh.vanish i) hp
    have hd := ((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (Entry.fixedMark_ne hr) label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2.2)).trans (Entry.fixedMark_bound hd)
  · rename_i hf
    have hz : (Γ.filter fun y => R.stationary (f y) (label y) i) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => hf (mem_filter.mp h).2.2.1)
    rw [hz,card_empty]
theorem mobile_debit (hu : jdeg P ≤ 4) (he : degreeOf 3 P + 4 ≤ E)
    (hd : d.bM ≤ 128) (f : K → Polynomial L) (Γ : Finset K) (ν : ℕ) :
    (ν+1)*(Γ.filter fun y => ν < R.movingLoss d (f y) (label y)).card ≤
      count R.tags Tag.moving * ((d.bM+4)*E) := by
  refine R.debit (fun y => R.drift d (f y) (label y)) ?_
  intro i
  split
  · rename_i hf
    have hn := (R i).mobile hf
    have he' := ((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (hn.mark_ne hd) label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2.2)).trans (mark_degree he' _)
  · rename_i hf
    have hz : (Γ.filter fun y => R.drift d (f y) (label y) i) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => hf (mem_filter.mp h).2.2.1)
    rw [hz,card_empty]
end Cards
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders}
def usage (n c : ℕ) := 10000*n + 10000*c + 89000*(n-1)*c
theorem debit_price {j n μ E : ℕ} (hh : (μ+1)*j ≤ n*E) :
    j ≤ ((n+μ)/(μ+1))*E := by
  have hle : n ≤ (μ+1)*((n+μ)/(μ+1)) := by
    have hm := Nat.mod_lt (n+μ) (show 0 < μ+1 by omega)
    have he := Nat.mod_add_div (n+μ) (μ+1)
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ μ)
  exact hh.trans ((Nat.mul_le_mul_right E hle).trans (by rw [mul_assoc]))
end Deck
end Pressure
end Quartz72
end
end

/- QuartzDeckPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {s n o : ℕ}
def lost (d : Plan) (t : I → Tag) (μ ν : ℕ) :=
  (Cards.count t Cards.still + μ)/(μ+1) +
    (Cards.count t Tag.moving*(d.bM+4)+ν)/(ν+1)
theorem price {e : ℕ} (hmin : 1000000000 ≤ e) (hE : e ≤ E) (hn : n ≤ 448)
    (hprice : (10000+89000*(n-1))*s + 10000*(o+1) ≤ 10000*391863) :
    usage n (s*e+n) + 10000*(o*E) ≤ 10000*(391863*E) := by
  have hsmall : 10000*n+10000*n+89000*(n-1)*n ≤ 10000*E := by
    have hc := Nat.mul_le_mul (show n-1 ≤ 448 by omega) hn
    rw [mul_assoc]
    omega
  have hs := Nat.mul_le_mul_right E hprice
  rw [add_mul, mul_assoc _ (o+1),add_mul o 1,one_mul] at hs
  have h₁ := Nat.mul_le_mul_left ((10000+89000*(n-1))*s) hE
  unfold usage
  calc
    _ = 10000*n+10000*n+89000*(n-1)*n + (10000+89000*(n-1))*s*e + 10000*(o*E) := by ring
    _ ≤ _ := by
      rw [mul_assoc 10000 391863] at hs
      rw [Nat.mul_add 10000 (o*E) E] at hs
      omega
end Deck
end Pressure
end Quartz72
end
end

/- QuartzProjectSeparate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
open Axis.Shared
abbrev Band := Polynomial Poly
def Split (P Q : Panel) : Prop := ∃ b R,
  zp b * P = R + zVar^(40000000+4)*Q ∧ degreeOf 3 R < 40000000
theorem split_companion (hn : P ≠ 0) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hh : ht P < 900001) (he : 40000004 ≤ degreeOf 3 P) :
    ∃ J : Companion P, Split P J.Q := by
  obtain ⟨b,hb,hl,hg⟩ := gap P (l := 900001) (r := 4) (k := 40000000) (by decide)
  have h₀ : zp b * P ≠ 0 := mul_ne_zero (zp_ne hb) hn
  have hd : ∀ d ∈ (zp b*P).support, d 3 < 40000000 ∨ 40000000+4 ≤ d 3 := fun _ => blank hu hv hh hg
  obtain ⟨R,Q,hq,hR,h₁,h₂⟩ := cut (by decide : 0 < 40000000) hd
  obtain ⟨hr,hr',hrv,hrs⟩ := sub_caps h₁
  obtain ⟨htt,hj,hv',hs⟩ := sub_caps h₂
  obtain ⟨h₃,h₄,h₅⟩ := zp_caps b
  have hj' : jdeg (zp b * P) = jdeg P := by
    rw [jdeg,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₃,zero_add]
    rfl
  have ht' : ht (zp b * P) = ht P := by
    rw [ht,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₅,zero_add]
    rfl
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at hq
    rw [← hq,degreeOf_mul_eq (zp_ne hb) hn] at hR
    omega
  have hd' : degreeOf 3 Q < degreeOf 3 P := by
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (zp_ne hb) hn,
      degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
    have hs' := zp_degree b
    omega
  have hpn : zVar^(40000000+4)*Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
  refine ⟨⟨Q,fun hd => hd'.not_ge (deg_dvd 3 hd hQ),?_,?_,hd',?_,?_⟩,b,R,hq,hR⟩
  · have hs : jdeg Q ≤ jdeg (zVar^(40000000+4)*Q) := by
      rw [jdeg,jdeg,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (hj.trans (hj'.le.trans hu))
  · exact (deg_dvd 1 (dvd_mul_left ..) hpn).trans
      (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
  · have hs : ht Q ≤ ht (zVar^(40000000+4)*Q) := by
      rw [ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (htt.trans ht'.le)
  · exact fun A _ => inherits hq hR (hr'.trans (hj'.le.trans hu)) A
def expand (u : Poly) : Panel →+* Band :=
  eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C u,Polynomial.C u.derivative,Polynomial.C Polynomial.X,Polynomial.X]
theorem expand_eval (u : Poly) (P : Panel) (z : L) :
    (expand u P).eval (Polynomial.C z) = sample u z P := by
  have h : ((Polynomial.evalRingHom (Polynomial.C z)).comp (expand u)) = sample u z := by
    ext i <;> simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,expand,sample,insert,
      eval₂Hom_C,eval₂Hom_X',Polynomial.eval_C]
    fin_cases i <;> simp
  exact DFunLike.congr_fun h P
theorem expand_degree (u : Poly) (P : Panel) :
    (expand u P).natDegree ≤ degreeOf 3 P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [expand,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  change (Polynomial.C (Polynomial.C (P.coeff d)) *
    ((Polynomial.C u : Band)^d 0 * Polynomial.C u.derivative^d 1 *
       Polynomial.C Polynomial.X^d 2 * Polynomial.X^d 3)).natDegree ≤ _
  rw [← map_pow Polynomial.C,← map_pow Polynomial.C,← map_pow Polynomial.C,
    ← map_mul Polynomial.C,← map_mul Polynomial.C]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
  rw [Polynomial.natDegree_X_pow]
  exact le_degreeOf_of_mem_support _ hd
end Projection
end Pressure
end Quartz72
end
end

/- QuartzProjectGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
open Axis.Shared
structure Gate (D : Panel → Panel) : Prop where
  simple : ∀ P Q, D (P+Q) = D P+D Q
  pure : ∀ (b : Poly) Q, D (zp b*Q) = zp b*D Q
  degree : ∀ P, degreeOf 3 (D P) ≤ degreeOf 3 P
theorem Gate.iter {D : Panel → Panel} (g : Gate D) (i : Fin 4) (hi : i=0 ∨ i=1) :
    Gate (fun P => pderiv i (D P)) := by
  refine ⟨fun P Q => by rw [g.simple,map_add],fun b Q => ?_,
    fun P => (degreeOf_pderiv_le ..).trans (g.degree P)⟩
  have h : degreeOf i (zp b) = 0 := by
    rcases hi with rfl|rfl
    · exact Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg b).le)
    · exact Nat.eq_zero_of_le_zero ((degree1 _).trans (zp_jdeg b).le)
  rw [g.pure,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h,zero_mul,zero_add]
theorem gate_slope : Gate slope :=
  (show Gate id from ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => le_rfl⟩).iter 1 (Or.inr rfl)
theorem gate_tip : Gate tip :=
  (gate_slope.iter 0 (Or.inl rfl)).iter 0 (Or.inl rfl)
theorem gate_crown : Gate crown := gate_tip.iter 0 (Or.inl rfl)
variable {D : Panel → Panel} {H J : Band}
def equation (u : Poly) (D : Panel → Panel) (H J : Band) (P : Panel) :=
  H*expand u (D P)-J*expand u (crown P)
theorem equation_bound (u : Poly) (g : Gate D) (hh : H.natDegree ≤ 3)
    (hj : J.natDegree ≤ 3) (P : Panel) :
    (equation u D H J P).natDegree ≤ degreeOf 3 P+3 := by
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · rw [Nat.add_comm]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hh ((expand_degree ..).trans (g.degree _)))
  · rw [Nat.add_comm]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hj ((expand_degree ..).trans (gate_crown.degree _)))
theorem seed_eq (u : Poly) (g : Gate D) (hh : H.natDegree ≤ 3)
    (hj : J.natDegree ≤ 3) {Δ : Finset K} (hc : degreeOf 3 P+3 < Δ.card)
    (he : ∀ y ∈ Δ, H.eval (Polynomial.C (label y))*sample u (label y) (D P) =
      J.eval (Polynomial.C (label y))*sample u (label y) (crown P)) :
    equation u D H J P = 0 := by
  by_contra hn
  have hi : Function.Injective (fun y => Polynomial.C (label y)) :=
    Polynomial.C_injective.comp label.injective
  refine hc.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
    hi.injOn ?_).trans (equation_bound u g hh hj _))
  intro y hy
  rw [equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
    expand_eval,expand_eval,he y hy,sub_self]
theorem split_eq (u : Poly) (g : Gate D) (hh : H.natDegree ≤ 3) (hj : J.natDegree ≤ 3)
    (hs : Split P Q) (he : equation u D H J P = 0) : equation u D H J Q = 0 := by
  obtain ⟨b,R,hr,hk⟩ := hs
  have hp : equation u D H J (zp b*P) = 0 := by
    unfold equation at *
    rw [g.pure,gate_crown.pure,map_mul,map_mul]
    linear_combination expand u (zp b)*he
  rw [hr] at hp
  have hc : equation u D H J R + Polynomial.X^(40000000+4)*equation u D H J Q = 0 := by
    unfold equation at *
    rw [g.simple,gate_crown.simple,← zp_X,← map_pow,g.pure,gate_crown.pure,map_add,map_add,
      map_mul,map_mul,map_pow,zp_X,map_pow,show expand u zVar = Polynomial.X from eval₂Hom_X' ..] at hp
    linear_combination hp
  by_contra hn
  have ht := equation_bound u g hh hj R
  rw [eq_neg_of_add_eq_zero_left hc,Polynomial.natDegree_neg,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,Polynomial.natDegree_X_pow] at ht
  omega
end Projection
end Pressure
end Quartz72
end
end

/- QuartzProjectPhase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
theorem moment_form (W : Root P (label z)) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P ≤ 1) (u : Poly) :
    6*W.Q^2*sample u (label z) (slope P) =
      W.I₀ + 3*W.adjust u*central W + W.R*W.adjust u^3 := by
  rw [W.identity hu hv u,central_eq W hu hv u]
  ring
def side {S : Type} [CommRing S] (I H G R f N : S) :=
  I*f^3 + H*f^2*N + G^3*R*N^3
theorem side_identity (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hf : J.form 0 0 = 0) (ht : J.tangent 0 0 = 0) (u : Poly) :
    (6*J.W.Q^3*J.g^3*J.W.R)*sample u (label y) (slope P) =
      side J.W.I₀ (3*J.g*central J.W) J.g J.W.R J.f (J.Y₀.adjust u) *
      sample u (label y) (crown P) := by
  have h₀ := J.phase_of_form hu hv hf
  have h₁ : J.f^2*J.Y₀.R*central J.W = J.g^2*J.W.R*central J.Y₀ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show J.other = 0 by rw [← J.other_eq hu hv 0 0,ht,mul_zero])).resolve_left J.bn
  have h₂ := moment_form J.Y₀ hu hv u
  rw [J.same] at h₂
  rw [sample_fixed (crown_fixed hu) u 0,← J.Y₀.lead,J.same,side]
  linear_combination J.W.Q*J.g^3*J.W.R*h₂ - J.W.Q*h₀ -
    3*J.W.Q*J.g*J.Y₀.adjust u*h₁
open Projection
def affineBand (a b : Poly) : Band := Polynomial.C a + Polynomial.X*Polynomial.C (b-a)
theorem affine_deg (a b : Poly) : (affineBand a b).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le ..).trans
  exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
theorem affine_eval (a b : Poly) (z : L) : (affineBand a b).eval (Polynomial.C z) =
    a+Polynomial.C z*(b-a) := by simp [affineBand]
theorem side_degree (I H G R : Poly) {f N : Band} (hf : f.natDegree ≤ 1) (hN : N.natDegree ≤ 1) :
    (side (Polynomial.C I) (Polynomial.C H) (Polynomial.C G) (Polynomial.C R) f N).natDegree ≤ 3 := by
  unfold side
  refine (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
  · refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_pow]
    omega
  · rw [mul_assoc]
    refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_pow]
    omega
  · rw [← map_pow Polynomial.C,← map_mul Polynomial.C]
    refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_pow]
    omega
end Link
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzProjectAligned -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Link
variable {G : Panel}
theorem ample : degreeOf 3 C₀.P+3 < C₀.Δ.card := by
  have := C₀.seed
  have := C₀.size
  have := C₀.reduction
  have := C₀.lower
  omega
theorem tip_relation (hs : Split C₀.P G) (z : L) :
    C₀.D.Q*sample 0 z (tip G) = C₀.D.N z*sample 0 z (crown G) := by
  let H := Polynomial.C C₀.D.Q
  let J := affineBand (C₀.D.N 0) (C₀.D.N 1)
  have hh : H.natDegree ≤ 3 := by simp [H]
  have hj : J.natDegree ≤ 3 := (affine_deg ..).trans (by decide)
  have hp : Projection.equation 0 tip H J C₀.P = 0 := by
    refine seed_eq _ gate_tip hh hj C₀.ample fun y _ => ?_
    dsimp only [H,J]
    rw [Polynomial.eval_C,affine_eval,← C₀.D.affine]
    exact C₀.D.identity _
  have hq := congrArg (Polynomial.eval (Polynomial.C z)) (split_eq _ gate_tip hh hj hs hp)
  dsimp only [Projection.equation,H,J] at hq
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,expand_eval,
    Polynomial.eval_zero,Polynomial.eval_C,affine_eval,← C₀.D.affine] at hq
  exact sub_eq_zero.mp hq
theorem slope_relation (hs : Split C₀.P G) (z : L) (u : Poly) :
    sample u z (slope G) * sample u z (crown C₀.P) =
    sample u z (slope C₀.P) * sample u z (crown G) := by
  let Z₀ := Sheet.lift (F C₀.z)
  let H := 6*C₀.U.Q^3*Z₀^3*C₀.U.R
  let L₀ := affineBand (Sheet.lift (F 0)) (Sheet.lift (F 1))
  let N := affineBand (C₀.D.N 0+C₀.D.Q*u) (C₀.D.N 1+C₀.D.Q*u)
  let J := side (Polynomial.C C₀.U.I₀) (Polynomial.C (3*Z₀*central C₀.U))
    (Polynomial.C Z₀) (Polynomial.C C₀.U.R) L₀ N
  have hj : J.natDegree ≤ 3 := side_degree _ _ _ _ (affine_deg ..) (affine_deg ..)
  have hh : (Polynomial.C H : Band).natDegree ≤ 3 := by simp
  have hp : Projection.equation u slope (Polynomial.C H) J C₀.P = 0 := by
    refine seed_eq _ gate_slope hh hj C₀.ample fun y hy => ?_
    obtain ⟨_,_,T,hT,hq,hw,hf,ht⟩ := C₀.pairs y hy
    have hl : L₀.eval (Polynomial.C (label y)) = Sheet.lift (F y) := by
      rw [affine_eval,h.affine y,map_add,map_mul,lift_C,map_sub]
    have hn : N.eval (Polynomial.C (label y)) = T.adjust u := by
      rw [affine_eval,Root.adjust,hq,C₀.sameQ,hT,C₀.D.affine (label y)]
      ring
    simp only [J,side,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,hl,hn]
    exact (Link.join h hq hw).side_identity C₀.jet.le C₀.slope_deg.le hf ht u
  have he (D : Panel) (hd : Projection.equation u slope (Polynomial.C H) J D = 0) :
      H * sample u z (slope D) = J.eval (Polynomial.C z)*sample u z (crown D) := by
    have he := congrArg (Polynomial.eval (Polynomial.C z)) hd
    rw [Projection.equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,
      expand_eval,Polynomial.eval_zero,Polynomial.eval_C] at he
    exact sub_eq_zero.mp he
  have hZ : Z₀ ≠ 0 := by
    intro he
    have hc := lift_clean (h.safe C₀.z (C₀.sub C₀.chosen)) 0
    rw [show Sheet.lift (F C₀.z) = 0 from he,Polynomial.eval_zero] at hc
    exact hc rfl
  have hn : H ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero Root.six_ne
    (pow_ne_zero _ C₀.U.q_ne)) (pow_ne_zero _ hZ)) C₀.U.r_ne
  apply mul_left_cancel₀ hn
  rw [← mul_assoc,← mul_assoc,he G (split_eq _ gate_slope hh hj hs hp),he C₀.P hp]
  ring
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzProjectWitness -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection
def Reject (i : I) := C₀.Γ.filter fun y =>
  Flank.line ((frame r B V F w i).move C₀.P) ≠ 0 ∧
  (Flank.line ((frame r B V F w i).move C₀.P)).eval (label y) = 0
theorem reject_le (i : I) : (C₀.Reject i).card ≤ E := by
  by_cases hn : Flank.line ((frame r B V F w i).move C₀.P) ≠ 0
  · have hd := ((frame r B V F w i).move_seed _).trans
      ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2)).trans ((Apex.face_degree ..).trans hd)
  · simp [Reject,hn]
theorem reject_budget : (univ.biUnion C₀.Reject).card ≤ 262144*E := by
  apply card_biUnion_le.trans
  refine (sum_le_sum fun i _ => C₀.reject_le i).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
def Exc (J : Companion C₀.P) :=
  C₀.Γ.filter fun y => sample (raw C₀.f y) (label y) J.Q = 0
theorem exc_budget (J : Companion C₀.P) : (C₀.Exc J).card ≤ 109*E := by
  have he : degreeOf 3 C₀.P ≤ E := (Nat.le_add_right ..).trans C₀.seed
  have hd := (cancel_seed C₀.P J.slope).trans
    (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
  have hΩ : C₀.Exc J ⊆ C₀.Γ := filter_subset ..
  have hc := C₀.grid.values hΩ (cancel_ne C₀.irr C₀.slope_deg J.slope J.independent)
    (cancel_low C₀.slope_deg.le _ _) (cancel_degree₄ C₀.jet.le J.jet J.slope) hd
    (by decide) (by decide) (fun z hz =>
      cancel_zero J.slope (C₀.solves z (hΩ hz)) (mem_filter.mp hz).2)
  have := C₀.lower
  omega
structure Witness where
  J : Companion C₀.P
  split : Split C₀.P J.Q
  y : K
  hy : y ∈ C₀.Δ
  active : sample (raw C₀.f y) (label y) J.Q ≠ 0
  T : Root C₀.P (label y)
  same : T.Q = C₀.U.Q
  center : T.N = C₀.D.N (label y)
  square : Sheet.lift B^2 ∣ T.R
  phase : Sheet.lift B^2 ∣ T.I₀
  inert : T.I₀ ≠ 0
  regular : ∀ i, Flank.line ((frame r B V F w i).move C₀.P) ≠ 0 →
    (Flank.line ((frame r B V F w i).move C₀.P)).eval (label y) ≠ 0
private theorem covered {ι : Type} [Fintype ι] (D : ι → Finset K) (j : ι) {y : K}
    (hy : y ∈ D j) (S : Finset K) (hd : y ∉ S ∪ univ.biUnion D) : False :=
  hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem witness (hs : 1000000000 ≤ degreeOf 3 C₀.P) : Nonempty (Witness C₀) := by
  have ht : ht C₀.P < 900001 := by
    have := C₀.ordered
    have := cnt_le C₀.q 3
    have := cnt_le C₀.q 4
    have := cnt_le C₀.q 5
    unfold sites d₀ at *
    omega
  obtain ⟨J,hJ⟩ := split_companion C₀.irr.ne_zero C₀.jet.le C₀.slope_deg.le ht (by omega)
  have hi : (C₀.Exc J ∪ univ.biUnion C₀.Reject).card < (C₀.Ω ∩ C₀.Φ).card := by
    have hu : C₀.Ω ∪ C₀.Φ ⊆ C₀.Δ := union_subset (filter_subset ..) (filter_subset ..)
    have := card_le_card hu
    have := card_union_add_card_inter C₀.Ω C₀.Φ
    have := C₀.many_squares
    have := C₀.many_phases
    have := C₀.reduction
    have := C₀.lower
    have := C₀.size
    have := h.cap
    have := (card_union_le ..).trans (Nat.add_le_add (C₀.exc_budget J) C₀.reject_budget)
    omega
  obtain ⟨y,hy,hr⟩ := exists_mem_notMem_of_card_lt_card hi
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  obtain ⟨T,hT,hN,hd⟩ := C₀.paid hy₁
  obtain ⟨hy,hp⟩ := mem_filter.mp hy₂
  have hn := C₀.phase_ne hy
  rw [C₀.phase_eq T hT hN] at hp hn
  refine ⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩⟩
  · exact fun hf => hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
  · intro i hi h₀
    have hh : y ∈ C₀.Reject i := mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
    exact covered C₀.Reject i hh (C₀.Exc J) hr
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzProjectMate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
structure Mate (W : Root P (label y)) where
  G : Panel
  R : Poly
  jet : jdeg P ≤ 4
  slope_cap : degreeOf 1 P ≤ 1
  width : jdeg G ≤ 4
  bound : degreeOf 1 G ≤ 1
  height : ht G ≤ ht P
  lead : R*W.Q = sample 0 (label y) (crown G)
  low : R*W.N = sample 0 (label y) (tip G)
  contact : ∀ (A : Frame) (n : ℕ), xVar^n ∣ A.shift P → xVar^n ∣ A.shift G
  align : ∀ u, W.R*sample u (label y) (slope G) = R*sample u (label y) (slope P)
  active : ∃ u, sample u (label y) P = 0 ∧ sample u (label y) G ≠ 0
namespace Shared.Fixed
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E : ℕ} {h : Input r g t B V F a w} {C₀ : Fixed h E} (U : Witness C₀)
theorem Witness.mate : Nonempty (Mate U.T) := by
  have he := C₀.tip_relation U.split (label U.y)
  rw [← U.center,← C₀.sameQ,← U.same] at he
  have hd : U.T.Q ∣ sample 0 (label U.y) (crown U.J.Q) := by
    apply U.T.primitive.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right ..
  obtain ⟨R,hr⟩ := hd
  have ht : R*U.T.Q = sample 0 (label U.y) (crown U.J.Q) := (mul_comm ..).trans hr.symm
  refine ⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
    raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩⟩
  · apply mul_left_cancel₀ U.T.q_ne
    rw [he,hr]
    ring
  · intro u
    have hh := C₀.slope_relation U.split (label U.y) u
    rw [sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
      ← U.T.lead,← ht] at hh
    apply mul_left_cancel₀ U.T.q_ne
    linear_combination hh
end Shared.Fixed
namespace Mate
variable (D : Mate W)
theorem asRoot (hR : D.R ≠ 0) : ∃ V : Root D.G (label y),
    V.Q = W.Q ∧ V.N = W.N ∧ V.R = D.R := by
  have hd : D.R.natDegree + W.Q.natDegree ≤ ht D.G-4*d₀ := by
    rw [← Polynomial.natDegree_mul hR W.q_ne,D.lead]
    exact (sample_degree (f := 0) (by simp) _ _).trans (crown_ht D.G)
  refine ⟨⟨W.Q,W.N,D.R,W.q_ne,hR,W.primitive,D.lead,D.low,hd,?_⟩,rfl,rfl,rfl⟩
  by_cases he : W.N = 0
  · rw [he,Polynomial.natDegree_zero]
    omega
  rw [← Polynomial.natDegree_mul hR he,D.low]
  exact (sample_degree (f := 0) (by simp) _ _).trans ((tip_ht D.G).trans
    (by unfold d₀; omega))
theorem radius : D.R.natDegree + Link.radius W ≤ ht P-4*d₀ := by
  by_cases hR : D.R = 0
  · rw [hR,Polynomial.natDegree_zero,zero_add]
    exact (Nat.le_add_left ..).trans (Link.radius_le W)
  obtain ⟨V,hQ,hN,hR⟩ := D.asRoot hR
  have hh := Link.radius_le V
  rw [Link.radius,hQ,hN,hR] at hh
  exact hh.trans (Nat.sub_le_sub_right D.height _)
end Mate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformSize -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
def Low (u : Poly) (j n : ℕ) : Prop := u ≠ 0 → u.natDegree+j ≤ n
theorem Low.sub (hu : Low u j n) (hv : Low v j n) : Low (u-v) j n := by
  by_cases h : v = 0
  · rwa [h,sub_zero]
  by_cases h' : u = 0
  · rw [h',zero_sub]
    intro _
    rw [Polynomial.natDegree_neg]
    exact hv h
  intro _
  apply (Nat.add_le_add_right (Polynomial.natDegree_sub_le ..) _).trans
  rw [← max_add_add_right]
  exact max_le (hu h') (hv h)
theorem Low.mul (hu : Low u j n) (hv : v.natDegree ≤ k) : Low (v*u) j (n+k) := by
  intro hn
  have := hu (right_ne_zero_of_mul hn)
  exact (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.pure (hu : Low u j n) (hk : k ≤ j) : Low u k n := fun he =>
  (Nat.add_le_add_left hk _).trans (hu he)
def Small (M : Band) (n : ℕ) : Prop := ∀ i, Low (M.coeff i) (i*d₀) n
theorem Small.extend (hM : Small M n) (hn : n ≤ m) : Small M m :=
  fun i hi => (hM i hi).trans hn
theorem Small.sub (hM : Small M n) (hN : Small N n) : Small (M-N) n := by
  intro i
  rw [Polynomial.coeff_sub]
  exact (hM i).sub (hN i)
theorem Small.mul (hM : Small M n) (hu : u.natDegree ≤ k) :
    Small (Polynomial.C u*M) (n+k) := by
  intro i
  rw [Polynomial.coeff_C_mul]
  exact (hM i).mul hu
theorem Small.term (u : Poly) (h : u.natDegree + j*d₀ ≤ n) :
    Small (Polynomial.C u*Polynomial.X^j) n := by
  intro i
  rw [Polynomial.coeff_C_mul_X_pow]
  split
  · subst i
    exact fun _ => h
  · exact fun hn => (hn rfl).elim
theorem Small.sum {ι : Type} (s : Finset ι) (f : ι → Band)
    (hf : ∀ i ∈ s, Small (f i) n) : Small (∑ i ∈ s, f i) n := by
  intro k
  rw [Polynomial.finsetSum_coeff]
  intro hn
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₀ := hf i hi k he
  have hd : (∑ i ∈ s, (f i).coeff k).natDegree ≤ n-k*d₀ :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => by
      by_cases hc : (f i).coeff k = 0
      · rw [hc,Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact Nat.le_sub_of_add_le (hf i hi k hc)
  omega
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
def base (a z : L) (d : Exp) : Poly :=
  Polynomial.C (a*0^d 1*z^d 3)*Polynomial.X^d 2
def value (z : L) (P : Panel) : Band :=
  ∑ d ∈ P.support, Polynomial.C (base (P.coeff d) z d)*Polynomial.X^d 0
theorem value_bound (P : Panel) (z : L) : (value z P).natDegree ≤ jdeg P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact (Nat.le_add_right ..).trans (jdeg_index hd)
theorem value_small (P : Panel) (z : L) : Small (value z P) (ht P) := by
  refine Small.sum _ _ fun d hd => Small.term _ ?_
  have h : (base (P.coeff d) z d).natDegree ≤ d 2 := by
    refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_X_pow]
  have := height_index hd
  rw [grade] at this
  unfold d₀ at *
  omega
theorem value_eval (P : Panel) (z : L) (f : Poly) :
    (value z P).eval f = insert f 0 z P := by
  conv_rhs => rw [P.as_sum,map_sum]
  rw [value,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun d _ => ?_
  simp only [base,insert_monomial,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,map_zero,Polynomial.eval_zero]
  ring
theorem decompose (hv : degreeOf 1 P ≤ 1) (z : L) (f : Poly) :
    sample f z P = (value z P).eval f + f.derivative*sample f z (slope P) := by
  rw [Flank.slope_as_sub hv,value_eval,sample]
  rw [P.as_sum,map_sum,map_sum,map_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hh := degreeOf_le_iff.mp hv d hd
  rw [insert_monomial,insert_monomial,insert_monomial]
  rcases show d 1 = 0 ∨ d 1 = 1 by omega with he|he <;> rw [he] <;> ring
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformMate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Mate
variable (D : Mate W)
open Biform
def form := Polynomial.C W.R * value (label y) D.G - Polynomial.C D.R * value (label y) P
theorem form_eval (f : Poly) : D.form.eval f =
    W.R*sample f (label y) D.G - D.R*sample f (label y) P := by
  rw [form,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C,decompose D.slope_cap,decompose D.bound]
  linear_combination -f.derivative*D.align f
theorem form_ne : D.form ≠ 0 := by
  obtain ⟨u,h₁,h₂⟩ := D.active
  intro he
  have hm := D.form_eval u
  rw [he,Polynomial.eval_zero,h₁,mul_zero,sub_zero] at hm
  exact mul_ne_zero W.r_ne h₂ hm.symm
theorem degree : D.form.natDegree ≤ 4 :=
  (Polynomial.natDegree_sub_le ..).trans (max_le
    ((Polynomial.natDegree_C_mul_le ..).trans ((value_bound ..).trans D.width))
    ((Polynomial.natDegree_C_mul_le ..).trans ((value_bound ..).trans D.jet)))
theorem small : Small D.form (4*d₀+2*(ht P-4*d₀)-Link.radius W) := by
  have := Link.radius_le W
  have := D.radius
  have := D.height
  exact (((value_small D.G (label y)).mul (le_refl W.R.natDegree)).extend (by omega)).sub
    (((value_small P (label y)).mul (le_refl D.R.natDegree)).extend (by omega))
open Link (knot)
variable {A : Frame} {q n : ℕ}
def Shares (A : Frame) (n : ℕ) := knot A^n ∣ W.R ∧ knot A^n ∣ D.R
theorem shares₀ (A : Frame) : D.Shares A 0 := by simp [Shares]
theorem shares₄ (ht : xVar^4 ∣ A.shift P) : D.Shares A 1 := by
  unfold Shares
  rw [pow_one]
  refine ⟨W.trace₄ A D.jet D.slope_cap ht,?_⟩
  by_cases hr : D.R = 0
  · rw [hr]; exact dvd_zero _
  obtain ⟨V,hQ,hN,hR⟩ := D.asRoot hr
  rw [← hR]
  exact V.trace₄ A D.width D.bound (D.contact A _ ht)
theorem shares_bad (hg : ¬ W.Good A)
    (h : ∀ G, degreeOf 1 G ≤ 1 → xVar^q ∣ A.shift G → xVar^n ∣ A.shift (tip G))
    (ht : xVar^q ∣ A.shift P) : D.Shares A n := by
  refine ⟨W.irregular A D.jet D.slope_cap (h P D.slope_cap ht) hg,?_⟩
  by_cases hr : D.R = 0
  · rw [hr]; exact dvd_zero _
  obtain ⟨V,hQ,hN,hR⟩ := D.asRoot hr
  rw [← hR]
  refine V.irregular A D.width D.bound (h _ D.bound (D.contact A _ ht)) ?_
  simpa only [Root.Good,Root.adjust,hQ,hN] using hg
theorem shares₃ (hg : ¬ W.Good A) (ht : xVar^3 ∣ A.shift P) : D.Shares A 1 :=
  D.shares_bad hg (fun _ => A.tip_dvd₃) ht
theorem shares₅ (hg : ¬ W.Good A) (ht : xVar^5 ∣ A.shift P) : D.Shares A 2 :=
  D.shares_bad hg (fun _ => A.tip_dvd₅) ht
theorem hit_order (hs : D.Shares A n) (ht : xVar^q ∣ A.shift P) {f : Poly} (hf : A.hit f (label y)) :
    knot A^(q+n) ∣ D.form.eval f := by
  rw [D.form_eval,pow_add,mul_comm (knot A^q)]
  exact dvd_sub (mul_dvd_mul hs.1 (A.contact_at hf (D.contact A _ ht)))
    (mul_dvd_mul hs.2 (A.contact_at hf ht))
end Mate
end Axis
end Pressure
end Quartz72
end
end
end
