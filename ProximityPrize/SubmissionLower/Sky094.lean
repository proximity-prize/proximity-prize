-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky093

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStoneAll71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem scaled_support {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    (C u*f).support = f.support := by
  ext m
  rw [mem_support_iff,mem_support_iff,coeff_C_mul]
  exact ⟨right_ne_zero_of_mul,fun h => mul_ne_zero hu h⟩
theorem scaled_area {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    staticFee slots (fromJet (C u * f)) = staticFee slots (fromJet f) := by
  rw [staticFee,staticFee,jet_weight,jet_weight,jet_index_weight,jet_index_weight]
  simp only [wt,scaled_support hu]
theorem static_W (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f)) (hv : 0 < degreeOf 2 f)
    (hg : Geo.Packet g s D.labels h) (hh : Tuning c h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  obtain ⟨H,l⟩ := choose_lift hp.ne_zero
  obtain ⟨e,he⟩ := extract_fixed l
  by_cases hq : f ∣ e
  case neg => exact descent_price hg hh hs hf (jet_prime hp) hv l he hq hz hw.allow
  obtain ⟨u,hu,hu'⟩ := l.proportional (by rw [he];exact map_dvd fromJet hq)
  have hq' : Prime (C u*f) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (jet_prime hp)
  have he' : includeRaw H = fromJet (C u*f) := by rw [map_mul,fromJet,rename_C];exact hu'
  have hv' : 0 < degreeOf 2 (C u*f) := by
    rw [degreeOf_eq_sup,scaled_support hu,←degreeOf_eq_sup];exact hv
  have hz' : ∀ z ∈ Γ,aeval (jets g s z) (C u*f) = 0 := by
    intro z h
    rw [map_mul,←partials_eval g s z f,hz z h,mul_zero]
  rw [←scaled_area hu]
  exact raw_price hD hs hw (by rwa [scaled_area hu]) hq' hv' he' hg hh.high hz'
theorem static_jet (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f))
    (hg : Geo.Packet g s D.labels h) (hh : Tuning c h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
  case inr => exact static_W hD hs hw hf hp hv hg hh hz
  have hq := jet_prime hp
  have hm : 1 ≤ f.totalDegree := by
    by_contra! ht
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
    have hn : f.coeff 0 ≠ 0 := fun h => hq.ne_zero (he.trans (by rw [h,map_zero]))
    exact hq.not_isUnit (by rw [he];exact (isUnit_iff_ne_zero.mpr hn).map C)
  have ha := plane_price hg hh hs hq.ne_zero hv (static_limit (hf.le.trans (by norm_num)))
    (fun z h => by rw [←partials_eval];exact hz z h)
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have hx := trim_nums hw.allow (by exact_mod_cast hm) (static_width_bound f)
    (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
  rwa [add_zero] at hx
end Iris71.Geo.Ruling
end
end

/- AtlasStoneFinal71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
open Iris71.Certificate.Data
theorem static_choice (p : Geo.Packet g s t h)
    (hw : (h ≤ 1239 ∧ a = 75210) ∨ (h ≤ 5304 ∧ a = 83336)) :
    ∃ D : Dew71.Family, D.g = g ∧ D.labels = t ∧ Dew71.Window D a := by
  obtain ⟨r,B,U,F,b,q,hm,hd,ht⟩ := p
  let m := if a = 75210 then 18797 else 20829
  have hl : 18797 ≤ m := by unfold m;split <;> decide
  have hu : m ≤ 20829 := by unfold m;split <;> decide
  have hf : ∀ {z}, z ∈ t → (g z).natDegree ≤ 94717+2*m := by
    intro z hz
    refine (q.degree z hz).trans ?_
    unfold m
    split <;> omega
  have htight : ∀ {z}, z ∈ t → (g z).natDegree ≤ 136381 := by
    intro z hz
    exact (q.degree z hz).trans (by omega)
  refine ⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
  change (m = 18797 ∧ a = 75210) ∨ (m = 20829 ∧ a = 83336)
  unfold m
  split <;> omega
theorem static_prices {Q : Iris71.Motion} (p : Geo.Packet g s t h) (hh : Tuning c h)
    (hw : (h ≤ 1239 ∧ a = 75210) ∨ (h ≤ 5304 ∧ a = 83336))
    (hl : Q.L = 11) (hq : 0 ≤ Q.A) (ha : trimRate a ≤ Q.A * Census.scale) :
    StaticPrices Q g s t := by
  obtain ⟨D,hD,rfl,hw'⟩ := static_choice p hw
  refine ⟨hq,?_⟩
  intro F hp hf _ hs Γ hΓ hz
  obtain ⟨f,rfl⟩ := hf.of_jet
  rw [hl] at hs
  have hh' := static_jet hD hΓ hw' hs hp p hh hz
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  rw [mul_right_comm Q.A]
  exact hh'.trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hn _))
theorem static_first (p : Geo.Packet g s t h) (hh : Tuning Dual.first h) :
    StaticPrices cfg880G g s t := by
  have hl : h ≤ 1239 := by
    have h₀ := hh.value
    change 36353+h ≤ 37592 at h₀
    omega
  exact static_prices (a:=75210) p hh (.inl ⟨hl,rfl⟩) rfl
    (by norm_num [cfg880G]) (by norm_num [cfg880G,trimRate,V,Census.scale])
theorem static_second (p : Geo.Packet g s t h) (hh : Tuning Dual.second h) :
    StaticPrices cfg1080G g s t :=
  static_prices (a:=83336) p hh (.inr ⟨hh.high,rfl⟩) rfl
    (by norm_num [cfg1080G]) (by norm_num [cfg1080G,trimRate,V,Census.scale])
end Iris71.Geo.Ruling
end
end

/- IrisGaussSlot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
def Within (V : ValuationSubring K) (f : K[X]) := ∀ n, f.coeff n ∈ V
structure Normal (V : ValuationSubring K) (u a : K) : Prop where
  nonzero : a ≠ 0
  scale : a ∈ V
  slot : a*u ∈ V
  primitive : a = 1 ∨ a*u = 1
theorem normal_exists (V : ValuationSubring K) (u : K) : ∃ a, Normal V u a := by
  by_cases h : u ∈ V
  · exact ⟨1,one_ne_zero,V.one_mem,by simpa using h,.inl rfl⟩
  have e : u ≠ 0 := fun he => h (he.symm ▸ V.zero_mem)
  have h' := (V.mem_or_inv_mem u).resolve_left h
  exact ⟨u⁻¹,inv_ne_zero e,h',by rw [inv_mul_cancel₀ e];exact V.one_mem,
    .inr (inv_mul_cancel₀ e)⟩
theorem Normal.divide (h : Normal V u a) (hb : b ∈ V) (hb' : b*u ∈ V) : b/a ∈ V := by
  rcases h.primitive with h'|h'
  · rwa [h',div_one]
  rw [div_eq_iff h.nonzero |>.mpr (show b = b*u*a by rw [mul_assoc,mul_comm u,h',mul_one])]
  exact hb'
def linear (u a : K) := C a * Polynomial.X - C (a*u)
theorem linear_eq (u a : K) : linear u a = C a * (Polynomial.X-C u) := by
  rw [linear,mul_sub,←C_mul]
theorem linear_coeff (u a : K) (f : K[X]) (n : ℕ) :
    (linear u a * f).coeff (n+1) = a*f.coeff n - a*u*f.coeff (n+1) := by
  rw [linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul]
theorem linear_zero (u a : K) (f : K[X]) :
    (linear u a * f).coeff 0 = -(a*u*f.coeff 0) := by
  rw [linear,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,zero_sub]
theorem Normal.cancel (h : Normal V u a) (hf : Within V (linear u a * f)) :
    Within V f := by
  intro n
  rcases h.primitive with h'|h'
  · have hn : n ≤ n + f.natDegree + 1 := by omega
    refine Nat.decreasingInduction (motive:=fun k _ => f.coeff k ∈ V) ?_ ?_ hn
    · intro k _ ih
      have he := hf (k+1)
      rw [linear_coeff,h',one_mul] at he
      have hi : 1*u ∈ V := h' ▸ h.slot
      simpa only [sub_add_cancel] using add_mem he (mul_mem hi ih)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)];exact V.zero_mem
  induction n with
  | zero =>
    have he := hf 0
    rw [linear_zero,h',one_mul] at he
    simpa using neg_mem he
  | succ k ih =>
    have he := hf (k+1)
    rw [linear_coeff,h',one_mul] at he
    simpa only [sub_sub_cancel] using sub_mem (mul_mem h.scale ih) he
theorem Normal.cancel_pow (h : Normal V u a) (hf : Within V (linear u a ^ j * f)) :
    Within V f := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hf
    exact ih (h.cancel hf)
end Iris71.Gauss
end
end

/- IrisGaussTrim -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
theorem Normal.evaluate (h : Normal V u a) (hf : Within V f) (hn : f.natDegree ≤ n) :
    a^n * f.eval u ∈ V := by
  rw [eval_eq_sum_range,mul_sum]
  apply sum_mem
  intro i hi
  have hi' : i ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn
  rw [show a^n * (f.coeff i * u^i) = a^(n-i)*f.coeff i*(a*u)^i from by
    rw [mul_pow]
    conv => lhs;rw [← Nat.sub_add_cancel hi',pow_add]
    ring]
  exact mul_mem (mul_mem (pow_mem h.scale _) (hf _)) (pow_mem h.slot _)
theorem Normal.trim (h : Normal V u a)
    (hf : Within V ((Polynomial.X-C u)^j*g)) (hn : g.natDegree ≤ j+n)
    (hb : b ∈ V) (hb' : b*u ∈ V) : b^n*g.eval u ∈ V := by
  have ha := h.nonzero
  let q := C (a⁻¹^j)*g
  have hq : Within V q := by
    apply h.cancel_pow (j:=j)
    rw [linear_eq,mul_pow,←C_pow,show q = _ from rfl]
    rw [show C (a ^ j) * (Polynomial.X-C u)^j * (C (a⁻¹ ^ j)*g) =
        C (a ^ j * a⁻¹ ^ j) * ((Polynomial.X-C u)^j*g) by rw [map_mul];ring,
      ←mul_pow,mul_inv_cancel₀ ha,one_pow,map_one,one_mul]
    exact hf
  have h₀ : q.natDegree ≤ j+n := by
    unfold q
    simpa only [natDegree_C,zero_add] using (natDegree_mul_le (p:=C (a⁻¹^j)) (q:=g)).trans
      (add_le_add (le_refl _) hn)
  have hh := mul_mem (pow_mem (h.divide hb hb') n) (h.evaluate hq h₀)
  rw [show q.eval u = _ from eval_mul,eval_C] at hh
  convert hh using 1
  rw [pow_add,div_pow,inv_pow]
  field_simp
theorem trim (hf : Within V ((Polynomial.X-C u)^j*g))
    (hn : g.natDegree ≤ j+n) (hb : b ∈ V) (hb' : b*u ∈ V) :
    b^n*g.eval u ∈ V := by
  obtain ⟨a,h⟩ := normal_exists V u
  exact h.trim hf hn hb hb'
end Iris71.Gauss
end
end

/- IrisGaussDilate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
def shrink (a : K) : K[X] →ₐ[K] K[X] := aeval (C a⁻¹ * Polynomial.X)
theorem shrink_X (a : K) : shrink a Polynomial.X = C a⁻¹ * Polynomial.X := by
  rw [shrink,aeval_X]
theorem shrink_C (a b : K) : shrink a (C b) = C b :=
  (shrink a).commutes _
theorem shrink_coeff (a : K) (f : K[X]) (i : ℕ) :
    (shrink a f).coeff i = f.coeff i * a⁻¹^i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,coeff_add,hf,hg,coeff_add,add_mul]
  | monomial n b =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,shrink_X,shrink_C,mul_pow,←C_pow,
      ←mul_assoc,←C_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply]
    split
    · rename_i h;rw [h]
    simp
theorem shrink_natDegree (a : K) (f : K[X]) : (shrink a f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [shrink_coeff,coeff_eq_zero_of_natDegree_lt hn,zero_mul]
theorem shrink_eval (ha : a ≠ 0) (f : K[X]) (u : K) :
    (shrink a f).eval (a*u) = f.eval u := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (shrink_natDegree a f)),eval_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [shrink_coeff,mul_assoc,←mul_pow,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem shrink_linear (ha : a ≠ 0) (u : K) :
    shrink a (Polynomial.X-C u) = C a⁻¹*(Polynomial.X-C (a*u)) := by
  rw [map_sub,shrink_X,shrink_C,mul_sub,←C_mul,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
theorem shrink_trim (ha : a ≠ 0) (hf : Within V (C w*shrink a ((Polynomial.X-C u)^j*g)))
    (hn : g.natDegree ≤ j+n) (hb : b ∈ V) (hb' : b*(a*u) ∈ V) :
    b^n*(w*a⁻¹^j*g.eval u) ∈ V := by
  let r := C (w*a⁻¹^j)*shrink a g
  have hr : r.natDegree ≤ j+n :=
    (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
  have he : Within V ((Polynomial.X-C (a*u))^j*r) := by
    rw [map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
    unfold r
    rw [map_mul C w (a⁻¹^j),show (Polynomial.X-C (a*u))^j*
      (C w * C (a⁻¹^j) * shrink a g) = C w *
      (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
    exact hf
  have hx := trim he hr hb hb'
  unfold r at hx
  rwa [eval_mul,eval_C,shrink_eval ha] at hx
end Iris71.Gauss
end
end

/- IrisGaussLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
def Multiple (V : ValuationSubring K) (t x : K) := ∃ c ∈ V, x = t*c
def Near (V : ValuationSubring K) (t x y : K) := Multiple V t (x-y)
def Live (V : ValuationSubring K) (x : K) := x ∉ V.nonunits
variable {t x y z : K}
theorem Multiple.zero (V : ValuationSubring K) (t : K) :
    Multiple V t 0 := ⟨0,V.zero_mem,(mul_zero t).symm⟩
theorem Multiple.base (V : ValuationSubring K) (t : K) :
    Multiple V t t := ⟨1,V.one_mem,(mul_one t).symm⟩
theorem Multiple.sum (h : Multiple V t x) (h' : Multiple V t y) :
    Multiple V t (x+y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a+b,add_mem ha hb,(mul_add _ _ _).symm⟩
theorem Multiple.minus (h : Multiple V t x) (h' : Multiple V t y) :
    Multiple V t (x-y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a-b,sub_mem ha hb,(mul_sub _ _ _).symm⟩
theorem Multiple.right (h : Multiple V t x) (hy : y ∈ V) :
    Multiple V t (x*y) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a*y,mul_mem ha hy,mul_assoc _ _ _⟩
theorem Multiple.left (h : Multiple V t x) (hy : y ∈ V) :
    Multiple V t (y*x) := by rw [mul_comm];exact h.right hy
theorem Multiple.times (h : Multiple V t x) (h' : Multiple V y z) :
    Multiple V (t*y) (x*z) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a*b,mul_mem ha hb,by ring⟩
theorem Multiple.bound (h : Multiple V t x) (ht : t ∈ V) : x ∈ V := by
  obtain ⟨c,hc,rfl⟩ := h
  exact mul_mem ht hc
theorem Multiple.vanish (h : Multiple V t x) (ht : t ∈ V.nonunits) : x ∈ V.nonunits := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [V.mem_nonunits_iff,map_mul]
  exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr hc)).trans_lt ht
theorem Live.inv (h : Live V x) : x⁻¹ ∈ V := by
  by_contra hh
  exact h (V.mem_nonunits_iff_or.mpr (.inr hh))
theorem Live.ne (h : Live V x) : x ≠ 0 := fun hx => h (hx.symm ▸ V.nonunits.zero_mem)
theorem Live.mul (h : Live V x) (h' : Live V y) : Live V (x*y) := by
  intro hh
  rcases V.mem_nonunits_iff_or.mp hh with h₀|h₀
  · exact mul_ne_zero h.ne h'.ne h₀
  rw [mul_inv] at h₀
  exact h₀ (mul_mem h.inv h'.inv)
theorem Live.one (V : ValuationSubring K) : Live V 1 := by
  rw [Live,V.mem_nonunits_iff,map_one]
  exact lt_irrefl _
theorem Live.pow (h : Live V x) (n : ℕ) : Live V (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact .one _
  | succ n ih => rw [pow_succ];exact ih.mul h
theorem Live.of_mul (h : Live V (x*y)) (hy : y ∈ V) : Live V x :=
  fun hx => h (((Multiple.base _ x).right hy).vanish hx)
theorem Live.cancel (h : Live V x) (hy : Multiple V t (x*y)) : Multiple V t y := by
  simpa only [←mul_assoc,inv_mul_cancel₀ h.ne,one_mul] using hy.left h.inv
theorem Live.sub (h : Live V x) (hy : y ∈ V.nonunits) : Live V (x-y) := by
  intro h'
  apply h
  simpa using add_mem h' hy
theorem Near.live (h : Near V t x y) (ht : t ∈ V.nonunits) (hy : Live V y) : Live V x := by
  intro hx
  apply hy
  have hh := Multiple.vanish h ht
  simpa only [sub_sub_cancel] using sub_mem hx hh
end Iris71.Gauss
end
end

/- IrisGaussSimple -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
variable {t x y z : K}
theorem Within.value (hf : Within V f) (hx : x ∈ V) : f.eval x ∈ V := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hf _) (pow_mem hx _)
theorem Within.diff (hf : Within V f) : Within V (derivative f) := by
  intro i
  rw [coeff_derivative]
  exact mul_mem (hf _) (add_mem (natCast_mem _ _) V.one_mem)
theorem Normal.simple (h : Normal V u a)
    (hf : Within V (linear u a*f)) (hx : x ∈ V)
    (he : Multiple V t ((linear u a*f).eval x))
    (hu : Live V ((derivative (linear u a*f)).eval x))
    (hn : (linear u a).eval x ∈ V.nonunits) :
    Near V t u x := by
  have hf' := h.cancel hf
  rw [derivative_mul,eval_add,eval_mul,eval_mul] at hu
  have h₁ := hu.sub (((Multiple.base _ _).right (hf'.diff.value hx)).vanish hn)
  rw [add_sub_cancel_right,linear_eq,derivative_C_mul,derivative_X_sub_C,mul_one,eval_C] at h₁
  rw [eval_mul,linear_eq,eval_mul,eval_C,eval_sub,eval_X,eval_C,
    mul_right_comm] at he
  have hh := h₁.cancel he
  have hz := (Multiple.zero V t).minus hh
  rw [zero_sub,neg_sub] at hz
  exact hz
open Finset
variable {ι : Type} {s : Finset ι} {p q : ι → K}
theorem product_cancel (h : ∀ i ∈ s, Normal V (p i) (q i))
    (hf : Within V ((∏ i ∈ s, linear (p i) (q i)) * f)) : Within V f := by
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert i s hi ih =>
    rw [prod_insert hi,mul_assoc] at hf
    exact ih (fun j hj => h j (mem_insert_of_mem hj))
      ((h i (mem_insert_self ..)).cancel hf)
theorem Live.prod (h : ∀ i ∈ s, Live V (p i)) : Live V (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact .one _
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Iris71.Gauss
end
end

/- IrisGaussBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
variable {t x y z : K}
variable {ι : Type} {s : Finset ι} {p q : ι → K}
theorem Within.mul (hf : Within V f) (hg : Within V g) : Within V (f*g) := by
  intro n
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hf _) (hg _)
theorem Within.linear (h : Normal V u a) : Within V (linear u a) := by
  intro n
  cases n with
  | zero =>
    rw [←mul_one (Iris71.Gauss.linear u a),linear_zero,show (1:K[X]).coeff 0 = 1 by simp,mul_one]
    exact neg_mem h.slot
  | succ n =>
    rw [←mul_one (Iris71.Gauss.linear u a),linear_coeff,show (1:K[X]).coeff (n+1) = 0 by simp [coeff_one],mul_zero,sub_zero]
    apply mul_mem h.scale
    simp only [coeff_one]
    split <;> first | exact V.zero_mem | exact V.one_mem
theorem Within.product (h : ∀ i ∈ s, Within V (Iris71.Gauss.linear (p i) (q i))) :
    Within V (∏ i ∈ s, Iris71.Gauss.linear (p i) (q i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    intro n
    simp only [coeff_one]
    split <;> first | exact V.zero_mem | exact V.one_mem
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
theorem simple_root (h : ∀ i ∈ s, Normal V (p i) (q i))
    (hf : Within V f) (hc : f = (∏ i ∈ s, Iris71.Gauss.linear (p i) (q i)) * C b)
    (hx : x ∈ V) (ht : t ∈ V.nonunits)
    (he : Multiple V t (f.eval x)) (hu : Live V ((derivative f).eval x)) :
    ∃ i ∈ s, Near V t (p i) x := by
  obtain rfl := hc
  have hm := Within.product (fun i hi => Within.linear (h i hi))
  have hb : Live V b := by
    have hu' := hu
    rw [derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C,mul_comm] at hu'
    exact hu'.of_mul (hm.diff.value hx)
  have hi : ∃ i ∈ s, (linear (p i) (q i)).eval x ∈ V.nonunits := by
    by_contra! hn
    rw [eval_mul,eval_C,eval_prod] at he
    exact ((Live.prod hn).mul hb) (he.vanish ht)
  obtain ⟨i,hi,hi'⟩ := hi
  rw [←mul_prod_erase s (fun i => linear (p i) (q i)) hi,mul_assoc] at hf he hu
  exact ⟨i,hi,(h i hi).simple hf hx he hu hi'⟩
end Iris71.Gauss
end
end

/- IrisGaussProject -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
variable {t x y z : K}
variable {ι : Type} {s : Finset ι} {p q : ι → K}
variable {c : K} {H : ι → K}
theorem product_normal (h : ∀ i ∈ s, Normal V (p i) (q i))
    (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i))) :
    f = (∏ i ∈ s, linear (p i) (q i)) * C (b / ∏ i ∈ s, q i) := by
  have hq : (∏ i ∈ s, q i) ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => (h i hi).nonzero)
  simp only [linear_eq,prod_mul_distrib,←map_prod]
  rw [mul_right_comm,←C_mul,mul_div_cancel₀ _ hq]
  exact hf
theorem Normal.scalar (h : ∀ i ∈ s, Normal V (p i) (q i))
    (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i))) (hw : Within V f) :
    b / (∏ i ∈ s, q i) ∈ V := by
  rw [product_normal h hf] at hw
  simpa using product_cancel h hw 0
theorem normalized_total (h : ∀ i ∈ s, Normal V (p i) (q i)) :
    b^m * (∏ i ∈ s, H i) =
      (b / ∏ i ∈ s, q i)^m * (∏ i ∈ s, q i^m * H i) := by
  have hq : (∏ i ∈ s, q i) ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => (h i hi).nonzero)
  rw [prod_mul_distrib,prod_pow,←mul_assoc,←mul_pow,div_mul_cancel₀ _ hq]
theorem norm_integral (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i)))
    (hw : Within V f) (hh : ∀ i ∈ s, ∀ a, Normal V (p i) a → a^m * H i ∈ V) :
    b^m * (∏ i ∈ s, H i) ∈ V := by
  choose q hq using fun i => normal_exists V (p i)
  have h : ∀ i ∈ s, Normal V (p i) (q i) := fun i _ => hq i
  rw [normalized_total h]
  exact mul_mem (pow_mem (Normal.scalar h hf hw) _)
    (prod_mem fun i hi => hh i hi _ (h i hi))
theorem norm_order (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i)))
    (hw : Within V f) (hh : ∀ i ∈ s, ∀ a, Normal V (p i) a → a^m * H i ∈ V)
    (hx : x ∈ V) (ht : t ∈ V.nonunits)
    (he : Multiple V t (f.eval x)) (hu : Live V ((derivative f).eval x))
    (h₀ : ∀ i ∈ s, Near V t (p i) x → Multiple V (t^n) (H i)) :
    Multiple V (t^n) (b^m * (∏ i ∈ s, H i)) := by
  choose q hq using fun i => normal_exists V (p i)
  have h : ∀ i ∈ s, Normal V (p i) (q i) := fun i _ => hq i
  obtain ⟨i,hi,hp⟩ := simple_root h hw (product_normal h hf) hx ht he hu
  rw [normalized_total h,←mul_prod_erase s (fun i => q i^m * H i) hi]
  exact ((((h₀ i hi hp).left (pow_mem (h i hi).scale _)).right
    (prod_mem fun j hj => hh j (mem_of_mem_erase hj) _ (hq j))).left
    (pow_mem (Normal.scalar h hf hw) _))
end Iris71.Gauss
end
end

/- IrisGaussScale -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j k m n : ℕ}
variable {t x y z : K}
variable {ι : Type} {s : Finset ι} {p q : ι → K}
variable {c : K} {H : ι → K}
theorem line_scale (ha : a ≠ 0) (hn : s.card ≤ n)
    (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i))) :
    C (c*a^n)*shrink a f =
      C (c*a^(n-s.card)*b) * ∏ i ∈ s, (Polynomial.X-C (a*p i)) := by
  rw [hf,map_mul (shrink a),shrink_C,_root_.map_prod]
  simp only [shrink_linear ha,prod_mul_distrib,prod_const]
  rw [←C_pow,←mul_assoc,←mul_assoc,←C_mul,←C_mul]
  congr 2
  rw [inv_pow,←div_eq_mul_inv]
  apply (div_eq_iff (pow_ne_zero _ ha)).mpr
  conv => lhs; rw [←Nat.sub_add_cancel hn,pow_add]
  ring
theorem norm_bound (ha : a ≠ 0) (hn : s.card ≤ n)
    (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i)))
    (hw : Within V (C (c*a^n)*shrink a f))
    (hh : ∀ i ∈ s, ∀ q, Normal V (a*p i) q → w*q^m*H i ∈ V) :
    (c*a^(n-s.card))^m*w^s.card * (b^m * ∏ i ∈ s, H i) ∈ V := by
  have h₁ := norm_integral (m:=m) (H:=fun i => w * H i)
    (line_scale ha hn hf) hw (fun i hi q hq => by
      rw [←mul_assoc,mul_comm _ w]; exact hh i hi q hq)
  rw [prod_mul_distrib,prod_const] at h₁
  convert h₁ using 1
  rw [mul_pow (c * _)]
  ring
end Iris71.Gauss
end
end

/- IrisGaussIntegral -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {A K L : Type} [CommRing A] [Field K] [Field L] [Algebra A L]
variable [Algebra A K] [Algebra K L] [IsScalarTower A K L]
theorem integral_test {x : L} (h : ∀ V : ValuationSubring L, (∀ a : A, algebraMap A L a ∈ V) →
    x ∈ V) : IsIntegral A x := by
  let S := (⊥ : Subalgebra A L)
  have hx : x ∈ ⨅ V : {V : ValuationSubring L // (S.toSubring : Set L) ⊆ V.toSubring},
      V.1.toSubring := by
    apply Subring.mem_iInf.mpr
    intro V
    exact h V.1 (fun a => V.2 (S.algebraMap_mem a))
  rw [iInf_valuationSubring_superset,Subring.closure_eq] at hx
  have hx' : IsIntegral S x := (mem_integralClosure_iff S L).mp hx
  exact isIntegral_trans _ hx'
theorem fraction_test [IsFractionRing A K] [IsIntegrallyClosed A]
    {x : K} (h : ∀ V : ValuationSubring L, (∀ a : A, algebraMap A L a ∈ V) →
      algebraMap K L x ∈ V) : ∃ a, algebraMap A K a = x :=
  IsIntegrallyClosed.algebraMap_eq_of_integral
    ((isIntegral_algebraMap_iff (B:=L)).mp (integral_test h))
end Iris71.Gauss
end
end

/- IrisGaussTag -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable {σ k : Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable {f : MvPolynomial σ k} {g : Polynomial (MvPolynomial σ k)} {i m n : ℕ}
variable {w : (σ →₀ ℕ) → ℕ} {d : σ →₀ ℕ}
def tag (w : (σ →₀ ℕ) → ℕ) (f : R₀) : R₁ :=
  ∑ d ∈ f.support, Polynomial.C (monomial d (f.coeff d))*Polynomial.X^(w d)
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → R₁) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem read_tag (w : (σ →₀ ℕ) → ℕ) (f : R₀) (hd : d ∈ f.support) :
    ((tag w f).coeff (w d)).coeff d = f.coeff d := by
  rw [tag,slot_sum,coeff_sum,sum_eq_single_of_mem d hd]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro x _ hx
  rw [Polynomial.coeff_C_mul_X_pow]
  split
  · rw [coeff_monomial,ite_eq_right hx]
  rfl
theorem tag_ne (hf : f ≠ 0) (w : (σ →₀ ℕ) → ℕ) : tag w f ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hf
  intro h
  apply mem_support_iff.mp hd
  rw [←read_tag w _ hd,h,Polynomial.coeff_zero];rfl
theorem tag_lower (hh : Polynomial.X^m*g = tag w f) :
    ∀ d ∈ f.support, m ≤ w d := by
  intro d hd
  by_contra hn
  apply mem_support_iff.mp hd
  rw [←read_tag w _ hd,←hh,Polynomial.coeff_X_pow_mul',ite_eq_right hn];rfl
abbrev anchor (σ k : Type) [Field k] : MvPolynomial σ k →ₐ[k]
    FractionRing (Polynomial (MvPolynomial σ k)) :=
  IsScalarTower.toAlgHom k (MvPolynomial σ k) _
abbrev slot (σ k : Type) [Field k] : FractionRing (Polynomial (MvPolynomial σ k)) :=
  algebraMap (Polynomial (MvPolynomial σ k)) _ Polynomial.X
theorem anchor_value (f : R₀) :
    anchor σ k f = algebraMap R₁ K₁ (Polynomial.C f) :=
  IsScalarTower.algebraMap_apply R₀ R₁ K₁ f
theorem slot_ne (σ k : Type) [Field k] : slot σ k ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
theorem tag_image (w : (σ →₀ ℕ) → ℕ) (f : R₀) :
    algebraMap R₁ K₁ (tag w f) =
      ∑ d ∈ f.support, anchor σ k (monomial d (f.coeff d))*(slot σ k)^(w d) := by
  simp only [tag,map_sum,map_mul,map_pow,anchor_value,slot]
end Iris71.Gauss
end
end

/- IrisGaussTouch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable {σ k : Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable {f : MvPolynomial σ k} {g : Polynomial (MvPolynomial σ k)} {i m n : ℕ}
abbrev singleton (j : σ) (n : ℕ) : σ →₀ ℕ := Finsupp.single j n
def paint (w : (σ →₀ ℕ) →+ ℕ) (s : K₁) : R₀ →ₐ[k] K₁ :=
  aeval (fun j => anchor σ k (MvPolynomial.X j)*s^(w (singleton j 1)))
variable {w : (σ →₀ ℕ) →+ ℕ}
theorem paint_mono (w : (σ →₀ ℕ) →+ ℕ) (s : K₁) (d : σ →₀ ℕ) (c : k) :
    paint w s (monomial d c) = anchor σ k (monomial d c)*s^(w d) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [map_zero,pow_zero,mul_one,monomial_zero']
    exact ((paint w s).commutes c).trans ((anchor σ k).commutes c).symm
  | single_add j n d _ _ ih =>
    have he : w (Finsupp.single j n) = w (singleton j 1)*n := by
      have hl : Finsupp.single j n = n • singleton j 1 := by
        ext x;by_cases h : x=j
        · subst x; simp [singleton]
        simp [singleton,h]
      rw [hl,map_nsmul,smul_eq_mul,mul_comm]
    rw [add_comm (Finsupp.single j n),monomial_add_single,map_add,he,
      map_mul,map_pow,ih,map_mul,map_pow,paint,aeval_X,pow_add,pow_mul,mul_pow]
    ring
theorem paint_eq (f : R₀) (w : (σ →₀ ℕ) →+ ℕ) :
    paint w (slot σ k) f = algebraMap R₁ K₁ (tag w f) := by
  rw [tag_image]
  conv => lhs;rw [as_sum f,map_sum]
  exact sum_congr rfl (fun i _ => paint_mono ..)
theorem paint_reverse (h : ∀ d ∈ f.support, w d ≤ n) :
    slot σ k^n * paint w (slot σ k)⁻¹ f =
      algebraMap R₁ K₁ (tag (fun d => n-w d) f) := by
  rw [tag_image]
  conv => lhs;rw [as_sum f,map_sum,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [paint_mono,mul_left_comm,inv_pow,←pow_sub₀ (slot σ k) (slot_ne σ k) (h d hd)]
theorem paint_injective (w : (σ →₀ ℕ) →+ ℕ) :
    Function.Injective (paint w (slot σ k)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  rw [paint_eq] at hf
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (tag_ne h w)) hf
theorem paint_reverse_injective (w : (σ →₀ ℕ) →+ ℕ) :
    Function.Injective (paint w (slot σ k)⁻¹) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have hs := paint_reverse (f:=f) (w:=w) (n:=f.support.sup w)
    (fun _ hd => le_sup hd)
  rw [hf,mul_zero] at hs
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R₁ K₁)).mpr (tag_ne h _)) hs.symm
end Iris71.Gauss
end
end

/- IrisGaussCharts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable {σ k : Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable {f : MvPolynomial σ k} {g : Polynomial (MvPolynomial σ k)} {i m n : ℕ}
def mark (i : σ) : (σ →₀ ℕ) →+ ℕ where
  toFun d := d i
  map_zero' := rfl
  map_add' _ _ := rfl
def infinity (k : Type) [Field k] (i : σ) : MvPolynomial σ k →ₐ[k] FractionRing (Polynomial (MvPolynomial σ k)) :=
  paint (mark i) (slot σ k)⁻¹
def germ (x : σ → k) : R₀ →ₐ[k] K₁ :=
  (paint Finsupp.degree (slot σ k)).comp (around x)
theorem infinity_X (i j : σ) :
    infinity k i (MvPolynomial.X j) =
      anchor σ k (MvPolynomial.X j)*(if i=j then (slot σ k)⁻¹ else 1) := by
  rw [infinity,paint,aeval_X]
  simp [mark,singleton,Finsupp.single_apply,eq_comm]
theorem germ_X (x : σ → k) (i : σ) :
    germ x (MvPolynomial.X i) = algebraMap k K₁ (x i)+anchor σ k (MvPolynomial.X i)*slot σ k := by
  simp [germ,around,paint,singleton,add_comm]
theorem infinity_injective (k : Type) [Field k] (i : σ) :
    Function.Injective (infinity k i) := paint_reverse_injective _
theorem germ_injective (x : σ → k) : Function.Injective (germ x) :=
  (paint_injective Finsupp.degree).comp (around_injective x)
theorem germ_lower {x : σ → k} (h : algebraMap R₁ K₁ g = germ x f / slot σ k^n) :
    f ∈ thick x n := by
  have he : Polynomial.X^n * g = tag Finsupp.degree (around x f) := by
    apply IsFractionRing.injective R₁ K₁
    rw [map_mul,map_pow,h,←paint_eq]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (slot_ne σ k))
  change around x f ∈ idealOfVars σ k^n
  exact (mem_pow_idealOfVars_iff ..).mpr (tag_lower he)
theorem infinity_upper {i : σ} (h : algebraMap R₁ K₁ g = slot σ k^n * infinity k i f) :
    degreeOf i f ≤ n := by
  let m := degreeOf i f + n
  have hu : ∀ d ∈ f.support, mark i d ≤ m := fun _ hd =>
    (degreeOf_le_iff.mp le_rfl _ hd).trans (Nat.le_add_right ..)
  have he : Polynomial.X^(degreeOf i f) * g = tag (fun d => m-mark i d) f := by
    apply IsFractionRing.injective R₁ K₁
    rw [map_mul,map_pow,h,←paint_reverse hu,←mul_assoc]
    exact congrArg (· * infinity k i f) (pow_add (slot σ k) _ _).symm
  apply degreeOf_le_iff.mpr
  intro d hd
  have hh : degreeOf i f ≤ degreeOf i f+n-d i := tag_lower he d hd
  have h₁ := degreeOf_le_iff.mp (le_refl (degreeOf i f)) d hd
  omega
end Iris71.Gauss
end
end

/- IrisGaussLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable {σ k : Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable {f : MvPolynomial σ k} {g : Polynomial (MvPolynomial σ k)} {i m n : ℕ}
theorem descend_aux (k A K B : Type) [Field B] [IsAlgClosed B] [Field k] [CommRing A] [Field K] [Algebra K B] [IsIntegrallyClosed A]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    (x : K) (h : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
      (φ : K →ₐ[k] L) (V : ValuationSubring L), (∀ a : A, φ (algebraMap A K a) ∈ V) →
        φ x ∈ V) : ∃ a, algebraMap A K a = x := by
  let L := B
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  apply fraction_test (L:=L)
  exact h L (IsScalarTower.toAlgHom k K L)
theorem descend (k A K : Type) [Field k] [CommRing A] [Field K] [IsIntegrallyClosed A]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsFractionRing A K] [IsScalarTower k A K]
    (x : K) (h : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
      (φ : K →ₐ[k] L) (V : ValuationSubring L), (∀ a : A, φ (algebraMap A K a) ∈ V) →
        φ x ∈ V) : ∃ a, algebraMap A K a = x := by
  exact descend_aux k A K (AlgebraicClosure K) x h
abbrev Ground (σ k : Type) [Field k] := FractionRing (MvPolynomial σ k)
abbrev unitMap (σ k : Type) [Field k] :=
  IsScalarTower.toAlgHom k (MvPolynomial σ k) (Ground σ k)
theorem unit_value (f : R₀) : unitMap σ k f = algebraMap R₀ (Ground σ k) f := rfl
theorem transfer {L : Type} [Field L] [Algebra k L] (φ : K₁ →ₐ[k] L)
    {ψ : R₀ →ₐ[k] K₁} (hψ : Function.Injective ψ) :
    ∃ χ : Ground σ k →ₐ[k] L, ∀ f : R₀, χ (unitMap σ k f) = φ (ψ f) := by
  let w : Ground σ k →ₐ[k] K₁ := IsFractionRing.liftAlgHom hψ
  refine ⟨φ.comp w,fun f => ?_⟩
  rw [AlgHom.comp_apply,unit_value]
  unfold w
  rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  rfl
theorem within_base {L : Type} [Field L] [Algebra k L] {φ : K₁ →ₐ[k] L}
    {V : ValuationSubring L} (h : ∀ a : R₁, φ (algebraMap R₁ K₁ a) ∈ V) :
    (∀ c : k, algebraMap k L c ∈ V) ∧ φ (slot σ k) ∈ V ∧
      (∀ f : R₀, φ (anchor σ k f) ∈ V) := by
  refine ⟨fun c => ?_,h _,fun f => ?_⟩
  · rw [←φ.commutes,IsScalarTower.algebraMap_apply k R₁ K₁]
    exact h _
  rw [anchor_value]
  exact h _
end Iris71.Gauss
end
end

/- IrisGaussMeasure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable {σ k : Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable {f : MvPolynomial σ k} {g : Polynomial (MvPolynomial σ k)} {i m n : ℕ}
variable {L : Type} [Field L] [Algebra k L] {V : ValuationSubring L}
variable [Fintype σ] {x : Ground σ k} {d : σ → ℕ}
def coord (χ : Ground σ k →ₐ[k] L) (i : σ) := χ (unitMap σ k (MvPolynomial.X i))
def Bound (x : Ground σ k) (d : σ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ : Ground σ k →ₐ[k] L)
    (V : ValuationSubring L), (∀ c : k, algebraMap k L c ∈ V) →
    ∀ a : σ → L, (∀ i, a i ≠ 0) → (∀ i, a i ∈ V) → (∀ i, a i * coord χ i ∈ V) →
      (∏ i, a i^(d i)) * χ x ∈ V
def Order (x : Ground σ k) (z : σ → k) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (χ : Ground σ k →ₐ[k] L)
    (V : ValuationSubring L), (∀ c : k, algebraMap k L c ∈ V) →
    ∀ t ∈ V.nonunits, (∀ i, Near V t (coord χ i) (algebraMap k L (z i))) →
      Multiple V (t^m) (χ x)
theorem Bound.polynomial (h : Bound x d) : ∃ f, unitMap σ k f = x := by
  apply descend k R₀ (Ground σ k)
  intro L _ _ _ χ V hv
  have hc (c : k) : algebraMap k L c ∈ V := by
    rw [←χ.commutes,IsScalarTower.algebraMap_apply k R₀ (Ground σ k)]
    exact hv _
  have hm := h L χ V hc (fun _ => 1) (fun _ => one_ne_zero) (fun _ => V.one_mem)
    (fun i => by rw [one_mul];exact hv _)
  simpa using hm
theorem Bound.degree (h : Bound x d) (hf : unitMap σ k f = x) (i : σ) :
    degreeOf i f ≤ d i := by
  suffices ∃ g : R₁, algebraMap R₁ K₁ g = slot σ k^(d i)*infinity k i f by
    obtain ⟨g,hg⟩ := this
    exact infinity_upper hg
  apply descend k R₁ K₁
  intro L _ _ _ φ V hv
  obtain ⟨hc,ht,ha⟩ := within_base hv
  obtain ⟨χ,hχ⟩ := transfer φ (infinity_injective k i)
  let t := φ (slot σ k)
  have ht' : t ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr (slot_ne σ k)
  let a : σ → L := fun j => if i=j then t else 1
  have h₁ : ∀ j, a j ≠ 0 := fun j => by unfold a;split <;> first | exact ht' | exact one_ne_zero
  have h₂ : ∀ j, a j ∈ V := fun j => by
    unfold a;split
    · exact ht
    exact V.one_mem
  have h₃ (j : σ) : a j*coord χ j ∈ V := by
    rw [coord,hχ,infinity_X,map_mul]
    unfold a
    by_cases hj : i=j
    · rw [ite_eq_left hj,ite_eq_left hj,map_inv₀,mul_left_comm,mul_inv_cancel₀ ht',mul_one]
      exact ha _
    rw [ite_eq_right hj,ite_eq_right hj,map_one,one_mul,mul_one]
    exact ha _
  have h₄ : (∏ j, a j ^ d j) = t^(d i) := by
    rw [prod_eq_single i]
    · simp [a]
    · intro j _ hj
      simp [a,Ne.symm hj]
    simp
  have hh := h L χ V hc a h₁ h₂ h₃
  rw [h₄,←hf,hχ] at hh
  rw [map_mul,map_pow]
  exact hh
end Iris71.Gauss
end
end

/- IrisGaussOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open MvPolynomial Finset Koala73.Geometry Atlas71.Multi
open scoped Polynomial Classical
variable {σ k : Type} [Field k]
local notation "R₀" => MvPolynomial σ k
local notation "R₁" => Polynomial (MvPolynomial σ k)
local notation "K₁" => FractionRing (Polynomial (MvPolynomial σ k))
variable {f : MvPolynomial σ k} {g : Polynomial (MvPolynomial σ k)} {i m n : ℕ}
variable {L : Type} [Field L] [Algebra k L] {V : ValuationSubring L}
variable [Fintype σ] {x : Ground σ k} {d : σ → ℕ}
theorem Order.thick {z : σ → k} (h : Order x z m) (hf : unitMap σ k f = x) :
    f ∈ Koala73.Geometry.thick z m := by
  suffices ∃ g : R₁, algebraMap R₁ K₁ g = germ z f / slot σ k^m by
    obtain ⟨g,hg⟩ := this
    exact germ_lower hg
  apply descend k R₁ K₁
  intro L _ _ _ φ V hv
  obtain ⟨hc,ht,ha⟩ := within_base hv
  obtain ⟨χ,hχ⟩ := transfer φ (germ_injective z)
  let t := φ (slot σ k)
  have ht' : t ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr (slot_ne σ k)
  rw [map_div₀,map_pow]
  by_cases he : t ∈ V.nonunits
  · have h₁ (j : σ) : Near V t (coord χ j) (algebraMap k L (z j)) := by
      rw [Near,coord,hχ,germ_X,map_add,map_mul,φ.commutes,add_sub_cancel_left]
      exact (Multiple.base _ _).left (ha _)
    obtain ⟨a,ha',h₂⟩ := h L χ V hc t he h₁
    rw [←hf,hχ] at h₂
    rw [h₂,mul_div_cancel_left₀ _ (pow_ne_zero m ht')]
    exact ha'
  have hx : φ (germ z f) ∈ V := by
    rw [germ,AlgHom.comp_apply,paint_eq]
    exact hv _
  rw [div_eq_mul_inv,←inv_pow]
  exact mul_mem hx (pow_mem (Live.inv he) _)
theorem Bound.eliminate (h : Bound x d) (hx : x ≠ 0) :
    ∃ f : R₀, f ≠ 0 ∧ (∀ i, degreeOf i f ≤ d i) ∧
      ∀ z m, Order x z m → f ∈ thick z m := by
  obtain ⟨f,hf⟩ := h.polynomial
  exact ⟨f,fun h₀ => hx (by rw [←hf,h₀,map_zero]),h.degree hf,
    fun _ _ hu => hu.thick hf⟩
end Iris71.Gauss
end
end

/- IrisGaussNorm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {F K L : Type} [Field F] [Field K] [Field L]
variable {f g : K[X]} {x : AdjoinRoot f} {n : ℕ}
omit [Field L] in
theorem list_packet {s : Multiset L} (h : s.card = n) :
    ∃ p : Fin n → L, s = ↑(List.ofFn p) := by
  subst n
  induction s using Quotient.inductionOn with | _ l
  exact ⟨l.get,by rw [List.ofFn_get];rfl⟩
omit [Field L] in
theorem prod_list {R : Type} [CommMonoid R] (p : Fin n → L) (g : L → R) :
    (Multiset.map g ↑(List.ofFn p)).prod = ∏ i, g (p i) := by
  rw [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
  rfl
def representative (f : K[X]) (x : AdjoinRoot f) : K[X] :=
  (AdjoinRoot.mk_surjective x).choose
theorem mk_rep (x : AdjoinRoot f) : AdjoinRoot.mk f (representative f x) = x :=
  (AdjoinRoot.mk_surjective x).choose_spec
def normOf (f : K[X]) (x : AdjoinRoot f) :=
  f.resultant (representative f x) / f.leadingCoeff^(representative f x).natDegree
theorem normOf_ne (hf : Irreducible f) (hx : x ≠ 0) : normOf f x ≠ 0 := by
  have hg : ¬ f ∣ representative f x := fun h => hx ((mk_rep _).symm.trans
    (AdjoinRoot.mk_eq_zero.mpr h))
  exact div_ne_zero (resultant_ne_zero _ _ ((hf.isCoprime_or_dvd _).resolve_right hg))
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))
variable [Algebra F K] [Algebra F L] [IsAlgClosed L]
theorem normOf_factor (hf : f ≠ 0) (χ : K →ₐ[F] L) :
    ∃ τ : Fin f.natDegree → (AdjoinRoot f →ₐ[F] L),
      (∀ i c, τ i (AdjoinRoot.of f c) = χ c) ∧
      f.map χ.toRingHom = C (χ f.leadingCoeff) *
        ∏ i, (Polynomial.X-C (τ i (AdjoinRoot.root f))) ∧
      ∀ x : AdjoinRoot f, χ (normOf f x) = ∏ i, τ i x := by
  let u := χ.toRingHom
  have hi : Function.Injective u := χ.injective
  have hs := IsAlgClosed.splits (f.map u)
  have hl := hs.natDegree_eq_card_roots.symm.trans (natDegree_map_eq_of_injective hi _)
  obtain ⟨p,hp⟩ := list_packet hl
  have he (i : Fin f.natDegree) : eval₂ u (p i) f = 0 := by
    rw [eval₂_eq_eval_map]
    apply (mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf)).mp
    rw [hp,Multiset.mem_coe]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  let τ (i : Fin f.natDegree) := AdjoinRoot.liftAlgHom f χ (p i) (he i)
  refine ⟨τ,fun i c => AdjoinRoot.liftAlgHom_of ..,?_,?_⟩
  · have hh := hs.eq_prod_roots
    rw [leadingCoeff_map_of_injective hi,hp,prod_list] at hh
    simp only [τ,AdjoinRoot.liftAlgHom_root]
    exact hh
  intro x
  let g := representative f x
  have h₁ : u (f.resultant g) = u f.leadingCoeff^g.natDegree *
      ∏ i, (g.map u).eval (p i) := by
    have hq := resultant_eq_prod_eval (f.map u) (g.map u) g.natDegree natDegree_map_le hs
    rw [natDegree_map_eq_of_injective hi f,resultant_map_map,hp,prod_list,
      leadingCoeff_map_of_injective hi] at hq
    exact hq
  change u (f.resultant g / f.leadingCoeff^g.natDegree) = _
  rw [map_div₀,h₁,map_pow,mul_div_cancel_left₀ _
    (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr (leadingCoeff_ne_zero.mpr hf)))]
  apply prod_congr rfl
  intro i hi
  conv => rhs; rw [←mk_rep x]
  exact (AdjoinRoot.liftAlgHom_mk f χ (p i) (he i) g).trans
    (eval₂_eq_eval_map u) |>.symm
end Iris71.Gauss
end
end

/- IrisGaussBounds -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {k L : Type} [Field k] [Field L] [Algebra k L]
local notation "R₀" => MvPolynomial (Fin 3) k
local notation "K₀" => Ground (Fin 3) k
variable {f : Polynomial (Ground (Fin 3) k)} {r : AdjoinRoot f}
variable {x y a b D A B m n : ℕ}
def cost (α : Fin 3 → L) (a b x : ℕ) := α 1^a * α 2^b * α 0^x
structure Scale (χ : K₀ →ₐ[k] L) (V : ValuationSubring L) (α : Fin 3 → L) : Prop where
  base : ∀ c : k, algebraMap k L c ∈ V
  nonzero : ∀ i, α i ≠ 0
  member : ∀ i, α i ∈ V
  position : ∀ i, α i*coord χ i ∈ V
def PlaneCap (f : Polynomial K₀) (a b x : ℕ) :=
  ∀ (L : Type) [Field L] [Algebra k L] (χ : K₀ →ₐ[k] L)
    (V : ValuationSubring L) (α : Fin 3 → L), Scale χ V α →
    Within V (C (cost α a b x)*shrink (α 0) (f.map χ.toRingHom))
def RootCap (f : Polynomial K₀) (r : AdjoinRoot f) (A B D m : ℕ) :=
  ∀ (L : Type) [Field L] [Algebra k L] (χ : K₀ →ₐ[k] L)
    (V : ValuationSubring L) (α : Fin 3 → L), Scale χ V α →
    ∀ τ : AdjoinRoot f →ₐ[k] L, (∀ c, τ (AdjoinRoot.of f c) = χ c) →
    ∀ q, Normal V (α 0*τ (AdjoinRoot.root f)) q → cost α A B D*q^m*τ r ∈ V
def sweep (f : Polynomial K₀) (r : AdjoinRoot f) (m : ℕ) :=
  f.leadingCoeff^m*normOf f r
theorem sweep_ne (m : ℕ) (hf : Irreducible f) (hr : r ≠ 0) :
    sweep f r m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero)) (normOf_ne hf hr)
def widths (x y a b D m A B : ℕ) : Fin 3 → ℕ :=
  ![y*D+(x-y)*m,y*A+a*m,y*B+b*m]
theorem widths_cost (α : Fin 3 → L) :
    (∏ i, α i^(widths x y a b D m A B i)) =
      cost α a b (x-y)^m * cost α A B D ^ y := by
  simp [Fin.prod_univ_three,widths,cost,pow_add,mul_pow]
  simp only [←pow_mul]
  ring
theorem sweep_bound (hf : f ≠ 0) (hy : f.natDegree = y) (hx : y ≤ x)
    (hp : PlaneCap f a b x) (hr : RootCap f r A B D m) :
    Bound (sweep f r m) (widths x y a b D m A B) := by
  intro L _ _ _ χ V hc α h₁ h₂ h₃
  have h : Scale χ V α := ⟨hc,h₁,h₂,h₃⟩
  obtain ⟨τ,ht,he,hn⟩ := normOf_factor hf χ
  have hy' : #(univ : Finset (Fin f.natDegree)) = y := by simp [hy]
  have hh := norm_bound (a:=α 0) (h₁ 0) (hy'.le.trans hx)
    (m:=m) (w:=cost α A B D) (H:=fun i => τ i r)
    (c:=α 1^a*α 2^b) he (hp L χ V α h)
    (fun i _ q hq => hr L χ V α h _ (ht i) q hq)
  rw [hy'] at hh
  rw [widths_cost,sweep,map_mul,map_pow,hn]
  exact hh
end Iris71.Gauss
end
end

/- IrisGaussVisit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {k L : Type} [Field k] [Field L] [Algebra k L]
local notation "R₀" => MvPolynomial (Fin 3) k
local notation "K₀" => Ground (Fin 3) k
variable {f : Polynomial (Ground (Fin 3) k)} {r : AdjoinRoot f}
variable {x y a b D A B m n : ℕ}
variable {z : Fin 3 → k} {χ : K₀ →ₐ[k] L} {V : ValuationSubring L} {t : L}
structure Chart (χ : K₀ →ₐ[k] L) (V : ValuationSubring L) (t : L) (z : Fin 3 → k) :
    Prop where
  base : ∀ c : k, algebraMap k L c ∈ V
  positive : t ∈ V.nonunits
  near : ∀ i, Near V t (coord χ i) (algebraMap k L (z i))
theorem Near.bound {x y : L} (hx : Near V t x y) (ht : t ∈ V.nonunits) (hy : y ∈ V) :
    x ∈ V := by
  simpa only [sub_add_cancel] using add_mem (Multiple.bound hx (V.nonunits_le ht)) hy
theorem shrink_one (g : L[X]) : shrink 1 g = g := by
  ext n
  simp only [shrink_coeff,inv_one,one_pow,mul_one]
theorem cost_one (a b x : ℕ) : cost (1 : Fin 3 → L) a b x = 1 := by simp [cost]
def Visit (f : K₀[X]) (r : AdjoinRoot f) (z : Fin 3 → k) (u : k) (n : ℕ) :=
  ∀ (L : Type) [Field L] [Algebra k L] (χ : K₀ →ₐ[k] L)
    (V : ValuationSubring L) (t : L), Chart χ V t z →
    Multiple V t ((f.map χ.toRingHom).eval (algebraMap k L u)) ∧
    Live V ((derivative (f.map χ.toRingHom)).eval (algebraMap k L u)) ∧
    ∀ τ : AdjoinRoot f →ₐ[k] L, (∀ c, τ (AdjoinRoot.of f c) = χ c) →
      Near V t (τ (AdjoinRoot.root f)) (algebraMap k L u) → Multiple V (t^n) (τ r)
theorem sweep_order {u : k} (hf : f ≠ 0) (hp : PlaneCap f a b x)
    (hr : RootCap f r A B D m) (hv : Visit f r z u n) :
    Order (sweep f r m) z n := by
  intro L _ _ _ χ V hc t ht hz
  have h : Chart χ V t z := ⟨hc,ht,hz⟩
  obtain ⟨τ,hτ,he,hn⟩ := normOf_factor hf χ
  have hs : Scale χ V (1 : Fin 3 → L) := by
    refine ⟨hc,fun _ => one_ne_zero,fun _ => V.one_mem,?_⟩
    intro i
    rw [Pi.one_apply,one_mul]
    exact (h.near i).bound ht (hc _)
  have hw := hp L χ V 1 hs
  rw [cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hw
  have h₁ (i : Fin f.natDegree) (_ : i ∈ univ) (q : L)
      (hq : Normal V (τ i (AdjoinRoot.root f)) q) :
      q^m*τ i r ∈ V := by
    have hh := hr L χ V 1 hs _ (hτ i) q
      (by rw [Pi.one_apply,one_mul];exact hq)
    rwa [cost_one,one_mul] at hh
  obtain ⟨h₀,hu,h₂⟩ := hv L χ V t h
  rw [sweep,map_mul,map_pow,hn]
  exact norm_order he hw h₁ (hc u) ht h₀ hu (fun i _ => h₂ _ (hτ i))
end Iris71.Gauss
end
end
