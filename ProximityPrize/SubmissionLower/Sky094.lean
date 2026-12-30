import ProximityPrize.SubmissionLower.Sky018
import ProximityPrize.SubmissionLower.Sky012
import ProximityPrize.SubmissionLower.Sky050
import ProximityPrize.SubmissionLower.Cross

set_option linter.all false
set_option Elab.async false

section UnitSky094
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
end UnitSky094

section UnitSky095
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss
open MvPolynomial (degreeOf)
open scoped Polynomial Classical
section
variable {k : Type} [Field k]
abbrev Pair (k : Type) [Field k] := MvPolynomial (Fin 2) k
def insertV (k : Type) [Field k] : Polynomial k →ₐ[k] Pair k :=
  Polynomial.aeval (MvPolynomial.X 0)
def takeV (k : Type) [Field k] : Pair k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X,0]
theorem take_insert (f : Polynomial k) : takeV k (insertV k f) = f := by
  have e : (takeV k).comp (insertV k) = AlgHom.id k _ := by
    ext
    simp only [AlgHom.comp_apply,AlgHom.id_apply,insertV,Polynomial.aeval_X,
      takeV,MvPolynomial.aeval_X];rfl
  exact DFunLike.congr_fun e f
theorem insert_take {F : Pair k} (hw : degreeOf 1 F = 0) : insertV k (takeV k F) = F := by
  let g := (insertV k).comp (takeV k)
  let i := AlgHom.id k (Pair k)
  apply MvPolynomial.hom_congr_vars (f₁:=g.toRingHom) (f₂:=i.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (g.commutes c).trans (i.commutes c).symm
  intro j hj _
  change insertV k (takeV k (MvPolynomial.X j)) = MvPolynomial.X j
  rw [takeV,MvPolynomial.aeval_X]
  fin_cases j
  · exact Polynomial.aeval_X (R:=k) _
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hw).elim
theorem insert_degree (f : Polynomial k) : degreeOf 0 (insertV k f) = f.natDegree := by
  have e : MvPolynomial.finSuccEquiv k 1 (insertV k f) =
      f.map (MvPolynomial.C (σ:=Fin 1)) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.map_add]
    | monomial n a =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insertV,
        Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
        AlgEquiv.commutes,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_mul,
        Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
      rfl
  rw [←MvPolynomial.natDegree_finSuccEquiv,e,
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
theorem take_prime {F : Pair k} (hw : degreeOf 1 F = 0)
    (hp : Prime F) : Prime (takeV k F) := by
  constructor
  · intro hh
    exact hp.ne_zero ((insert_take hw).symm.trans (by rw [hh,map_zero]))
  constructor
  · intro hh
    exact hp.not_isUnit ((insert_take hw) ▸ hh.map (insertV k))
  intro a b hab
  have ht := map_dvd (insertV k) hab
  rw [map_mul,insert_take hw] at ht
  rcases hp.dvd_or_dvd ht with h|h
  · left
    have he := map_dvd (takeV k) h
    rwa [take_insert] at he
  right
  have he := map_dvd (takeV k) h
  rwa [take_insert] at he
end
def fieldSlots : (Fin 2 ⊕ Fin 3) ≃ Fin 5 :=
  (finSumFinEquiv.trans (Equiv.swap 0 2)).trans (Equiv.swap 1 2)
abbrev Scalar := Ground (Fin 3) Ω
def plane : R →ₐ[Ω] Polynomial Scalar :=
  ((takeV Scalar).restrictScalars Ω).comp (generic fieldSlots Ω)
variable {F G : R}
theorem field_degree (i : Fin 2) (F : R) :
    degreeOf i (generic fieldSlots Ω F) = degreeOf (fieldSlots (.inl i)) F := by
  rw [MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup]
  exact wt_generic fieldSlots (fun m => m i) F
theorem field_free (h : degreeOf 2 F = 0) :
    degreeOf 1 (generic fieldSlots Ω F) = 0 := by rw [field_degree];exact h
theorem plane_degree (h : degreeOf 2 F = 0) : (plane F).natDegree = planeY F := by
  change (takeV Scalar (generic fieldSlots Ω F)).natDegree = _
  rw [←insert_degree,insert_take (field_free h),field_degree]
  rfl
theorem plane_proper (hw : degreeOf 2 F = 0) (hy : 0 < planeY F) :
    Ideal.span {generic fieldSlots Ω F} ≠ ⊤ := by
  intro hh
  have hu := (Ideal.span_singleton_eq_top.mp hh).map (takeV Scalar)
  exact (Nat.ne_of_gt hy) ((plane_degree hw).symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
theorem plane_prime (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F) :
    Prime (plane F) := by
  have ht := (incident_prime fieldSlots hp (plane_proper hw hy)
    (Ideal.mem_span_singleton_self _)).1
  have hn := (map_ne_zero_iff _ (generic_injective fieldSlots Ω)).mpr hp.ne_zero
  exact take_prime (field_free hw) ((Ideal.span_singleton_prime hn).mp ht)
theorem plane_dvd (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hg : degreeOf 2 G = 0) (he : plane F ∣ plane G) : F ∣ G := by
  apply incident_dvd fieldSlots hp (plane_proper hw hy) (Ideal.mem_span_singleton_self _)
  have hh := map_dvd (insertV Scalar) he
  change insertV Scalar (takeV Scalar (generic fieldSlots Ω F)) ∣ insertV Scalar (takeV Scalar (generic fieldSlots Ω G)) at hh
  rwa [insert_take (field_free hw),insert_take (field_free hg)] at hh
end Iris71.Geo.Radial
end
end

/- IrisRadialUnpack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Finset Gauss
open scoped Classical
variable {i : Fin 5} {F : R} {n : ℕ} {d : Fin 5 →₀ ℕ}
def unpack (i : Fin 5) : R →ₐ[Ω] Polynomial R :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem unpack_free (hw : degreeOf i F = 0) : unpack i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(unpack i).toRingHom)
    (f₂:=(Polynomial.C : R →+* Polynomial R)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (unpack i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change unpack i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [unpack,aeval_X,ite_eq_right h]
theorem unpack_at (i : Fin 5) (F : R) :
    (unpack i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [unpack_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,unpack,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem unpack_mono (i : Fin 5) (d : Fin 5 →₀ ℕ) (c : Ω) :
    unpack i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,unpack_free hw,map_pow,unpack,aeval_X,ite_eq_left rfl]
theorem unpack_support (h : d ∈ ((unpack i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [unpack_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem unpack_clean (i : Fin 5) (F : R) (n : ℕ) :
    degreeOf i ((unpack i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := unpack_support hd
  exact Finsupp.erase_same.le
theorem unpack_degree (i : Fin 5) (F : R) : (unpack i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := unpack_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
end Iris71.Geo.Radial
end
end

/- IrisRadialQuotient -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open MvPolynomial (aeval degreeOf)
open scoped Classical Polynomial
variable {F G : R}
abbrev Root (F : R) := AdjoinRoot (plane F)
def residue (F : R) : R →+* Root F :=
  (AdjoinRoot.mk (plane F)).comp plane.toRingHom
def vertical (F : R) : R →+* Polynomial (Root F) :=
  (Polynomial.mapRingHom (residue F)).comp (unpack 2).toRingHom
theorem residue_dvd (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hg : degreeOf 2 G = 0) (he : residue F G = 0) : F ∣ G :=
  plane_dvd hp hw hy hg (AdjoinRoot.mk_eq_zero.mp he)
theorem vertical_free (F : R) (hw : degreeOf 2 G = 0) :
    vertical F G = Polynomial.C (residue F G) := by
  change (unpack 2 G).map _ = _
  rw [unpack_free hw,Polynomial.map_C]
theorem vertical_coeff (F G : R) (i : ℕ) :
    (vertical F G).coeff i = residue F ((unpack 2 G).coeff i) := by
  change ((unpack 2 G).map _).coeff i = _
  rw [Polynomial.coeff_map]
theorem vertical_dvd (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (he : vertical F G = 0) : F ∣ G := by
  have hd : Polynomial.C F ∣ unpack 2 G := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply residue_dvd hp hw hy (unpack_clean ..)
    rw [←vertical_coeff,he,Polynomial.coeff_zero]
  have hv := Polynomial.eval_dvd (x:=MvPolynomial.X 2) hd
  rwa [Polynomial.eval_C,unpack_at] at hv
def initial (i : Fin 3) : Scalar := unitMap (Fin 3) Ω (MvPolynomial.X i)
theorem plane_main (i : Fin 2) : plane (MvPolynomial.X (fieldSlots (.inl i))) =
    (![Polynomial.X,0] : Fin 2 → Polynomial Scalar) i := by
  change takeV Scalar (generic fieldSlots Ω (MvPolynomial.X (fieldSlots (.inl i)))) = _
  rw [generic_left,takeV,MvPolynomial.aeval_X]
theorem plane_aux (i : Fin 3) : plane (MvPolynomial.X (fieldSlots (.inr i))) =
    Polynomial.C (initial i) := by
  change takeV Scalar (generic fieldSlots Ω (seedPoly fieldSlots Ω i)) = _
  rw [generic_right,AlgHom.commutes];rfl
theorem plane_X (i : Fin 5) : plane (MvPolynomial.X i) =
    ![Polynomial.C (initial 0),Polynomial.X,0,Polynomial.C (initial 1),Polynomial.C (initial 2)] i := by
  fin_cases i
  · exact plane_aux 0
  · exact plane_main 0
  · exact plane_main 1
  · exact plane_aux 1
  exact plane_aux 2
variable {L : Type} [Field L] [Algebra Ω L]
def row (χ : Scalar →ₐ[Ω] L) (u w : L) : Fin 5 → L :=
  ![Gauss.coord χ 0,u,w,Gauss.coord χ 1,Gauss.coord χ 2]
theorem plane_eval (χ : Scalar →ₐ[Ω] L) (u : L) (G : R) :
    ((plane G).map χ.toRingHom).eval u = aeval (row χ u 0) G := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    change ((plane (algebraMap Ω R c)).map _).eval _ = _
    rw [plane.commutes]
    change ((Polynomial.C (algebraMap Ω Scalar c)).map _).eval _ = _
    rw [Polynomial.map_C,Polynomial.eval_C];exact χ.commutes c
  | add f g hf hg => rw [map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.map_mul,Polynomial.eval_mul,hf,map_mul,MvPolynomial.aeval_X,plane_X]
    fin_cases i <;> simp [row,initial,Gauss.coord]
theorem residue_eval (χ : Scalar →ₐ[Ω] L) (τ : Root F →ₐ[Ω] L)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c) (G : R) :
    τ (residue F G) = aeval (row χ (τ (AdjoinRoot.root (plane F))) 0) G := by
  rw [←plane_eval]
  change τ (AdjoinRoot.mk (plane F) (plane G)) = _
  generalize plane G = f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
  | monomial n c =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
      Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    congr 1;exact ht c
end Iris71.Geo.Radial
end
end

/- IrisRadialScale -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable {F : R} {d w a b i : ℕ}
def Dims (F : R) (d w a b : ℕ) : Prop :=
  ∀ e ∈ F.support, e 0 + e 1 + e 2 ≤ d ∧ e 1 + 2*e 2 ≤ w ∧ e 3 ≤ a ∧ e 4 ≤ b
theorem dims_plane (hw : degreeOf 2 F = 0) :
    Dims F (planeX F) (planeY F) (planeA F) (planeB F) := by
  intro e he
  have h : e 2 = 0 := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le e he)
  refine ⟨Finset.le_sup (f:=jetF slots) he,?_,monomial_le_degreeOf 3 he,monomial_le_degreeOf 4 he⟩
  rw [h,mul_zero,add_zero]
  exact monomial_le_degreeOf 1 he
theorem dims_raw {H : Flow.Raw} (hf : Flow.Fits H d w a b) :
    Dims (Flow.includeRaw H) d w a b := by
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf e (by rwa [Flow.raw_support] at he)
  exact ⟨by omega,by omega,h₄,h₅⟩
theorem Dims.bound (h : Dims F d w a b) : degreeOf 2 F ≤ w / 2 := by
  rw [degreeOf_le_iff]
  intro e he
  have := (h e he).2.1
  omega
theorem Dims.unpackV (h : Dims F d w a b) :
    Dims ((unpack 1 F).coeff i) (d-i) (w-i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 1),
    Finsupp.erase_ne (by decide : (2 : Fin 5) ≠ 1),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 1),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 1)]
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem Dims.unpackW (h : Dims F d w a b) :
    Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (1 : Fin 5) ≠ 2),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 2)]
  exact ⟨by omega,by omega,h₃,h₄⟩
variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L}
variable {V : ValuationSubring L} {α : Fin 3 → L} {q v : L}
theorem Dims.scale (h : Dims F d w a b) (hc : Scale χ V α)
    (hq : q ∈ V) (hv : q*(α 0*v) ∈ V) :
    Gauss.cost α a b d * q^w * aeval (row χ v 0) F ∈ V := by
  rw [as_sum F,map_sum,Finset.mul_sum]
  apply V.sum_mem
  intro e he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h e he
  obtain ⟨d',hd⟩ := Nat.exists_eq_add_of_le (by omega : e 0 + e 1 ≤ d)
  obtain ⟨w',hw⟩ := Nat.exists_eq_add_of_le (by omega : e 1 ≤ w)
  obtain ⟨a',ha⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨b',hb⟩ := Nat.exists_eq_add_of_le h₃
  have hh : algebraMap Ω L (F.coeff e) *
      ((α 0*Gauss.coord χ 0)^e 0 * (q*(α 0*v))^e 1 * (0:L)^e 2 *
       (α 1*Gauss.coord χ 1)^e 3 * (α 2*Gauss.coord χ 2)^e 4) *
      (α 0^d' * q^w' * α 1^a' * α 2^b') ∈ V := by
    exact mul_mem (mul_mem (hc.base _) (mul_mem (mul_mem (mul_mem
      (mul_mem (pow_mem (hc.position 0) _) (pow_mem hv _)) (pow_mem V.zero_mem _))
      (pow_mem (hc.position 1) _)) (pow_mem (hc.position 2) _)))
      (mul_mem (mul_mem (mul_mem (pow_mem (hc.member _) _) (pow_mem hq _))
        (pow_mem (hc.member _) _)) (pow_mem (hc.member _) _))
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_five]
  change Gauss.cost α a b d * q^w * (algebraMap Ω L (F.coeff e) *
    (Gauss.coord χ 0^e 0 * v^e 1 * (0:L)^e 2 * Gauss.coord χ 1^e 3 * Gauss.coord χ 2^e 4)) ∈ V
  convert hh using 1
  simp only [Gauss.cost,hd,hw,ha,hb,pow_add,mul_pow]
  ring
end Iris71.Geo.Radial
end
end

/- IrisRadialCaps -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open MvPolynomial (aeval degreeOf)
open Polynomial (C)
open scoped Classical
variable {F Q : R} {d w a b i : ℕ}
variable {L : Type} [Field L]
theorem rescale_cost {α : Fin 3 → L} {q : L} (hα : α 0 ≠ 0) (hq : q ≠ 0)
    (hi : i ≤ d) (hj : 2*i ≤ w) :
    Gauss.cost α a b d * q^w * (α 0 * q^2)⁻¹^i =
      Gauss.cost α a b (d-i) * q^(w-2*i) := by
  simp only [Gauss.cost,pow_sub₀ _ hα hi,pow_sub₀ _ hq hj,
    pow_mul,mul_inv,mul_pow,inv_pow]
  ring
variable [Algebra Ω L] {χ : Scalar →ₐ[Ω] L} {V : ValuationSubring L}
variable {α : Fin 3 → L} {q : L} {τ : Root F →ₐ[Ω] L}
theorem plane_unpack (χ : Scalar →ₐ[Ω] L) (F : R) : (plane F).map χ.toRingHom =
    (unpack 1 F).map (aeval (row χ 0 0)).toRingHom := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [unpack_free (MvPolynomial.degreeOf_C _ _),Polynomial.map_C]
    change (plane (algebraMap Ω R c)).map _ = C (aeval _ (algebraMap Ω R c))
    rw [plane.commutes,AlgHom.commutes]
    change (C (algebraMap Ω Scalar c)).map _ = _
    rw [Polynomial.map_C];exact congrArg C (χ.commutes c)
  | add f g hf hg => rw [map_add,map_add,Polynomial.map_add,Polynomial.map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,Polynomial.map_mul,Polynomial.map_mul,hf,plane_X,
      unpack,MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [row,initial,Gauss.coord]
theorem plane_cap (hw : degreeOf 2 F = 0) :
    PlaneCap (plane F) (planeA F) (planeB F) (planeX F) := by
  intro L _ _ χ V α hc i
  rw [Polynomial.coeff_C_mul,shrink_coeff,plane_unpack,Polynomial.coeff_map]
  by_cases hi : i ≤ planeX F
  · have h := ((dims_plane hw).unpackV (i:=i)).scale hc V.one_mem
      (v:=0) (by rw [mul_zero,mul_zero];exact V.zero_mem)
    rw [one_pow,mul_one,Gauss.cost,pow_sub₀ _ (hc.nonzero 0) hi] at h
    rw [Gauss.cost,inv_pow]
    change _ * (aeval (row χ 0 0) _ * _) ∈ V
    rw [mul_comm (aeval (row χ 0 0) _),←mul_assoc,mul_assoc (_ * _) (α 0^_)]
    exact h
  have hh : degreeOf 1 F ≤ planeX F := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (dims_plane hw e he).1
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (((unpack_degree 1 F).trans hh).trans_lt (lt_of_not_ge hi)),map_zero,zero_mul,mul_zero]
  exact V.zero_mem
theorem Dims.atRoot (h : Dims Q d w a b) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    Gauss.cost α a b d * q^w * τ (residue F Q) ∈ V := by
  rw [residue_eval χ τ ht]
  exact h.scale hc hq.scale hq.slot
theorem Dims.scale_vertical (h : Dims Q d w a b) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    Within V (C (Gauss.cost α a b d * q^w) *
      shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)) := by
  intro i
  rw [Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
  by_cases he : (unpack 2 Q).coeff i = 0
  · rw [he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
  obtain ⟨e,he'⟩ := MvPolynomial.support_nonempty.mpr he
  obtain ⟨g,hg,hgi,_⟩ := unpack_support he'
  obtain ⟨h₀,h₁,_⟩ := h g hg
  rw [mul_comm (τ.toRingHom _),←mul_assoc,
    rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
  exact (h.unpackW (i:=i)).atRoot hc ht hq
end Iris71.Geo.Radial
end
end

/- IrisRadialTrim -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open Polynomial (C)
open scoped Classical
variable {F Q D N : R} {d w A B x y a b j r : ℕ}
variable {L : Type} [Field L]
theorem scale_shift {α : Fin 3 → L} {q z u : L}
    (hx : 0 < x) (hy : 0 < y) (a b : ℕ) :
    (Gauss.cost α a b (x-1)*q^(y-1)*z) * ((α 0*q^2)*u) =
    Gauss.cost α a b x*q^(y+1)*(z*u) := by
  have h₀ : α 0^x = α 0^(x-1)*α 0 := by rw [←pow_succ,Nat.sub_add_cancel hx]
  have h₁ : q^(y+1) = q^(y-1)*q^2 := by rw [←pow_add,show y-1+2=y+1 by omega]
  rw [Gauss.cost,Gauss.cost,h₀,h₁]
  ring
theorem scale_balance (α : Fin 3 → L) (q z u : L) (A B d w a b x y r : ℕ) :
    (Gauss.cost α a b x*q^y*z)^r * (Gauss.cost α A B d*q^w*u) =
    Gauss.cost α (A+a*r) (B+b*r) (d+x*r) * q^(w+y*r) * (z^r*u) := by
  simp only [Gauss.cost,pow_add,pow_mul,mul_pow]
  ring
structure Balance (F N D : R) (x y a b : ℕ) (G : Root F) : Prop where
  positive : 0 < y
  ordered : y ≤ x
  top : Dims N x (y+1) a b
  bottom : Dims D (x-1) (y-1) a b
  equation : residue F D * G = -residue F N
variable {G : Root F} {Q' : Polynomial (Root F)}
theorem Balance.cap (p : Balance F N D x y a b G) (h : Dims Q d w A B)
    (hf : vertical F Q = (Polynomial.X-C G)^j*Q') (hi : j ≤ d) (hj : 2*j ≤ w)
    (hn : Q'.natDegree ≤ j+r) :
    RootCap (plane F) (residue F D ^ r * Q'.eval G)
      (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r) := by
  intro L _ _ χ V α hc τ ht q hq
  have hb := p.bottom.atRoot hc ht hq
  have hb' : (Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
      ((α 0*q^2)*τ G) ∈ V := by
    rw [scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
      map_neg,mul_neg]
    exact neg_mem (p.top.atRoot hc ht hq)
  have he := h.scale_vertical hc ht hq
  rw [hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C] at he
  have hu := shrink_trim (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
    he (Polynomial.natDegree_map_le.trans hn) hb hb'
  rw [rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
    Polynomial.eval_map_apply,scale_balance] at hu
  rw [map_mul,map_pow]
  exact hu
end Iris71.Geo.Radial
end
end

/- IrisRadialNear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Koala73.Geometry MvPolynomial
open scoped Classical
variable {σ k L : Type} [Field k] [Field L] [Algebra k L]
variable {V : ValuationSubring L} {a b c d t : L}
theorem Near.add (ha : Near V t a b) (hc : Near V t c d) : Near V t (a+c) (b+d) := by
  unfold Near
  rw [add_sub_add_comm]
  exact Multiple.sum ha hc
theorem Near.mul (ha : Near V t a b) (hc : Near V t c d) (hb : b ∈ V) (h : c ∈ V) :
    Near V t (a*c) (b*d) := by
  unfold Near
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  exact (Multiple.right ha h).sum (Multiple.left hc hb)
theorem live_base (h : ∀ c : k, algebraMap k L c ∈ V) {x : k} (hx : x ≠ 0) :
    Live V (algebraMap k L x) := by
  intro he
  rcases V.mem_nonunits_iff_or.mp he with he|he
  · exact hx ((map_eq_zero_iff _ (algebraMap k L).injective).mp he)
  exact he (by rw [←map_inv₀];exact h _)
structure Approx (V : ValuationSubring L) (t : L) (x : σ → L) (z : σ → k) : Prop where
  base : ∀ c : k, algebraMap k L c ∈ V
  positive : t ∈ V.nonunits
  near : ∀ i, Near V t (x i) (algebraMap k L (z i))
variable {x : σ → L} {z : σ → k} {F : MvPolynomial σ k} {n : ℕ}
theorem Approx.eval (h : Approx V t x z) (F : MvPolynomial σ k) :
    Near V t (aeval x F) (algebraMap k L (aeval z F)) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C,Algebra.algebraMap_self_apply,Near,sub_self]
    exact Multiple.zero _ _
  | add f g hf hg => rw [map_add,map_add,map_add];exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X]
    exact hf.mul (h.near i) (h.base _) ((h.near i).bound h.positive (h.base _))
theorem Approx.live (h : Approx V t x z) (hf : aeval z F ≠ 0) : Live V (aeval x F) :=
  (h.eval F).live h.positive (live_base h.base hf)
theorem Approx.low (h : Approx V t x z) (hf : aeval z F = 0) : Multiple V t (aeval x F) := by
  have h' := h.eval F
  rwa [Near,hf,map_zero,sub_zero] at h'
theorem Approx.order (h : Approx V t x z) (hf : F ∈ thick z n) :
    Multiple V (t^n) (aeval x F) := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero]
    exact ⟨_,(h.eval F).bound h.positive (h.base _),(one_mul _).symm⟩
  | succ n ih =>
    rw [thick_eq_pow,pow_succ,←thick_eq_pow] at hf
    rw [pow_succ]
    refine Submodule.mul_induction_on (C:=fun f => Multiple V (t^n*t) (aeval x f)) hf
      (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul];exact (ih ha).times (h.low (thick_one.mp hb))
    rw [map_add];exact ha.sum hb
end Iris71.Gauss
end
end

/- IrisRadialBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss MvPolynomial
open scoped Classical
variable {F Q : R} {z : Fin 5 → Ω}
theorem plane_deriv (F : R) : plane (pderiv 1 F) = (plane F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C,map_zero]
    change 0 = (plane (algebraMap Ω R c)).derivative
    rw [plane.commutes]
    exact Polynomial.derivative_C.symm
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
      map_mul,Polynomial.derivative_mul]
    have hh : plane (pderiv 1 (MvPolynomial.X i)) = (plane (MvPolynomial.X i)).derivative := by
      fin_cases i <;> simp [pderiv_X,plane_X]
    rw [hh];ring
theorem deriv_free (hw : degreeOf 2 F = 0) (i : Fin 5) : degreeOf 2 (pderiv i F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro e he
  have h := degreeOf_le_iff.mp hw.le _ (support_partial he)
  simp only [Finsupp.add_apply] at h
  omega
def basePoint (z : Fin 5 → Ω) : Fin 3 → Ω := ![z 0,z 3,z 4]
variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L}
variable {V : ValuationSubring L} {t u w w' : L}
theorem row_free (χ : Scalar →ₐ[Ω] L) (u w w' : L) (hw : degreeOf 2 F = 0) :
    aeval (row χ u w) F = aeval (row χ u w') F := by
  let f := aeval (R:=Ω) (row χ u w)
  let g := aeval (R:=Ω) (row χ u w')
  apply MvPolynomial.hom_congr_vars (f₁:=f.toRingHom) (f₂:=g.toRingHom) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (f.commutes c).trans (g.commutes c).symm
  intro i hi _
  change aeval (R:=Ω) (row χ u w) (MvPolynomial.X i) =
    aeval (R:=Ω) (row χ u w') (MvPolynomial.X i)
  rw [aeval_X,aeval_X]
  fin_cases i <;> first | rfl | exact (mem_vars_iff_degreeOf_ne_zero.mp hi hw).elim
theorem approx_row (h : Chart χ V t (basePoint z))
    (hu : Near V t u (algebraMap Ω L (z 1))) (hw : Near V t w (algebraMap Ω L (z 2))) :
    Approx V t (row χ u w) z := by
  refine ⟨h.base,h.positive,?_⟩
  intro i
  fin_cases i
  · exact h.near 0
  · exact hu
  · exact hw
  · exact h.near 1
  exact h.near 2
theorem plane_visit (hw : degreeOf 2 F = 0) (hz : aeval z F = 0)
    (hd : aeval z (pderiv 1 F) ≠ 0) (h : Chart χ V t (basePoint z)) :
    Multiple V t ((Polynomial.map χ.toRingHom (plane F)).eval (algebraMap Ω L (z 1))) ∧
    Live V ((Polynomial.map χ.toRingHom (plane F)).derivative.eval (algebraMap Ω L (z 1))) := by
  have hp := approx_row (u:=algebraMap Ω L (z 1)) (w:=algebraMap Ω L (z 2)) h
    (by rw [Near,sub_self];exact .zero _ _) (by rw [Near,sub_self];exact .zero _ _)
  rw [plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) hw,Polynomial.derivative_map,←plane_deriv,
    plane_eval,row_free _ _ _ (algebraMap Ω L (z 2)) (deriv_free hw 1)]
  exact ⟨hp.low hz,hp.live hd⟩
end Iris71.Geo.Radial
end
end

/- IrisRadialShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Classical Polynomial
variable {R S : Type} [CommRing R] [CommRing S] {D N : R}
variable {P : Polynomial R} {k : ℕ}
def shift (k : ℕ) (D N : R) (P : Polynomial R) :=
  ∑ i ∈ range (k+1), C (P.coeff i * D^(k-i)) * (Polynomial.X-C N)^i
theorem shift_comp (D N : R) (h : P.natDegree ≤ k) :
    (shift k D N P).comp (C D*Polynomial.X+C N) = C (D^k)*P := by
  rw [shift,Polynomial.sum_comp]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_pow,←C_pow,←mul_assoc,←C_mul,mul_assoc,←pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm (P.coeff i),
    map_mul,mul_assoc]
theorem shift_eval (D N u : R) (h : P.natDegree ≤ k) :
    (shift k D N P).eval (D*u+N) = D^k * P.eval u := by
  have hh := congrArg (Polynomial.eval u) (shift_comp D N h)
  rwa [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_mul,eval_C] at hh
theorem shift_map (f : R →+* S) (D N : R) (k : ℕ) (P : Polynomial R) :
    (shift k D N P).map f = shift k (f D) (f N) (P.map f) := by
  simp only [shift,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_X,coeff_map,_root_.map_mul,_root_.map_pow]
variable {K : Type} [Field K] {b u d : K} {f g : Polynomial K} {j : ℕ}
theorem shift_factor (hd : d ≠ 0) (hu : d*u = -b) (hf : f = (Polynomial.X-C u)^j*g)
    (hk : f.natDegree ≤ k) :
    shift k d b f =
      Polynomial.X^j * (C (d^k*d⁻¹^j)*g.comp (C d⁻¹*Polynomial.X + C u)) := by
  let t : Polynomial K := C d⁻¹*Polynomial.X + C u
  have ht : (C d*Polynomial.X+C b).comp t = Polynomial.X := by
    rw [add_comp,mul_comp,C_comp,X_comp,C_comp]
    unfold t
    rw [mul_add,←mul_assoc,←C_mul,mul_inv_cancel₀ hd,map_one,one_mul,←C_mul,
      hu,map_neg,add_assoc,neg_add_cancel,add_zero]
  have hs := congrArg (fun P : Polynomial K => P.comp t) (shift_comp d b hk)
  simp only [comp_assoc,ht,comp_X] at hs
  rw [hs,hf,mul_comp,C_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  unfold t
  rw [add_sub_cancel_right,mul_pow,←C_pow,map_mul]
  ring
end Iris71.Gauss
end
end

/- IrisRadialDerive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Finset
open scoped Classical
variable {k A L : Type} [CommRing k] [CommRing A] [CommRing L] [Algebra k A]
variable {δ : Derivation k A A} {F J a : A} {j i : ℕ} {φ : A →+* L}
def repeatD (δ : Derivation k A A) : ℕ → (A →ₗ[k] A)
  | 0 => LinearMap.id
  | j+1 => (repeatD δ j).comp δ.toLinearMap
theorem repeatD_succ (δ : Derivation k A A) (j : ℕ) (a : A) :
    repeatD δ (j+1) a = repeatD δ j (δ a) := by rfl
theorem repeatD_dvd (h : δ F = 0) (ha : F ∣ a) (j : ℕ) : F ∣ repeatD δ j a := by
  induction j generalizing a with
  | zero => exact ha
  | succ j ih =>
    rw [repeatD_succ]
    apply ih
    obtain ⟨b,rfl⟩ := ha
    rw [Derivation.leibniz,h,smul_eq_mul,smul_zero,add_zero]
    exact dvd_mul_right _ _
theorem repeatD_equal (δ : Derivation k A A) (h : φ J = 0) (a : A) (j : ℕ) :
    φ (repeatD δ j (a*J^j)) = φ a * (j.factorial : L) * (φ (δ J))^j := by
  induction j generalizing a with
  | zero => simp [repeatD]
  | succ j ih =>
    have e : δ (a*J^(j+1)) = (a*((j+1:ℕ):A)*δ J + J*δ a) * J^j := by
      rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,
        smul_eq_mul,smul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
    rw [repeatD_succ,e,ih,map_add,map_mul,map_mul,map_mul,map_natCast,h,zero_mul,
      add_zero,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
theorem repeatD_high (δ : Derivation k A A) (h : φ J = 0) (a : A) (hl : j < i) :
    φ (repeatD δ j (a*J^i)) = 0 := by
  rw [show a*J^i = a*J^(i-j)*J^j by rw [mul_assoc,←pow_add,Nat.sub_add_cancel hl.le],
    repeatD_equal δ h,map_mul,map_pow,h,zero_pow (by omega : i-j ≠ 0),mul_zero,zero_mul,zero_mul]
theorem repeatD_shift (h : φ J = 0) (hf : φ F = 0) (hd : δ F = 0)
    {P : Polynomial A} (hl : ∀ i < j, F ∣ P.coeff i) :
    φ (repeatD δ j (P.eval J)) = φ (P.coeff j) * (j.factorial : L) * (φ (δ J))^j := by
  rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < P.natDegree+j+1),
    map_sum,map_sum,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · exact repeatD_equal δ h _ _
  intro i _ hi
  rcases lt_or_gt_of_ne hi with hm|hm
  · have hh := map_dvd φ (repeatD_dvd hd (dvd_mul_of_dvd_left (hl i hm) (J^i)) j)
    rwa [hf,zero_dvd_iff] at hh
  exact repeatD_high δ h _ hm
end Iris71.Gauss
end
end

/- IrisRadialTangent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial
open scoped Classical
variable {D N F Q J : R} {k i j : ℕ}
theorem shift_lead {K : Type} [Field K] {b u d : K}
    {f g : Polynomial K} (hd : d ≠ 0) (hu : d*u = -b)
    (hf : f = (Polynomial.X-Polynomial.C u)^j*g)
    (hk : f.natDegree ≤ k) (hj : j ≤ k) :
    (∀ i < j, (shift k d b f).coeff i = 0) ∧
    (shift k d b f).coeff j = d^(k-j)*g.eval u := by
  rw [shift_factor hd hu hf hk]
  constructor
  · intro i hi
    rw [Polynomial.coeff_X_pow_mul',ite_eq_right hi.not_ge]
  rw [Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_zero,
    zero_add,Polynomial.eval_C,inv_pow,←pow_sub₀ _ hd hj]
def eraseW : R →+* R := (Polynomial.evalRingHom 0).comp (unpack 2).toRingHom
theorem eraseW_free (hw : degreeOf 2 F = 0) : eraseW F = F := by
  change (unpack 2 F).eval 0 = _
  rw [unpack_free hw,Polynomial.eval_C]
theorem erased (F : R) : degreeOf 2 (eraseW F) = 0 := by
  change degreeOf 2 ((unpack 2 F).eval 0) = 0
  rw [←Polynomial.coeff_zero_eq_eval_zero,unpack_clean]
theorem shift_free (hd : degreeOf 2 D = 0) (hn : degreeOf 2 N = 0)
    (k : ℕ) (Q : R) (i : ℕ) : degreeOf 2 ((shift k D N (unpack 2 Q)).coeff i) = 0 := by
  have hm : (unpack 2 Q).map eraseW = unpack 2 Q := by
    ext j
    rw [Polynomial.coeff_map,eraseW_free (unpack_clean ..)]
  have he := erased ((shift k D N (unpack 2 Q)).coeff i)
  rwa [←Polynomial.coeff_map,shift_map,hm,eraseW_free hd,eraseW_free hn] at he
def tangent (F : R) : Derivation Ω R R :=
  pderiv 3 F • pderiv 4 - pderiv 4 F • pderiv 3
theorem tangent_apply (F Q : R) :
    tangent F Q = pderiv 3 F*pderiv 4 Q - pderiv 4 F*pderiv 3 Q := by
  simp only [tangent,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
theorem tangent_self (F : R) : tangent F F = 0 := by rw [tangent_apply,mul_comm,sub_self]
def graphPoint (F : R) (u : Root F) : R →+* Root F :=
  (Polynomial.evalRingHom u).comp (vertical F)
theorem graph_free (u : Root F) (hw : degreeOf 2 Q = 0) : graphPoint F u Q = residue F Q := by
  change (vertical F Q).eval u = _
  rw [vertical_free _ hw,Polynomial.eval_C]
theorem graph_self (u : Root F) (hw : degreeOf 2 F = 0) : graphPoint F u F = 0 := by
  rw [graph_free _ hw]
  exact AdjoinRoot.mk_self
theorem graph_vanish {u : Root F} (hd : degreeOf 2 D = 0) (hn : degreeOf 2 N = 0)
    (hu : residue F D * u = -residue F N) (he : J = D*MvPolynomial.X 2+N) :
    graphPoint F u J = 0 := by
  have hw : graphPoint F u (MvPolynomial.X 2) = u := by
    change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval u = _
    rw [unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
  rw [he,map_add,map_mul,graph_free _ hd,graph_free _ hn,hw,hu,neg_add_cancel]
end Iris71.Geo.Radial
end
end

/- IrisRadialLeading -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial
open scoped Classical
variable {D N F Q J : R} {k i j : ℕ} {G : Root F} {Q' : Polynomial (Root F)}
structure Law (F J N D : R) (G : Root F) : Prop where
  prime : Prime F
  free : degreeOf 2 F = 0
  shift : J = D*MvPolynomial.X 2+N
  top_free : degreeOf 2 N = 0
  bottom_free : degreeOf 2 D = 0
  bottom_ne : residue F D ≠ 0
  balance : Balance F N D (planeX F) (planeY F) (planeA F) (planeB F) G
theorem Law.irred (p : Law F J N D G) : Irreducible (plane F) :=
  (plane_prime p.prime p.free p.balance.positive).irreducible
theorem Law.at_zero (p : Law F J N D G) : graphPoint F G J = 0 :=
  graph_vanish p.bottom_free p.top_free p.balance.equation p.shift
theorem Law.leading (p : Law F J N D G) (hk : degreeOf 2 Q ≤ k)
    (hf : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q') (hj : j ≤ k) :
    graphPoint F G (repeatD (tangent F) j (D^k*Q)) =
    residue F D^(k-j)*Q'.eval G*(j.factorial : Root F)*(graphPoint F G (tangent F J))^j := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  let P := Gauss.shift k D N (unpack 2 Q)
  have hn := (unpack_degree 2 Q).trans hk
  have hv : (vertical F Q).natDegree ≤ k := Polynomial.natDegree_map_le.trans hn
  have hh := shift_lead p.bottom_ne p.balance.equation hf hv hj
  have he (i : ℕ) : residue F (P.coeff i) =
      (Gauss.shift k (residue F D) (residue F N) (vertical F Q)).coeff i := by
    rw [←Polynomial.coeff_map]
    unfold P
    rw [shift_map];rfl
  have hl (i : ℕ) (hi : i < j) : F ∣ P.coeff i := by
    apply residue_dvd p.prime p.free p.balance.positive (shift_free p.bottom_free p.top_free ..)
    rw [he,hh.1 i hi]
  have hp : P.eval J = D^k*Q := by
    rw [p.shift,shift_eval _ _ _ hn,unpack_at]
  rw [←hp,repeatD_shift p.at_zero (graph_self _ p.free) (tangent_self F) hl,
    graph_free _ (shift_free p.bottom_free p.top_free ..),he,hh.2]
end Iris71.Geo.Radial
end
end

/- IrisRadialLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial
open scoped Classical
variable {D N F Q J : R} {G : Root F} {z : Fin 5 → Ω}
structure Regular (F J D : R) (z : Fin 5 → Ω) : Prop where
  first : aeval z F = 0
  second : aeval z J = 0
  active : aeval z D ≠ 0
  slope : aeval z (pderiv 1 F) ≠ 0
  det : aeval z (tangent F J) ≠ 0
variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L}
variable {V : ValuationSubring L} {t : L} {τ : Root F →ₐ[Ω] L}
theorem graph_X (G : Root F) : graphPoint F G (MvPolynomial.X 2) = G := by
  change ((unpack 2 (MvPolynomial.X 2)).map (residue F)).eval G = _
  rw [unpack,aeval_X,ite_eq_left rfl,Polynomial.map_X,Polynomial.eval_X]
theorem graph_eval (G : Root F) (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c) (Q : R) :
    τ (graphPoint F G Q) = aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) Q := by
  have he (f : R) (hw : degreeOf 2 f = 0) :
      τ (graphPoint F G f) = aeval (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) f := by
    rw [graph_free _ hw,residue_eval χ τ ht,row_free _ _ _ _ hw]
  induction Q using MvPolynomial.induction_on with
  | C c => exact he _ (degreeOf_C ..)
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    by_cases hi : i = 2
    · subst i; rw [graph_X,aeval_X];rfl
    rw [he _ (degreeOf_X_of_ne (Ne.symm hi))]
theorem Law.branch (p : Law F J N D G) (hz : Regular F J D z) (h : Chart χ V t (basePoint z))
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hn : Near V t (τ (AdjoinRoot.root (plane F))) (algebraMap Ω L (z 1))) :
    Approx V t (row χ (τ (AdjoinRoot.root (plane F))) (τ G)) z := by
  let u := τ (AdjoinRoot.root (plane F))
  let w := algebraMap Ω L (z 2)
  have h' : Approx V t (row χ u w) z := approx_row h hn
    (by rw [show w = algebraMap Ω L (z 2) from rfl,Near,sub_self];exact .zero _ _)
  have hj := h'.low hz.second
  have he : aeval (row χ u (τ G)) J = 0 := (graph_eval G ht J).symm.trans
    (by rw [p.at_zero,map_zero])
  rw [p.shift,map_add,map_mul,aeval_X] at hj he
  rw [row_free _ _ _ w p.bottom_free,row_free _ _ _ w p.top_free] at he
  change aeval (row χ u w) D * τ G + aeval (row χ u w) N = 0 at he
  change Multiple V t (aeval (row χ u w) D * w + aeval (row χ u w) N) at hj
  apply approx_row h hn
  apply (h'.live hz.active).cancel
  rw [mul_sub,eq_neg_of_add_eq_zero_left he,show -(aeval (row χ u w) N) -
    aeval (row χ u w) D*w = 0 - (aeval (row χ u w) D*w + aeval (row χ u w) N) by ring]
  exact (Multiple.zero _ _).minus hj
end Iris71.Geo.Radial
end
end

/- IrisRadialVisit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry
open scoped Classical
variable {D N F Q J : R} {G : Root F} {z : Fin 5 → Ω}
variable {Q' : Polynomial (Root F)} {j k m : ℕ}
theorem Law.visit (p : Law F J N D G) (hz : Regular F J D z)
    (hk : degreeOf 2 Q ≤ k) (hf : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q')
    (hj : j ≤ k) (hfact : (j.factorial : Ω) ≠ 0)
    (hw : repeatD (tangent F) j (D^k*Q) ∈ thick z m) (r : ℕ) :
    Visit (plane F) (residue F D ^ r * Q'.eval G) (basePoint z) (z 1) m := by
  intro L _ _ χ V t h
  obtain ⟨h₁,h₂⟩ := plane_visit p.free hz.first hz.slope h
  refine ⟨h₁,h₂,?_⟩
  intro τ ht hn
  have hb := p.branch hz h ht hn
  have hc := hb.order hw
  have hd := hb.live hz.active
  have hd' := (hb.eval D).bound hb.positive (hb.base _)
  have hj' := hb.live hz.det
  rw [←graph_eval G ht,p.leading hk hf hj,map_mul,map_mul,map_mul,map_pow,map_pow,
    map_natCast] at hc
  rw [←graph_eval G ht,graph_free _ p.bottom_free] at hd hd'
  rw [←graph_eval G ht] at hj'
  have hl : Live V (j.factorial : L) := by
    rw [←map_natCast (algebraMap Ω L)];exact live_base h.base hfact
  rw [map_mul,map_pow]
  apply Multiple.left _ (pow_mem hd' _)
  apply ((hd.pow (k-j)).mul (hl.mul (hj'.pow j))).cancel
  convert hc using 1
  ring
end Iris71.Geo.Radial
end
end

/- IrisRadialLoad -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
variable {D F Q J : R} {z : Fin 5 → Ω}
variable {i j k m u s n : ℕ}
local notation "ordW" => WOrd (loadWeights u s) z
theorem Regular.lowest (hz : Regular F J D z) (hf : F ≠ 0) (u s : ℕ) :
    Atlas71.Multi.lowest (loadWeights u s) (around z F) ≤ s := by
  by_contra! hh
  have h : WOrd (loadWeights u s) z F (s+1) := (WOrd.iff_lowest hf).mpr hh
  have he (a : Fin 5) (ha : loadWeights u s a = s) : aeval z (pderiv a F) = 0 :=
    (h.partial a).vanish (by rw [ha];omega)
  apply hz.det
  rw [tangent_apply,map_sub,map_mul,map_mul,he 3 rfl,he 4 rfl,zero_mul,zero_mul,sub_zero]
theorem Regular.remove (hz : Regular F J D z) (hf : F ≠ 0) (h : ordW (F*Q) n) :
    ordW Q (n-s) := by
  by_cases hq : Q = 0
  · subst Q;exact WOrd.zero _ _ _
  rw [WOrd.iff_lowest (mul_ne_zero hf hq),map_mul,
    Atlas71.Multi.lowest_mul _ ((map_ne_zero_iff _ (around_injective z)).mpr hf)
      ((map_ne_zero_iff _ (around_injective z)).mpr hq)] at h
  rw [WOrd.iff_lowest hq]
  have := hz.lowest hf u s
  omega
theorem Regular.remove_pow (hz : Regular F J D z) (hf : F ≠ 0) (h : ordW (F^i*Q) n) :
    ordW Q (n-s*i) := by
  induction i generalizing n with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ',mul_assoc] at h
    exact (ih (hz.remove hf h)).lower (by rw [Nat.mul_succ];omega)
theorem order_left (A : R) (h : ordW Q n) : ordW (A*Q) n :=
  (WOrd.mul (f:=A) (t:=0) (fun _ _ => Nat.zero_le _) h).lower (by omega)
theorem order_tangent (F : R) (h : ordW Q n) : ordW (tangent F Q) (n-s) := by
  rw [tangent_apply,sub_eq_add_neg,←neg_mul]
  exact (order_left _ (h.partial 4)).add (order_left _ (h.partial 3))
theorem order_repeat (F : R) (h : ordW Q n) (j : ℕ) :
    ordW (repeatD (tangent F) j Q) (n-s*j) := by
  induction j generalizing n Q with
  | zero => simpa [repeatD] using h
  | succ j ih =>
    rw [repeatD_succ]
    exact (ih (order_tangent F h)).lower (by rw [Nat.mul_succ];omega)
theorem load_degree (hu : s ≤ u) (d : Fin 5 →₀ ℕ) :
    Finsupp.weight (loadWeights u s) d ≤ u*Finsupp.degree d := by
  rw [weight_formula]
  have hh : Finsupp.degree d = headSize d + tailSize d := by
    simp [Finsupp.degree_eq_sum,Fin.sum_univ_five,headSize,tailSize,add_assoc]
  rw [hh,mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
theorem load_order (hu : s ≤ u) (h : ordW Q n) (hm : u*(m-1) < n) :
    Q ∈ thick z m := by
  rw [in_thick]
  intro d hd
  by_contra he
  have hl := (h d (mem_support_iff.mpr he)).trans (load_degree hu d)
  exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ (by omega)))
theorem Regular.order (hz : Regular F J D z) (hf : F ≠ 0) (hu : s ≤ u)
    (h : ordW (F^i*Q) n) (hm : s*(i+j)+u*(m-1) < n) (k : ℕ) :
    repeatD (tangent F) j (D^k*Q) ∈ thick z m := by
  apply load_order hu (order_repeat F (order_left _ (hz.remove_pow hf h)) j)
  rw [Nat.mul_add] at hm
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialSweep -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
variable {D N F Q J : R} {G : Root F}
variable {i j k m n s u A B d w : ℕ}
def amount (w j : ℕ) := w / 2 - 2*j
def limits (x y a b d w A B j : ℕ) :=
  widths x y a b (d-j+(x-1)*amount w j) (w-2*j+(y-1)*amount w j)
    (A+a*amount w j) (B+b*amount w j)
theorem factorial_ne (hj : j < p7000) : (j.factorial : Ω) ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (Flow.nat_ne (Nat.succ_pos _) hj) (ih (Nat.lt_of_succ_lt hj))
theorem normal_coeff {K : Type} [Field K] {f : Polynomial K} {v : K} (hn : f ≠ 0)
    (hk : f.natDegree ≤ k) (hj : f.rootMultiplicity v = j) :
    ∃ g : Polynomial K, f = (Polynomial.X - Polynomial.C v)^j*g ∧
      g.eval v ≠ 0 ∧ j+g.natDegree ≤ k := by
  subst j
  obtain ⟨g,hg,hn'⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn v
  refine ⟨g,hg,fun h => hn' (Polynomial.dvd_iff_isRoot.mpr h),?_⟩
  have he := hn
  rw [hg] at he
  conv at hk => lhs;rw [hg,Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
    Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  exact hk
theorem Law.sweep (p : Law F J N D G) (h : Dims Q d w A B) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ limits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv hk hj
  have hr := p.balance.cap h hq (by omega) (by omega)
    (show q.natDegree ≤ j + amount w j by unfold amount;omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial
end
end

/- IrisRadialCollapse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Flow
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
variable {p m : ℕ} {f : MvPolynomial (Fin 3) Ω} {z : Fin 5 → Ω}
def baseSlots : Fin 3 → Fin 5 := ![0,3,4]
theorem base_inj : Function.Injective baseSlots := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
def collapse (p : ℕ) : V₃ →ₐ[Ω] V₂ :=
  aeval ![MvPolynomial.X 1,MvPolynomial.X 0,MvPolynomial.X 0^p]
theorem collapse_commute (p : ℕ) (f : V₃) :
    rename scalarSlots (collapse p f) = put Ω p (rename baseSlots f) := by
  have he : (rename (R:=Ω) scalarSlots).comp (collapse p) =
      (put Ω p).comp (rename baseSlots) := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.comp_apply,collapse,aeval_X,rename_X,put_X]
    fin_cases i <;> simp [baseSlots,scalarSlots]
  exact DFunLike.congr_fun he f
theorem collapse_bounds (hf : f ≠ 0) (ha : degreeOf 1 f < p) :
    collapse p f ≠ 0 ∧ degreeOf 0 (collapse p f) ≤ degreeOf 1 f+p*degreeOf 2 f ∧
      degreeOf 1 (collapse p f) ≤ degreeOf 0 f := by
  have h₀ := degreeOf_rename_of_injective (p:=f) base_inj 0
  have h₁ := degreeOf_rename_of_injective (p:=f) base_inj 1
  have h₂ := degreeOf_rename_of_injective (p:=f) base_inj 2
  have hn := (map_ne_zero_iff _ (rename_injective _ base_inj)).mpr hf
  refine ⟨?_,?_,?_⟩
  · intro hh
    exact put_ne hn (h₁.trans_lt ha) ((collapse_commute p f).symm.trans (by rw [hh,map_zero]))
  · rw [←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₁,←h₂]
    exact put_height _ _
  rw [←degreeOf_rename_of_injective scalar_inj,collapse_commute,←h₀]
  exact put_degree (by decide : scalarSlots 1 < 3) _ _
theorem collapse_eval (h : z 4 = z 3^p) (f : V₃) :
    aeval ![z 3,z 0] (collapse p f) = aeval (basePoint z) f := by
  have he : (aeval (R:=Ω) ![z 3,z 0]).comp (collapse p) = aeval (basePoint z) := by
    ext i : 1
    rw [AlgHom.comp_apply,collapse,aeval_X,aeval_X]
    fin_cases i <;> simp [basePoint,h]
  exact DFunLike.congr_fun he f
theorem collapse_order (h : z 4 = z 3^p) (hf : f ∈ thick (basePoint z) m) :
    collapse p f ∈ thick ![z 3,z 0] m := by
  have h₁ : (thick (basePoint z) 1).map (collapse p) ≤ thick ![z 3,z 0] 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap,thick_one,collapse_eval h]
    exact thick_one.mp hg
  have h₂ : (thick (basePoint z) m).map (collapse p) ≤ thick ![z 3,z 0] m := by
    rw [thick_eq_pow,thick_eq_pow ![z 3,z 0],Ideal.map_pow]
    exact Ideal.pow_right_mono (n:=m) h₁
  exact h₂ (Ideal.mem_map_of_mem _ hf)
end Iris71.Geo.Radial
end
end

/- IrisGaussCompar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a u x y t : K} {g : Polynomial K} {m i : ℕ}
variable {ι : Type} {s : Finset ι} {p q : ι → K}
theorem Near.pow (h : Near V t u x) (hu : u ∈ V) (hx : x ∈ V) (i : ℕ) :
    Near V t (u^i) (x^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,Near,sub_self];exact .zero _ _
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (pow_mem hx _) hu
theorem Near.scale (h : Near V t u x) (ha : a ∈ V) : Near V t (a*u) (a*x) := by
  rw [Near,←mul_sub]
  exact Multiple.left h ha
theorem Near.total (h : ∀ i ∈ s, Near V t (p i) (q i)) :
    Near V t (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,Near,sub_self];exact .zero _ _
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Near.product (h : ∀ i ∈ s, Near V t (p i) (q i)) (hp : ∀ i ∈ s, p i ∈ V)
    (hq : ∀ i ∈ s, q i ∈ V) :
    Near V t (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,Near,sub_self];exact .zero _ _
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
      (fun j hj => hp j (mem_insert_of_mem hj)) (fun j hj => hq j (mem_insert_of_mem hj))
    exact (h i (mem_insert_self ..)).mul hh (hq i (mem_insert_self ..))
      (prod_mem fun j hj => hp j (mem_insert_of_mem hj))
theorem Normal.compare (h : Normal V u a) (hx : x ∈ V) (hg : Within V g)
    (hm : g.natDegree ≤ m) :
    Near V ((linear u a).eval x) (a^m*g.eval u) (a^m*g.eval x) := by
  have hn : Near V ((linear u a).eval x) (a*u) (a*x) := by
    refine ⟨-1,neg_mem V.one_mem,?_⟩
    rw [linear,eval_sub,eval_mul,eval_C,eval_X,eval_C];ring
  rw [eval_eq_sum_range (p:=g) u,eval_eq_sum_range (p:=g) x,mul_sum,mul_sum]
  apply Near.total
  intro i hi
  have hl : i ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hm
  have he (v : K) : a^m*(g.coeff i*v^i) = a^(m-i)*g.coeff i*(a*v)^i := by
    rw [mul_pow]
    conv_lhs => rw [←Nat.sub_add_cancel hl,pow_add]
    ring
  rw [he,he]
  exact (hn.pow h.slot (mul_mem h.scale hx) i).scale (mul_mem (pow_mem h.scale _) (hg i))
theorem Normal.congruent (h : Normal V u a) (hx : x ∈ V) (hg : Within V g)
    (hm : g.natDegree ≤ m) (he : Multiple V t (g.eval x)) :
    ∃ c ∈ V, Near V t (a^m*g.eval u) ((linear u a).eval x*c) := by
  obtain ⟨c,hc,hc'⟩ := h.compare hx hg hm
  refine ⟨c,hc,?_⟩
  rw [Near,←hc',sub_sub_cancel]
  exact he.left (pow_mem h.scale _)
end Iris71.Gauss
end
end

/- IrisGaussMeet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {b x t : K} {f g : Polynomial K} {m : ℕ}
variable {ι : Type} {s : Finset ι} {p : ι → K}
theorem norm_meet (hf : f = C b * ∏ i ∈ s, (Polynomial.X-C (p i)))
    (hw : Within V f) (hg : Within V g) (hd : g.natDegree ≤ m) (hm : 0 < m)
    (hx : x ∈ V) (he : Multiple V t (f.eval x)) (he' : Multiple V t (g.eval x)) :
    Multiple V t (b^m * (∏ i ∈ s, g.eval (p i))) := by
  choose q hq using fun i => normal_exists V (p i)
  have h : ∀ i ∈ s, Normal V (p i) (q i) := fun i _ => hq i
  choose c hc hn using fun i => (hq i).congruent hx hg hd he'
  have hp := Near.product (s:=s) (fun i _ => hn i)
    (fun i _ => (hq i).evaluate hg hd)
    (fun i _ => mul_mem ((Within.linear (hq i)).value hx) (hc i))
  let r := b / ∏ i ∈ s, q i
  have hr : r ∈ V := Normal.scalar h hf hw
  rw [normalized_total (H:=fun i => g.eval (p i)) h]
  have hl := hp.scale (pow_mem hr m)
  rw [Near,prod_mul_distrib (f:=fun i => (linear (p i) (q i)).eval x)] at hl
  rw [product_normal h hf,eval_mul,eval_prod,eval_C] at he
  have he₁ := (he.right (pow_mem hr (m-1))).right (prod_mem (fun i (_ : i ∈ s) => hc i))
  have e : r^m * ((∏ i ∈ s, (linear (p i) (q i)).eval x) * ∏ i ∈ s, c i) =
      (∏ i ∈ s, (linear (p i) (q i)).eval x) * r * r^(m-1) * ∏ i ∈ s, c i := by
    rw [show r^m = r^(m-1)*r by rw [←pow_succ,Nat.sub_add_cancel hm]]
    ring
  rw [e] at hl
  simpa only [r,sub_add_cancel] using hl.sum he₁
end Iris71.Gauss
end
end
end UnitSky095

section UnitSky096
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialMeet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Gauss
open scoped Classical
variable {F E : R} {z : Fin 5 → Ω} {m d a b : ℕ}
theorem meet_order (hf : F ≠ 0) (hw : degreeOf 2 F = 0) (he : degreeOf 2 E = 0)
    (hz : aeval z F = 0) (hz' : aeval z E = 0)
    (hm : 0 < m) (hE : planeY E ≤ m) (hy : 0 < planeY F) :
    Order (sweep (plane F) (residue F E) m) (basePoint z) 1 := by
  intro L _ _ _ χ V hc t ht hn
  have h : Chart χ V t (basePoint z) := ⟨hc,ht,hn⟩
  have hs : Scale χ V (1 : Fin 3 → L) := by
    refine ⟨hc,fun _ => one_ne_zero,fun _ => V.one_mem,?_⟩
    intro i
    rw [Pi.one_apply,one_mul]
    exact (h.near i).bound ht (hc _)
  let u := algebraMap Ω L (z 1)
  let w := algebraMap Ω L (z 2)
  have hp : Approx V t (row χ u w) z := approx_row h
    (by rw [show u = _ from rfl];exact (show Near V t u u by rw [Near,sub_self];exact .zero _ _))
    (show Near V t w w by rw [Near,sub_self];exact .zero _ _)
  have hw₀ (Q : R) (hq : degreeOf 2 Q = 0) : Within V ((plane Q).map χ.toRingHom) := by
    have hh := plane_cap hq L χ V 1 hs
    rwa [cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hh
  have hm₀ (Q : R) (hq : degreeOf 2 Q = 0) (hu : aeval z Q = 0) :
      Multiple V t (((plane Q).map χ.toRingHom).eval u) := by
    rw [plane_eval,row_free _ _ _ w hq];exact hp.low hu
  have hnz : plane F ≠ 0 := by
    intro he'
    rw [←plane_degree hw,he',Polynomial.natDegree_zero] at hy
    exact Nat.lt_irrefl 0 hy
  obtain ⟨τ,hτ,h₁,h₂⟩ := normOf_factor hnz χ
  have h₃ (i : Fin (plane F).natDegree) : τ i (residue F E) =
      ((plane E).map χ.toRingHom).eval (τ i (AdjoinRoot.root (plane F))) :=
    (residue_eval χ _ (hτ i) E).trans (plane_eval ..).symm
  rw [sweep,map_mul,map_pow,h₂,pow_one]
  simp only [h₃]
  exact norm_meet h₁ (hw₀ F hw) (hw₀ E he) (Polynomial.natDegree_map_le.trans
    ((plane_degree he).le.trans hE)) hm (hc _) (hm₀ F hw hz) (hm₀ E he hz')
theorem meet_polynomial (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hx : planeY F ≤ planeX F) (he : degreeOf 2 E = 0) (hn : ¬F ∣ E)
    (h : Dims E d m a b) (hm : 0 < m) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ widths (planeX F) (planeY F) (planeA F) (planeB F) d m a b l) ∧
      ∀ z, aeval z F = 0 → aeval z E = 0 → f ∈ thick (basePoint z) 1 := by
  have hi := (plane_prime hp hw hy).irreducible
  have hr : residue F E ≠ 0 := fun h => hn (residue_dvd hp hw hy he h)
  have hu : RootCap (plane F) (residue F E) a b d m :=
    fun _ _ _ _ _ _ hc _ ht _ hq => h.atRoot hc ht hq
  have hc := sweep_bound hi.ne_zero (plane_degree hw) hx (plane_cap hw) hu
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ hi hr)
  refine ⟨f,hf,hd,fun _ hz hz' => ho _ _ (meet_order hp.ne_zero hw he hz hz' hm ?_ hy)⟩
  exact degreeOf_le_iff.mpr fun e he => (Nat.le_add_right _ _).trans (h e he).2.1
end Iris71.Geo.Radial
end
end

/- IrisRadialDet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Flow Ruling
open scoped Classical
variable {P : Ideal R} {F g b : R} {H : Raw}
theorem tangent_swap (h : tangent b g ∈ P) : tangent g b ∈ P := by
  rw [tangent_apply] at h ⊢
  rw [mul_comm (pderiv 3 g),mul_comm (pderiv 4 g),←neg_sub]
  exact P.neg_mem h
theorem stable (p : InGraph P F H) (hg : g ∈ P) (hf : tangent b F ∈ P)
    (hj : tangent b (includeRaw (move H)) ∈ P) : tangent b g ∈ P := by
  obtain ⟨n,A,B,he⟩ := p.graph.eliminate hg
  have h₀ : tangent b (includeRaw H) ∈ P := by
    obtain ⟨c,_,hc⟩ := p.lift.proportional p.proportional
    rw [hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show tangent b (C c) = 0 by rw [tangent_apply,pderiv_C,pderiv_C,mul_zero,mul_zero,sub_zero],
      mul_zero,add_zero]
    exact P.mul_mem_left _ hf
  have hm : tangent b (g * includeRaw (Flow.slope H ^ n)) ∈ P := by
    rw [he,map_add,Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul]
    exact P.add_mem (P.add_mem (P.mul_mem_left _ hj) (P.mul_mem_right _ p.graph.law))
      (P.add_mem (P.mul_mem_left _ h₀) (P.mul_mem_right _ p.graph.main))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_pow] at hm
  have h₁ := (P.add_mem_iff_right (P.mul_mem_right _ hg)).mp hm
  exact (p.graph.prime.mem_or_mem h₁).resolve_left fun h =>
    p.graph.live (p.graph.prime.mem_of_pow_mem n h)
theorem axis_det (h : TwoLight P) (p : InGraph P F H) :
    tangent F (includeRaw (move H)) ∉ P := by
  intro he
  obtain ⟨g,hg,b,hb,hne⟩ := h
  apply hne
  rw [←tangent_apply]
  apply stable p hb
  · apply tangent_swap
    exact stable p hg (by rw [tangent_self];exact P.zero_mem) he
  apply tangent_swap
  exact stable p hg (tangent_swap he) (by rw [tangent_self];exact P.zero_mem)
end Iris71.Geo.Radial
end
end

/- IrisRadialLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Flow Ruling
open scoped Classical
variable {P : Ideal R} {F J N D : R} {H : Raw} {d : ℕ} {z : Fin 5 → Ω}
def topH (H : Raw) := includeRaw (drift H)
def botH (H : Raw) := includeRaw (Flow.slope H)
def jetH (H : Raw) := includeRaw (move H)
theorem graph_shift (H : Raw) : jetH H = botH H * MvPolynomial.X 2 + topH H := by
  rw [jetH,move,map_add,map_mul,show includeRaw (MvPolynomial.X 2) = MvPolynomial.X 2 from map_X ..,
    add_comm,mul_comm];rfl
theorem graph_bottom (p : InGraph P F H) (hw : degreeOf 2 F = 0) :
    Dims (botH H) (planeX F-1) (planeY F-1) (planeA F) (planeB F) := by
  have h := dims_raw (p.lift.fits hw).vertical
  intro e he
  rw [botH,Flow.slope,two_mul,map_add] at he
  exact h e ((Finset.mem_union.mp (support_add he)).elim id id)
theorem active_slope (p : InGraph P F H) (h : aeval z (botH H) ≠ 0) :
    aeval z (pderiv 1 F) ≠ 0 := by
  obtain ⟨c,_,hc⟩ := p.lift.proportional p.proportional
  have he : botH H = 2*pderiv 1 (includeRaw H) := by
    rw [botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
  intro hz
  apply h
  rw [he,hc,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,map_mul,hz,mul_zero,mul_zero]
theorem make_law (q : PlaneLaw P F d) (p : InGraph P F H) (hy : 0 < planeY F) :
    ∃ G, Law F (jetH H) (topH H) (botH H) G := by
  let _ : Fact (Irreducible (plane F)) := ⟨(plane_prime q.prime q.free hy).irreducible⟩
  have h := p.lift.fits q.free
  have ht : degreeOf 2 (topH H) = 0 := (raw_var ..).trans h.drift.free
  have hb : degreeOf 2 (botH H) = 0 := by
    rw [botH,Flow.slope,two_mul,map_add]
    exact freeW_add ((raw_var ..).trans h.vertical.free) ((raw_var ..).trans h.vertical.free)
  have hn : residue F (botH H) ≠ 0 := fun he => p.graph.live ((q.test _ hb).mpr
    (residue_dvd q.prime q.free hy hb he))
  refine ⟨-residue F (topH H) / residue F (botH H),
    q.prime,q.free,graph_shift H,ht,hb,hn,hy,q.xy,?_,graph_bottom p q.free,?_⟩
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := dims_raw h.drift e he
    exact ⟨h₁,h₂.trans (min_le_right ..),h₃⟩
  rw [mul_comm,div_mul_cancel₀ _ hn]
end Iris71.Geo.Radial
end
end

/- IrisRadialShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71.Multi
open scoped Classical
variable {D N J F Q : R} {x y a b d w c e : ℕ} {G : Root F}
theorem Dims.relax (h : Dims F x y a b) (hx : x ≤ d) (hy : y ≤ w)
    (ha : a ≤ c) (hb : b ≤ e) : Dims F d w c e := by
  intro m hm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h m hm
  exact ⟨h₁.trans hx,h₂.trans hy,h₃.trans ha,h₄.trans hb⟩
theorem Dims.sub (h : Dims F x y a b) (g : Dims Q x y a b) : Dims (F-Q) x y a b := by
  intro m hm
  exact (Finset.mem_union.mp (support_sub _ _ _ hm)).elim (h m) (g m)
theorem Dims.mul (h : Dims F x y a b) (g : Dims Q d w c e) :
    Dims (F*Q) (x+d) (y+w) (a+c) (b+e) := by
  intro m hm
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i hi
  obtain ⟨g₁,g₂,g₃,g₄⟩ := g j hj
  simp only [Finsupp.add_apply]
  omega
theorem Dims.partial (h : Dims F x y a b) (i : Fin 5) :
    Dims (pderiv i F) x y a b := by
  intro m hm
  have hh := h _ (support_partial hm)
  simp only [Finsupp.add_apply] at hh
  omega
theorem Dims.det (h : Dims F x y a b) (g : Dims Q d w c e) :
    Dims (tangent F Q) (x+d) (y+w) (a+c) (b+e) := by
  rw [tangent_apply]
  exact ((h.partial 3).mul (g.partial 4)).sub ((h.partial 4).mul (g.partial 3))
theorem Dims.first (h : Dims F x y a b) : degreeOf 3 F ≤ a :=
  degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1
theorem Dims.second (h : Dims F x y a b) : degreeOf 4 F ≤ b :=
  degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.2
theorem Law.seed (p : Law F J N D G) (h : tangent F J ≠ 0) :
    0 < planeA F ∧ 0 < planeB F := by
  have he (i : Fin 5) (hf : degreeOf i F = 0) (h₁ : degreeOf i D ≤ degreeOf i F)
      (h₂ : degreeOf i N ≤ degreeOf i F) (hi : i ≠ 2) :
      pderiv i F = 0 ∧ pderiv i J = 0 := by
    have hu (Q : R) (hQ : degreeOf i Q ≤ degreeOf i F) : pderiv i Q = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hl => mem_vars_iff_degreeOf_ne_zero.mp hl
        (Nat.eq_zero_of_le_zero (hQ.trans hf.le)))
    refine ⟨hu _ le_rfl,?_⟩
    rw [p.shift,map_add,pderiv_mul,hu _ h₁,hu _ h₂,pderiv_X_of_ne (Ne.symm hi),
      zero_mul,mul_zero,add_zero,add_zero]
  rw [tangent_apply] at h
  constructor
  · by_contra! hz
    obtain ⟨h₁,h₂⟩ := he 3 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.first
      p.balance.top.first (by decide)
    rw [h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
  by_contra! hz
  obtain ⟨h₁,h₂⟩ := he 4 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.second
    p.balance.top.second (by decide)
  rw [h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
def exceptionEq (F N D : R) := D*tangent F N - N*tangent F D
theorem Law.exception_dims (p : Law F J N D G) :
    Dims (exceptionEq F N D) (3*planeX F-1) (3*planeY F) (3*planeA F) (3*planeB F) := by
  have h := dims_plane p.free
  have hy := p.balance.positive
  have hx := p.balance.ordered
  exact ((p.balance.bottom.mul (h.det p.balance.top)).relax (by omega) (by omega)
    (by omega) (by omega)).sub ((p.balance.top.mul (h.det p.balance.bottom)).relax
      (by omega) (by omega) (by omega) (by omega))
end Iris71.Geo.Radial
end
end

/- IrisRadialBad -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Flow Ruling Koala73.Geometry
open scoped Classical
variable {P : Ideal R} {D N J F Q : R} {G : Root F} {H : Raw}
variable {z : Fin 5 → Ω} {d : ℕ}
theorem tangent_free (hw : degreeOf 2 F = 0) (hq : degreeOf 2 Q = 0) :
    degreeOf 2 (tangent F Q) = 0 := by
  rw [tangent_apply]
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
    (freeW_mul (deriv_free hw 3) (deriv_free hq 4)).le
    (freeW_mul (deriv_free hw 4) (deriv_free hq 3)).le))
theorem Law.exception_free (p : Law F J N D G) : degreeOf 2 (exceptionEq F N D) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
    (freeW_mul p.bottom_free (tangent_free p.free p.top_free)).le
    (freeW_mul p.top_free (tangent_free p.free p.bottom_free)).le))
theorem Law.exception_eq (p : Law F J N D G) :
    exceptionEq F N D = D*tangent F J - J*tangent F D := by
  have ht : tangent F (MvPolynomial.X 2) = 0 := by
    rw [tangent_apply,pderiv_X_of_ne (by decide : (2:Fin 5) ≠ 4),
      pderiv_X_of_ne (by decide : (2:Fin 5) ≠ 3),mul_zero,mul_zero,sub_zero]
  rw [p.shift,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,exceptionEq]
  ring
theorem exception_proper (q : PlaneLaw P F d) (p : InGraph P F H) (h : TwoLight P)
    (l : Law F (jetH H) (topH H) (botH H) G) :
    ¬F ∣ exceptionEq F (topH H) (botH H) := by
  intro hd
  have hm := (q.test _ l.exception_free).mpr hd
  rw [l.exception_eq] at hm
  have he := P.add_mem hm (P.mul_mem_right (tangent F (botH H)) (show jetH H ∈ P from p.graph.law))
  rw [sub_add_cancel] at he
  exact axis_det h p ((p.graph.prime.mem_or_mem he).resolve_left p.graph.live)
theorem exception_zero (p : InGraph P F H) (l : Law F (jetH H) (topH H) (botH H) G)
    (hf : aeval z F = 0) (hj : aeval z (jetH H) = 0)
    (hz : ¬Regular F (jetH H) (botH H) z) : aeval z (exceptionEq F (topH H) (botH H)) = 0 := by
  rw [l.exception_eq,map_sub,map_mul,map_mul,hj,zero_mul,sub_zero]
  by_contra he
  exact hz ⟨hf,hj,left_ne_zero_of_mul he,active_slope p (left_ne_zero_of_mul he),
    right_ne_zero_of_mul he⟩
def badDegree (x y : ℕ) := y*(3*x-1)+(x-y)*(3*y)
def badHeight (y a b : ℕ) := 6*y*(a+p7000*b)
theorem exception_bound (q : PlaneLaw P F d) (p : InGraph P F H) (h : TwoLight P)
    (l : Law F (jetH H) (topH H) (botH H) G)
    (ha : 6 * planeY F * planeA F < p7000) :
    ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧
      degreeOf 0 f ≤ badHeight (planeY F) (planeA F) (planeB F) ∧
      degreeOf 1 f ≤ badDegree (planeX F) (planeY F) ∧
      ∀ z : Fin 5 → Ω, z 4 = z 3 ^ p7000 → aeval z F = 0 → aeval z (jetH H) = 0 →
        ¬Regular F (jetH H) (botH H) z → f ∈ thick ![z 3,z 0] 1 := by
  obtain ⟨f,hf,hd,ho⟩ := meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
    l.exception_free (exception_proper q p h l) l.exception_dims
    (Nat.mul_pos (by decide) l.balance.positive)
  have h₁ : degreeOf 1 f ≤ 6 * planeY F * planeA F := (hd 1).trans_eq (by
    simp only [Gauss.widths,Matrix.cons_val_one,Matrix.cons_val_zero];ring)
  have h₂ : degreeOf 2 f ≤ 6 * planeY F * planeB F := (hd 2).trans_eq (by
    simp [Gauss.widths];ring)
  obtain ⟨hn,hh,hy⟩ := collapse_bounds hf (h₁.trans_lt ha)
  refine ⟨_,hn,hh.trans ?_,hy.trans (hd 0),?_⟩
  · exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by rw [badHeight];ring)
  intro z hz hx hj he
  exact collapse_order hz (ho z hx (exception_zero p l hx hj he))
end Iris71.Geo.Radial
end
end

/- AtlasOuter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K ι τ σ κ : Type} [Field K]
variable {A A' D : Submodule K (ι → K)} {B B' E : Submodule K (τ → K)}
variable {n m k j : ℕ}
def along (K : Type) [Field K] (p : σ → ι) : (ι → K) →ₐ[K] (σ → K) :=
  AlgHom.pi (fun z => Pi.evalAlgHom K _ (p z))
def rect (A : Submodule K (ι → K)) (B : Submodule K (τ → K)) : Submodule K (ι × τ → K) :=
  A.map (along K Prod.fst).toLinearMap * B.map (along K Prod.snd).toLinearMap
theorem rect_mono (ha : A ≤ A') (hb : B ≤ B') : rect A B ≤ rect A' B' :=
  mul_le_mul' (Submodule.map_mono ha) (Submodule.map_mono hb)
theorem independent [Fintype σ] [Fintype κ] {a : σ → ι → K} {b : κ → τ → K}
    (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    LinearIndependent K (fun i : σ × κ => fun x : ι × τ => a i.1 x.1 * b i.2 x.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g h u
  rw [Fintype.sum_prod_type] at h
  refine Fintype.linearIndependent_iff.mp hb (fun j => g (u.1,j)) ?_ u.2
  ext y
  have hh : ∑ i, (∑ j, g (i,j) * b j y) • a i = 0 := by
    ext x
    have hy := congrFun h (x,y)
    simpa only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hy
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
    Fintype.linearIndependent_iff.mp ha _ hh u.1
theorem rect_span (a : σ → ι → K) (b : κ → τ → K) :
    rect (Submodule.span K (Set.range a)) (Submodule.span K (Set.range b)) =
      Submodule.span K (Set.range (fun i : σ × κ => fun x : ι × τ => a i.1 x.1 * b i.2 x.2)) := by
  rw [rect,Submodule.map_span,Submodule.map_span,Submodule.span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
theorem own_basis (A : Submodule K (ι → K)) [Module.Finite K A] :
    ∃ a : Fin (finrank K A) → ι → K, LinearIndependent K a ∧ Submodule.span K (Set.range a) = A := by
  let b := finBasis K A
  refine ⟨A.subtype ∘ b,b.linearIndependent.map' _ A.ker_subtype,?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,A.range_subtype]
theorem rect_rank (A : Submodule K (ι → K)) (B : Submodule K (τ → K))
    [Module.Finite K A] [Module.Finite K B] : finrank K (rect A B) = finrank K A * finrank K B := by
  obtain ⟨a,ha,h⟩ := own_basis A
  obtain ⟨b,hb,h'⟩ := own_basis B
  have he := rect_span a b
  rw [h,h'] at he
  rw [he,finrank_span_eq_card (independent ha hb),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
instance finite_rect (A : Submodule K (ι → K)) (B : Submodule K (τ → K))
    [Module.Finite K A] [Module.Finite K B] : Module.Finite K (rect A B) := by
  unfold rect
  exact Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.mul Submodule.FG.of_finite)
theorem rect_slice {f : ι × τ → K} (h : f ∈ rect A B) (y : τ) :
    (fun x => f (x,y)) ∈ A := by
  apply Submodule.mul_induction_on (M:=A.map (along K (Prod.fst : ι × τ → ι)).toLinearMap)
    (N:=B.map (along K Prod.snd).toLinearMap) (C:=fun f => (fun x => f (x,y)) ∈ A) h
  · intro x hx z hz
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hz
    change (fun x => a x * b y) ∈ A
    simpa only [Pi.smul_def,smul_eq_mul,mul_comm] using A.smul_mem (b y) ha
  · intro x z hx hz; exact A.add_mem hx hz
theorem rect_disjoint (h : Disjoint A A') : Disjoint (rect A B) (rect A' B') := by
  rw [Submodule.disjoint_def]
  intro f hf hg
  ext ⟨x,y⟩
  exact congrFun (Submodule.disjoint_def.mp h _ (rect_slice hf y) (rect_slice hg y)) x
theorem rect_left (A A' : Submodule K (ι → K)) (B : Submodule K (τ → K)) :
    rect (A ⊔ A') B = rect A B ⊔ rect A' B := by rw [rect,Submodule.map_sup,Submodule.sup_mul];rfl
theorem part (h : A ≤ A') : ∃ U, Disjoint A U ∧ A' = A ⊔ U := by
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl A
  refine ⟨U ⊓ A',hU.disjoint.mono_right inf_le_left,?_⟩
  rw [←sup_inf_assoc_of_le U h,hU.sup_eq_top,top_inf_eq]
theorem corner {T : Submodule K (ι × τ → K)} (h : A ≤ A') (h₁ : rect A B ≤ T)
    (h₂ : T ≤ rect A B') :
    rect A' B ⊓ T = rect A B := by
  obtain ⟨U,hu,rfl⟩ := part h
  have hh := (rect_disjoint (B:=B') (B':=B) hu).mono_left h₂
  rw [rect_left,sup_inf_assoc_of_le _ h₁,inf_comm (rect U B),hh.eq_bot,sup_bot_eq]
theorem appended {T : Submodule K (ι × τ → K)}
    [Module.Finite K A] [Module.Finite K A'] [Module.Finite K B] [Module.Finite K T]
    (h : A ≤ A') (h₁ : rect A B ≤ T) (h₂ : T ≤ rect A B') :
    (finrank K ↥(rect A' B ⊔ T):ℤ) = (finrank K A' - (finrank K A:ℤ))*finrank K B + finrank K T := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rect A' B) T
  rw [corner h h₁ h₂,rect_rank,rect_rank] at he
  have hs := congrArg (fun x : ℕ => (x:ℤ)) he
  push_cast at hs
  rw [sub_mul]
  omega
end Atlas71.Multi.External
end
end

/- AtlasSplice71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K ι τ σ κ : Type} [Field K]
variable {A A' D : Submodule K (ι → K)} {B B' E : Submodule K (τ → K)}
variable {n m k j : ℕ}
abbrev Seq := ℕ → ℤ
def tail (g : Seq) : Seq := fun n => g (n+1)
def fuse (f g : Seq) : Seq
 | 0 => f 0 * g 0
 | n+1 => diff f n * g 0 + fuse f (tail g) n
theorem fuse_const (c : ℤ) (g : Seq) (n : ℕ) : fuse (fun _ => c) g n = c*g n := by
  induction n generalizing g with
  | zero => rw [fuse]
  | succ n ih => rw [fuse,ih];simp [diff,tail]
theorem fuse_sub_left (f g u : Seq) :
    fuse (fun i => f i-g i) u = fun i => fuse f u i - fuse g u i := by
  ext n
  induction n generalizing u with
  | zero => simp [fuse,sub_mul]
  | succ n ih => rw [fuse,fuse,fuse,ih];unfold diff;ring
theorem fuse_sub_right (f g u : Seq) :
    fuse u (fun i => f i-g i) = fun i => fuse u f i - fuse u g i := by
  ext n
  induction n generalizing f g with
  | zero => simp [fuse,mul_sub]
  | succ n ih =>
    rw [fuse,fuse,fuse,show tail (fun i => f i-g i) =
      fun i => tail f i-tail g i from rfl,ih];ring
theorem fuse_diff (f g : Seq) :
    diff (fuse f g) = fun n => fuse (diff f) g n + f 0*diff g n := by
  ext n
  induction n generalizing g with
  | zero =>
    simp only [diff,fuse,tail]
    ring
  | succ n ih =>
    have he : fuse f (tail g) (n+1)-fuse f (tail g) n =
        fuse (diff f) (tail g) n + f 0*diff g (n+1) := ih (tail g)
    change fuse f g (n+1+1) - fuse f g (n+1) = _
    have aux (t : Seq) (k : ℕ) : fuse t g (k+1) = diff t k * g 0 + fuse t (tail g) k := rfl
    rw [aux f,aux f,aux (diff f)]
    unfold diff at he ⊢
    linear_combination he
theorem diff_add (f g : Seq) (m : ℕ) (c : ℤ) :
    diff^[m] (fun i => f i+c*g i) = fun i => diff^[m] f i+c*diff^[m] g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply',ih]
    ext i
    unfold diff;ring
theorem diff_more {g : Seq} {c : ℤ} (hg : diff^[m] g = fun _ => c) (k : ℕ) :
    diff^[k+m] (diff g) = fun _ => 0 := by
  rw [←Function.iterate_succ_apply, ←Nat.add_succ, Function.iterate_add_apply,
    Function.iterate_succ_apply', hg]
  have hz : diff (fun _ => c) = (fun _ => 0) := by ext;simp [diff]
  simp only [hz]
  exact Function.iterate_fixed (show diff (fun _ => 0) = (fun _ => 0) from by ext;simp [diff]) _
theorem fuse_degree {f g : Seq} {a b : ℤ} (hf : diff^[n] f = fun _ => a)
    (hg : diff^[m] g = fun _ => b) :
    diff^[n+m] (fuse f g) = fun _ => a*b := by
  induction n generalizing f with
  | zero =>
    rw [Function.iterate_zero_apply] at hf
    rw [zero_add,hf,show fuse (fun _ => a) g = _ from funext (fuse_const a g)]
    have ht := diff_add (fun _ => 0) g m a
    rw [hg,Function.iterate_fixed (show diff (fun _ => 0) = (fun _ => 0)
      from by ext;simp [diff])] at ht
    simpa using ht
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hf
    rw [Nat.succ_add,Function.iterate_succ_apply,fuse_diff,diff_add,ih hf,diff_more hg]
    simp
end Atlas71.Multi.External
end
end

/- AtlasStair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K ι τ σ κ : Type} [Field K]
variable {A A' D : Submodule K (ι → K)} {B B' E : Submodule K (τ → K)}
variable {n m k j : ℕ}
variable {U : Submodule K (ι × τ → K)}
def left (τ : Type) (A : Submodule K (ι → K)) :=
  A.map (along K (Prod.fst : ι × τ → ι)).toLinearMap
def right (ι : Type) (B : Submodule K (τ → K)) :=
  B.map (along K (Prod.snd : ι × τ → τ)).toLinearMap
def stair (D : Submodule K (ι → K)) (E : Submodule K (τ → K))
    (A : Submodule K (ι → K)) (B : Submodule K (τ → K)) (n : ℕ) :=
  (left τ D ⊔ right ι E)^n * rect A B
theorem stair_right (D : Submodule K (ι → K)) (E : Submodule K (τ → K))
    (A : Submodule K (ι → K)) (B : Submodule K (τ → K)) (n : ℕ) :
    right ι E * stair D E A B n = stair D E A (E*B) n := by
  rw [stair,mul_left_comm,stair,rect,rect,right,Submodule.map_mul,mul_left_comm _ (A.map _)]
theorem stair_low (n : ℕ) :
    rect (D^n*A) B ≤ stair D E A B n := by
  rw [stair,rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
  exact mul_le_mul' (pow_le_pow_left' (show left τ D ≤ _ from le_sup_left) n) le_rfl
theorem stair_top (hD : Good D) (hE : Good E) (n : ℕ) :
    stair D E A B n ≤ rect (D^n*A) (E^n*B) := by
  rw [stair,rect,rect,Submodule.map_mul,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,
    mul_mul_mul_comm]
  have h₁ : (1:ι × τ → K) ∈ left τ D := ⟨1,hD.1,rfl⟩
  have h₂ : (1:ι × τ → K) ∈ right ι E := ⟨1,hE.1,rfl⟩
  rw [←mul_pow]
  refine mul_le_mul' (pow_le_pow_left' ?_ n) le_rfl
  refine sup_le (fun x hx => ?_) (fun x hx => ?_)
  · simpa [left,right] using Submodule.mul_mem_mul hx h₂
  · simpa [left,right] using Submodule.mul_mem_mul h₁ hx
theorem join_succ {R : Type} [CommRing R] [Algebra K R] (C F : Submodule K R) (n : ℕ) :
    (C ⊔ F)^(n+1) = C^(n+1) ⊔ F*(C ⊔ F)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_antisymm
    · rw [pow_succ',Submodule.sup_mul]
      apply sup_le _ le_sup_right
      rw [ih,Submodule.mul_sup,←pow_succ',mul_left_comm C F]
      exact sup_le_sup le_rfl (mul_le_mul' le_rfl (by
        rw [← ih,pow_succ']
        exact mul_le_mul' le_sup_left le_rfl))
    apply sup_le (pow_le_pow_left' le_sup_left _)
    rw [pow_succ' _ (n+1)]
    exact mul_le_mul' le_sup_right le_rfl
theorem stair_succ (n : ℕ) : stair D E A B (n+1) =
    rect (D^(n+1)*A) B ⊔ stair D E A (E*B) n := by
  rw [←stair_right,stair,join_succ,Submodule.sup_mul,mul_assoc (right ι E),stair]
  rw [rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
  rfl
theorem stair_good (hD : Good D) (hE : Good E) (ha : Good A) (hb : Good B) (n : ℕ) :
    Good (stair D E A B n) := by
  have := hD.2
  have := hE.2
  have := ha.2
  have := hb.2
  have hu : Good (left τ D ⊔ right ι E) :=
    ⟨Submodule.mem_sup_left ⟨1,hD.1,rfl⟩,by unfold left right; infer_instance⟩
  exact (hu.pow _).mul ⟨by
    simpa [rect,left,right] using Submodule.mul_mem_mul (show (1:ι × τ → K) ∈ left τ A from ⟨1,ha.1,rfl⟩)
      (show (1:ι × τ → K) ∈ right ι B from ⟨1,hb.1,rfl⟩),inferInstance⟩
def counts (D A : Submodule K (ι → K)) (n : ℕ) : ℤ := finrank K ↥(D^n*A)
theorem stair_rank (hD : Good D) (hE : Good E) (ha : Good A) (hb : Good B) (n : ℕ) :
    (finrank K (stair D E A B n) : ℤ) = fuse (counts D A) (counts E B) n := by
  induction n generalizing B with
  | zero =>
    have := ha.2
    have := hb.2
    rw [stair,fuse,counts,counts,pow_zero,pow_zero,pow_zero,one_mul,one_mul,one_mul,rect_rank,Nat.cast_mul]
  | succ n ih =>
    have h₁ : D^n*A ≤ D^(n+1)*A := by
      rw [pow_succ']
      exact mul_le_mul' (by simpa using mul_le_mul' (Submodule.one_le.mpr hD.1) (le_refl (D^n))) le_rfl
    have h₂ : rect (D^n*A) B ≤ stair D E A (E*B) n :=
      le_trans (rect_mono le_rfl (by simpa using mul_le_mul' (Submodule.one_le.mpr hE.1) (le_refl B))) (stair_low _)
    have hm : counts E (E*B) = tail (counts E B) := by
      ext i; rw [tail,counts,counts,pow_succ,mul_assoc]
    have := ((hD.pow n).mul ha).2
    have := ((hD.pow (n+1)).mul ha).2
    have := hb.2
    have := (stair_good hD hE ha (hE.mul hb) n).2
    rw [stair_succ,appended h₁ h₂ (stair_top hD hE n),ih (hE.mul hb),hm,fuse]
    have hz : counts E B 0 = finrank K B := by rw [counts,pow_zero,one_mul]
    rw [hz];rfl
end Atlas71.Multi.External
end
end

/- AtlasProductSet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
abbrev pts (P : Ideal L) := ↥(zeroLocus K P)
def actual (P : Ideal L) : L →ₐ[K] (pts P → K) :=
  AlgHom.pi (fun x => aeval x.val)
def paired (P : Ideal L) (Q : Ideal R) : Z →ₐ[K] (pts P × pts Q → K) :=
  AlgHom.pi (fun x => aeval (Sum.elim x.1.val x.2.val))
def outer (P : Ideal L) (Q : Ideal R) := RingHom.ker (paired P Q)
variable (K ι τ) in
def lmap : L →ₐ[K] Z := rename Sum.inl
variable (K ι τ) in
def rmap : R →ₐ[K] Z := rename Sum.inr
def west (τ : Type) (A : Submodule K L) := carry (lmap K ι τ) A
def east (ι : Type) (B : Submodule K R) := carry (rmap K ι τ) B
def both (D : Submodule K L) (E : Submodule K R) := west τ D ⊔ east ι E
def dual (A : Submodule K L) (B : Submodule K R) := west τ A * east ι B
theorem paired_west (P : Ideal L) (Q : Ideal R) (f : L) :
    paired P Q (lmap K ι τ f) = along K Prod.fst (actual P f) := by
  ext ⟨x,y⟩
  change aeval (Sum.elim x.val y.val) (rename Sum.inl f) = aeval x.val f
  rw [aeval_rename];rfl
theorem paired_east (P : Ideal L) (Q : Ideal R) (f : R) :
    paired P Q (rmap K ι τ f) = along K Prod.snd (actual Q f) := by
  ext ⟨x,y⟩
  change aeval (Sum.elim x.val y.val) (rename Sum.inr f) = aeval y.val f
  rw [aeval_rename];rfl
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem actual_ker (hp : P.IsPrime) : RingHom.ker (actual P) = P := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · intro h
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
    exact fun x hx => congrFun h ⟨x,hx⟩
  intro h
  ext x
  exact x.property f h
theorem vanish (hp : P.IsPrime) {f : L} :
    (∀ x : pts P, aeval x.val f = 0) ↔ f ∈ P := by
  conv => rhs; rw [←actual_ker hp]
  rw [RingHom.mem_ker]
  exact ⟨fun h => funext h,fun h x => congrFun h x⟩
theorem find (hp : P.IsPrime) {f : L} (hf : f ∉ P) :
    ∃ x : pts P, aeval x.val f ≠ 0 := not_forall.mp (mt (vanish hp).mp hf)
end Atlas71.Multi.External
end
end

/- AtlasOuterPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
theorem slice_west (x : ι → K) (f : Z) :
    ∃ g : R, ∀ y : τ → K, aeval y g = aeval (Sum.elim x y) f := by
  refine ⟨aeval (Sum.elim (C ∘ x) MvPolynomial.X) f,?_⟩
  intro y
  have he : (aeval y).comp (aeval (Sum.elim (C ∘ x) MvPolynomial.X)) = aeval (Sum.elim x y) := by
    ext i
    cases i <;> simp
  exact DFunLike.congr_fun he f
theorem slice_east (y : τ → K) (f : Z) :
    ∃ g : L, ∀ x : ι → K, aeval x g = aeval (Sum.elim x y) f := by
  refine ⟨aeval (Sum.elim MvPolynomial.X (C ∘ y)) f,?_⟩
  intro x
  have he : (aeval x).comp (aeval (Sum.elim MvPolynomial.X (C ∘ y))) = aeval (Sum.elim x y) := by
    ext i
    cases i <;> simp
  exact DFunLike.congr_fun he f
theorem outer_mem {f : Z} : f ∈ outer P Q ↔
    ∀ x : pts P, ∀ y : pts Q, aeval (Sum.elim x.val y.val) f = 0 := by
  rw [outer,RingHom.mem_ker]
  exact ⟨fun h x y => congrFun h (x,y),fun h => funext (fun x => h x.1 x.2)⟩
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem outer_prime (hp : P.IsPrime) (hq : Q.IsPrime) : (outer P Q).IsPrime := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := find hp hp.one_notMem
    obtain ⟨y,hy⟩ := find hq hq.one_notMem
    have ht : (1:Z) ∈ outer P Q := by rw [he];trivial
    exact one_ne_zero (by simpa only [map_one] using (outer_mem.mp ht x y))
  intro f g h
  rw [outer_mem] at h ⊢
  rw [outer_mem]
  by_contra! hh
  obtain ⟨⟨x,y,hf⟩,⟨x',y',hg⟩⟩ := hh
  obtain ⟨q,h₁⟩ := slice_west x.val f
  obtain ⟨r,h₂⟩ := slice_west x'.val g
  have hq₁ : q ∉ Q := fun ht => hf ((h₁ y.val).symm.trans (y.property _ ht))
  have hq₂ : r ∉ Q := fun ht => hg ((h₂ y'.val).symm.trans (y'.property _ ht))
  obtain ⟨z,hz⟩ := find hq (fun h : q*r ∈ Q => (hq.mem_or_mem h).elim hq₁ hq₂)
  rw [map_mul,h₁,h₂] at hz
  obtain ⟨a,ha⟩ := slice_east z.val f
  obtain ⟨b,hb⟩ := slice_east z.val g
  have ht : a*b ∈ P := by
    rw [←vanish hp]
    intro t
    rw [map_mul,ha,hb,←map_mul]
    exact h t z
  rcases hp.mem_or_mem ht with h|h
  · exact left_ne_zero_of_mul hz ((ha x.val).symm.trans (x.property _ h))
  · exact right_ne_zero_of_mul hz ((hb x'.val).symm.trans (x'.property _ h))
end Atlas71.Multi.External
end
end

/- AtlasOuterCol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
section
variable {M N : Type} [CommRing M] [CommRing N] [Algebra K M] [Algebra K N]
    {W : Submodule K M}
theorem valid_map (h : Good W) (φ : M →ₐ[K] N) : Good (W.map φ.toLinearMap) := by
  have := h.2
  exact ⟨⟨1,h.1,map_one φ⟩,inferInstance⟩
theorem col_map (h : Good W) (φ : M →ₐ[K] N) :
    col (RingHom.ker φ) W = finrank K (W.map φ.toLinearMap) := by
  have := h.2
  have he : LinearMap.ker φ.toLinearMap = (RingHom.ker φ).restrictScalars K := by ext; rfl
  have hi := image_rank W φ.toLinearMap
  rw [he] at hi
  rw [col_eq];omega
end
theorem west_good (τ : Type) (ha : Good A) : Good (west τ A) := valid_map ha _
theorem east_good (ι : Type) (hb : Good B) : Good (east ι B) := valid_map hb _
theorem dual_good (ha : Good A) (hb : Good B) : Good (dual A B) :=
  (west_good τ ha).mul (east_good ι hb)
theorem both_good (hD : Good D) (hE : Good E) : Good (both D E) := by
  have := (west_good τ hD).2
  have := (east_good ι hE).2
  exact ⟨Submodule.mem_sup_left (west_good τ hD).1,by unfold both;infer_instance⟩
theorem map_west (P : Ideal L) (Q : Ideal R) (A : Submodule K L) :
    (west τ A).map (paired P Q).toLinearMap =
      left (pts Q) (A.map (actual P).toLinearMap) := by
  rw [west,carry,left,←Submodule.map_comp,←Submodule.map_comp]
  exact congrArg (fun g => A.map g) (LinearMap.ext (paired_west P Q))
theorem map_east (P : Ideal L) (Q : Ideal R) (B : Submodule K R) :
    (east ι B).map (paired P Q).toLinearMap =
      right (pts P) (B.map (actual Q).toLinearMap) := by
  rw [east,carry,right,←Submodule.map_comp,←Submodule.map_comp]
  exact congrArg (fun g => B.map g) (LinearMap.ext (paired_east P Q))
def columns (P : Ideal L) (D A : Submodule K L) : Seq := fun i => col P (D^i*A)
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem actual_rank (hp : P.IsPrime) (hD : Good D) (ha : Good A) :
    columns P D A = counts (D.map (actual P).toLinearMap) (A.map (actual P).toLinearMap) := by
  ext i
  rw [columns,counts,← Submodule.map_pow,←Submodule.map_mul,
    ←col_map ((hD.pow i).mul ha), actual_ker hp]
theorem outer_rank (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (ha : Good A) (hb : Good B) :
    columns (outer P Q) (both D E) (dual A B) = fuse (columns P D A) (columns Q E B) := by
  ext i
  rw [actual_rank hp hD ha,actual_rank hq hE hb,←stair_rank
    (valid_map hD _) (valid_map hE _) (valid_map ha _) (valid_map hb _)]
  rw [columns,outer,col_map (((both_good hD hE).pow _).mul (dual_good ha hb)),
    Submodule.map_mul,Submodule.map_pow,both,dual,Submodule.map_mul,Submodule.map_sup,
    map_east,map_west,map_east,map_west]
  rfl
end Atlas71.Multi.External
end
end

/- AtlasOuterChanges71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
def changes (P : Ideal L) (D A : Submodule K L) (l : List (Submodule K L)) : Seq :=
  fun i => moves l (col P) (D^i*A)
def separate (l : List (Submodule K L)) (r : List (Submodule K R)) :=
  l.map (west τ) ++ r.map (east ι)
theorem changes_cons (P : Ideal L) (D A F : Submodule K L) (l : List (Submodule K L)) :
    changes P D A (F::l) = fun i => changes P D (A*F) l i - changes P D A l i := by
  ext i
  rw [changes,changes,changes,moves_cons,mul_assoc]
theorem changes_pow (P : Ideal L) (D A : Submodule K L) (l : List (Submodule K L)) (n t : ℕ) :
    diff^[n] (changes P D A l) t = changes P D A (List.replicate n D ++ l) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih,List.replicate_succ,List.cons_append]
    unfold changes
    rw [moves_cons,pow_succ,mul_right_comm _ D A]
theorem west_mul (τ : Type) (A D : Submodule K L) :
    west τ (A*D) = west τ A * west τ D := Submodule.map_mul _ _ _
theorem east_mul (ι : Type) (B E : Submodule K R) :
    east ι (B*E) = east ι B * east ι E := Submodule.map_mul _ _ _
theorem dual_west (A D : Submodule K L) (B : Submodule K R) :
    dual A B * west τ D = dual (A*D) B := by rw [dual,dual,west_mul,mul_right_comm]
theorem dual_east (A : Submodule K L) (B E : Submodule K R) :
    dual A B * east ι E = dual A (B*E) := by rw [dual,dual,east_mul,mul_assoc]
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem outer_changes (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (ha : Good A) (hb : Good B) (hl : ProperList l) (hr : ProperList r) :
    changes (outer P Q) (both D E) (dual A B) (separate l r) =
      fuse (changes P D A l) (changes Q E B r) := by
  induction l generalizing A with
  | nil =>
    induction r generalizing B with
    | nil => exact outer_rank hp hq hD hE ha hb
    | cons a r ih =>
      have hg := hr _ (List.mem_cons_self ..)
      rw [show separate ([] : List (Submodule K L)) (a::r) =
        east ι a :: separate ([] : List (Submodule K L)) r from rfl,changes_cons,dual_east,
        ih (hb.mul hg) hr.tail,ih hb hr.tail,changes_cons Q,fuse_sub_right]
  | cons a l ih =>
    have hg := hl _ (List.mem_cons_self ..)
    rw [show separate (a::l) r = west τ a :: separate l r from rfl,changes_cons,
      dual_west,ih (ha.mul hg) hl.tail,ih ha hl.tail,changes_cons P,fuse_sub_left]
end Atlas71.Multi.External
end
end

/- AtlasAxisTrace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
variable {U : α → Submodule K (MvPolynomial ι K)} {W : β → Submodule K (MvPolynomial τ K)}
def sets (D : Submodule K L) (l : List (Submodule K L)) := canon (D::l)
theorem sets_valid [Finite ι] (hD : Good D) (hl : ProperList l) : Valid (sets D l) :=
  canon_valid (hl.cons hD)
theorem sets_D (D : Submodule K L) (l : List (Submodule K L)) :
    ∃ i, sets D l i = D := canon_mem (List.mem_cons_self ..)
theorem sets_l {A : Submodule K L} (D : Submodule K L) (ha : A ∈ l) :
    ∃ i, sets D l i = A := canon_mem (List.mem_cons_of_mem D ha)
theorem axis_high [Finite ι] [Infinite K] (hD : Good D) (hl : ProperList l)
    (hd : dim P ≤ n + l.length) :
    ∃ t, ∀ j ≥ t, diff^[n] (changes P D (product (sets D l)^j) l) =
      fun _ => symbol P (List.replicate n D ++ l) := by
  let u := sets D l
  have hm : ∀ y ∈ List.replicate n D ++ l, ∃ i,u i = y := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · rw [(List.mem_replicate.mp h).2]
      exact sets_D _ _
    exact sets_l _ h
  obtain ⟨a,ha⟩ := (symbol_fixed (sets_valid hD hl) hm (I:=P) (by simpa)).uniform
  obtain ⟨k,hk⟩ := sets_D D l
  refine ⟨a,fun j hj => funext fun i => ?_⟩
  have hx := ha (i • unitAt k + fun _ => j) (by intro r;exact hj.trans (Nat.le_add_left ..))
  rw [changes_pow,changes]
  rw [piece_add,← product_pow] at hx
  have ht : piece u (i • unitAt k) = D^i := by
    rw [piece,prod_eq_single k]
    · simp [u,hk,unitAt]
    · intro r _ hr; simp [unitAt,hr]
    · simp
  change piece (sets D l) (i • unitAt k) = D^i at ht
  rwa [ht] at hx
def combine (U : α → Submodule K L) (W : β → Submodule K R) :=
  Sum.elim (west τ ∘ U) (east ι ∘ W)
theorem map_prod_aux {M N : Type} [CommRing M] [CommRing N] [Algebra K M] [Algebra K N]
    (φ : M →ₐ[K] N) (f : α → Submodule K M) (s : Finset α) :
    (∏ i ∈ s, f i).map φ.toLinearMap = ∏ i ∈ s, (f i).map φ.toLinearMap := by
  induction s using Finset.induction_on with
  | empty => simp [Submodule.map_one]
  | @insert i s hi ih => rw [prod_insert hi,Submodule.map_mul,prod_insert hi,ih]
theorem combine_prod (U : α → Submodule K L) (W : β → Submodule K R) :
    product (combine U W) = dual (product U) (product W) := by
  simp only [product,piece,pow_one,Fintype.prod_sum_type,combine,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,dual,west,east,carry,map_prod_aux]
def linked (D : Submodule K L) (E : Submodule K R)
    (l : List (Submodule K L)) (r : List (Submodule K R)) :=
  extend (combine (sets D l) (sets E r)) (both D E)
theorem linked_valid [Finite ι] [Finite τ] (hD : Good D) (hE : Good E)
    (hl : ProperList l) (hr : ProperList r) : Valid (linked D E l r) := by
  have hg : ∀ i, Good (linked D E l r i) := by
    rintro (_|(_|_))
    · exact both_good hD hE
    · exact west_good _ ((sets_valid hD hl).1 _)
    · exact east_good _ ((sets_valid hE hr).1 _)
  have hu := fun i => (hg i).1
  refine ⟨hg,ample_coords (product_unit hu) ?_⟩
  rintro (i|i)
  · apply product_le hu (some (.inl none))
    exact ⟨MvPolynomial.X i, show MvPolynomial.X i ∈ restrictTotalDegree ι K 1 from by simp [mem_restrictTotalDegree],
      rename_X _ _⟩
  · apply product_le hu (some (.inr none))
    exact ⟨MvPolynomial.X i, show MvPolynomial.X i ∈ restrictTotalDegree τ K 1 from by simp [mem_restrictTotalDegree],
      rename_X _ _⟩
theorem linked_mem (D : Submodule K L) (E : Submodule K R)
    (l : List (Submodule K L)) (r : List (Submodule K R)) (n : ℕ) :
    ∀ y ∈ List.replicate n (both D E) ++ separate l r, ∃ i, linked D E l r i = y := by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · exact ⟨none,(List.mem_replicate.mp h).2.symm⟩
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi⟩ := sets_l D ha
    exact ⟨some (.inl i),congrArg (west τ) hi⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi⟩ := sets_l E ha
  exact ⟨some (.inr i),congrArg (east ι) hi⟩
end Atlas71.Multi.External
end
end

/- AtlasOuterSymbol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
theorem linked_pow (D : Submodule K L) (E : Submodule K R)
    (l : List (Submodule K L)) (r : List (Submodule K R)) (n : ℕ) :
    product (linked D E l r)^n = (both D E)^n *
      dual (product (sets D l)^n) (product (sets E r)^n) := by
  have he : product (linked D E l r) =
      product (combine (sets D l) (sets E r)) * both D E := by
    rw [linked,product,piece_extend,pow_one]; rfl
  rw [he,combine_prod,mul_pow,mul_comm,dual,dual,mul_pow]
  simp only [west,east,carry,Submodule.map_pow]
variable [Finite ι] [Finite τ] [IsAlgClosed K] [Infinite K]
theorem outer_symbol (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (hl : ProperList l) (hr : ProperList r) (hP : dim P ≤ n + l.length)
    (hQ : dim Q ≤ m + r.length) (hd : dim (outer P Q) ≤ n+m+l.length+r.length) :
    symbol (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
      symbol P (List.replicate n D ++ l)*symbol Q (List.replicate m E ++ r) := by
  have ht : dim (outer P Q) ≤ (List.replicate (n+m) (both D E) ++ separate l r).length := by
    simpa only [separate,List.length_append,List.length_replicate,List.length_map,add_assoc] using hd
  obtain ⟨a,ha⟩ := (symbol_fixed (linked_valid hD hE hl hr)
    (linked_mem D E l r (n+m)) ht).uniform
  obtain ⟨b,hb⟩ := axis_high hD hl hP
  obtain ⟨c,hc⟩ := axis_high hE hr hQ
  let t := a+b+c
  have he := ha (fun _ => t) (fun _ => show a ≤ t from by unfold t;omega)
  rw [←product_pow,linked_pow] at he
  have hx := fuse_degree (hb t (by unfold t;omega)) (hc t (by unfold t;omega))
  rw [←outer_changes hp hq hD hE ((sets_valid hD hl).product_good.pow t)
    ((sets_valid hE hr).product_good.pow t) hl hr] at hx
  have hi := congrFun hx t
  rw [changes_pow,changes] at hi
  exact he.symm.trans hi
theorem outer_price (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (hl : ProperList l) (hr : ProperList r) (hP : dim P ≤ n + l.length)
    (hQ : dim Q ≤ m + r.length) (hd : dim (outer P Q) ≤ n+m+l.length+r.length) :
    mixed (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
      mixed P (List.replicate n D ++ l)*mixed Q (List.replicate m E ++ r) := by
  rw [mixed,outer_symbol hp hq hD hE hl hr hP hQ hd,Int.cast_mul];rfl
end Atlas71.Multi.External
end
end

/- AtlasOuterDim71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
variable [Finite ι] [Finite τ] [IsAlgClosed K] [Infinite K]
theorem price0 (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (hP : dim P ≤ n) (hQ : dim Q ≤ m) (hd : dim (outer P Q) ≤ n+m) :
    mixed (outer P Q) (List.replicate (n+m) (both D E)) =
      mixed P (List.replicate n D)*mixed Q (List.replicate m E) := by
  have hh := outer_price (l:=[]) (r:=[]) hp hq hD hE
    (by simp [ProperList]) (by simp [ProperList]) hP hQ hd
  simpa only [separate,List.map_nil,List.nil_append,List.append_nil] using hh
theorem outer_dim (hp : P.IsPrime) (hq : Q.IsPrime) :
    dim (outer P Q) = dim P + dim Q := by
  have ha := standard_good ι K
  have hb := standard_good τ K
  have hh := both_good ha hb
  let D := both (standard ι K) (standard τ K)
  have hm : Ample D := by
    apply ample_coords hh.1
    rintro (i|i)
    · exact Submodule.mem_sup_left ⟨MvPolynomial.X i,by simp [standard,mem_restrictTotalDegree],rename_X _ _⟩
    · exact Submodule.mem_sup_right ⟨MvPolynomial.X i,by simp [standard,mem_restrictTotalDegree],rename_X _ _⟩
  rcases lt_trichotomy (dim (outer P Q)) (dim P + dim Q) with hl|he|hl
  · have ht := price0 hp hq ha hb le_rfl le_rfl hl.le
    rw [mixed_drop (ProperList.replicate hh _) (by simpa using hl)] at ht
    exact ((mul_pos (deg_positive hp.ne_top ha (standard_ample _ _))
      (deg_positive hq.ne_top hb (standard_ample _ _))).ne ht).elim
  · exact he
  let a := dim (outer P Q) - dim Q
  have e : dim (outer P Q) = a + dim Q := by unfold a; omega
  have ht := deg_positive (outer_prime hp hq).ne_top hh hm
  rw [deg,e,price0 hp hq ha hb (by omega) le_rfl e.le,
    mixed_drop (ProperList.replicate ha _) (by simp;omega),zero_mul] at ht
  exact (lt_irrefl _ ht).elim
end Atlas71.Multi.External
end
end

/- AtlasJoinPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
section
variable {M : Type} [CommRing M] [Algebra K M]
  {U V W : Submodule K M}
theorem join_induct (h : ∀ i j : ℕ, i + j = n → U^i * V^j ≤ W) :
    (U ⊔ V)^n ≤ W := by
  induction n generalizing W with
  | zero => simpa using h 0 0 rfl
  | succ n ih =>
    rw [join_succ]
    refine sup_le (by simpa using h (n+1) 0 rfl) ?_
    have hq : ∀ i j : ℕ, i+j=n → U^i*V^j ≤
        ⨆ k ∈ range (n+1), U^k*V^(n-k) := by
      intro i j e
      rw [show j=n-i by omega]
      exact le_iSup₂_of_le i (mem_range.mpr (by omega)) le_rfl
    refine le_trans (mul_le_mul' (le_refl V) (ih hq)) ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun hi => ?_
    rw [mul_left_comm,← pow_succ']
    have := mem_range.mp hi
    exact h _ _ (by omega)
theorem join_double (hu : U^n ≤ W) (hv : V^n ≤ W) :
    (U ⊔ V)^(n+n) ≤ W*(U ⊔ V)^n := by
  apply join_induct
  intro i j h
  rcases le_total n i with he|he
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,mul_assoc]
    refine mul_le_mul' hu ?_
    rw [show n = k+j by omega]
    rw [pow_add]
    exact mul_le_mul' (pow_le_pow_left' le_sup_left _) (pow_le_pow_left' le_sup_right _)
  have hj : n ≤ j := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [mul_comm,pow_add,mul_assoc]
  refine mul_le_mul' hv ?_
  rw [show n = k+i by omega,pow_add]
  exact mul_le_mul' (pow_le_pow_left' le_sup_right _) (pow_le_pow_left' le_sup_left _)
theorem pow_into (hu : Good U) (hv : Good V) (hw : Good W) (h : U^n ≤ W) (h' : V^n ≤ W)
    (k : ℕ) : (U ⊔ V)^(k*n) ≤ W^(k+1) := by
  induction k with
  | zero => simpa using Submodule.one_le.mpr hw.1
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add,one_mul,pow_succ W,pow_one]
      apply join_induct
      intro i j hij
      exact mul_le_mul' ((power_inc hu.1 (show i ≤ n by omega)).trans h)
        ((power_inc hv.1 (show j ≤ n by omega)).trans h')
    | succ k =>
      rw [show (k+1+1)*n = n+n+k*n by ring,pow_add]
      refine le_trans (mul_le_mul' (join_double h h') le_rfl) ?_
      rw [mul_assoc,←pow_add,show n+k*n = (k+1)*n by ring,pow_succ' W]
      exact mul_le_mul' le_rfl ih
end
variable [Finite ι] [Infinite K]
theorem strip (hl : ProperList l) (hd : dim P ≤ l.length+1)
    (ha : Good A) (hb : Good D) (h : ∀ i : ℕ, A^(i*n) ≤ D^(i+1)) :
    n*mixed P (A::l) ≤ mixed P (D::l) := by
  by_contra! h₀
  obtain ⟨i,hi⟩ := exists_nat_gt (mixed P (D::l)/(n*mixed P (A::l)-mixed P (D::l)))
  rw [div_lt_iff₀ (sub_pos.mpr h₀)] at hi
  have ht := mixed_mono hl hd (ha.pow _) (hb.pow _) (h i)
  rw [mixed_pow hl hd ha,mixed_pow hl hd hb] at ht
  push_cast at ht
  linarith only [ht,hi]
theorem diff_price {x y : L} {U V : Submodule K L}
    (hl : ProperList l) (hd : dim P ≤ l.length+1)
    (ha : Good U) (hb : Good V) (hw : Good D) (hx : x ∈ U) (hy : y ∈ V)
    (h : U^n ≤ D) (h' : V^n ≤ D) :
    n*mixed P (varied K (x-y)::l) ≤ mixed P (D::l) := by
  have hg : varied K (x-y) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|hr)
    · exact Submodule.mem_sup_left ha.1
    rw [Set.mem_singleton_iff] at hr
    rw [hr];exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
  exact strip hl hd (varied_good _) hw fun k =>
    (pow_le_pow_left' hg _).trans (pow_into ha hb hw h h' k)
end Atlas71.Multi.External
end
end

/- AtlasThrough71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
theorem through (hp : P.IsPrime) (hd : dim P = n+1) (h : Divisor P f n S)
    (hx : x ∈ zeroLocus K P) (hz : aeval x f = 0) :
    ∃ J ∈ S, x ∈ zeroLocus K J := by
  have hh := h.germs _ _ (probe_order (thick_one.mpr hz))
  by_contra! hn
  have he : (S.map ((probe x).mass n)).sum = 0 := by
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp ht
    exact probe_away (hn J hj)
  rw [he,Nat.cast_one,one_mul] at hh
  exact not_le.mpr zero_lt_one ((probe_lower hp hd hx).trans hh)
structure Sliced (P : Ideal L) (n : ℕ) (l₀ : List L) (S : List (Ideal L)) : Prop where
  has : ∀ J ∈ S, J.IsPrime ∧ P ≤ J ∧ dim J = n ∧ ∀ f ∈ l₀, f ∈ J
  covers : ∀ x ∈ zeroLocus K P, (∀ f ∈ l₀, aeval x f = 0) →
    (∃ J ∈ S, x ∈ zeroLocus K J) ∨
    ∃ J : Ideal L, J.IsPrime ∧ P ≤ J ∧ n < dim J ∧ (∀ f ∈ l₀, f ∈ J) ∧ x ∈ zeroLocus K J
  bound : ∀ r : List (Submodule K L), ProperList r → r.length = n →
    (S.map (fun J => mixed J r)).sum ≤ mixed P (l₀.map (varied K) ++ r)
theorem proper_varied (l : List L) : ProperList (l.map (varied K)) := by
  intro D h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact varied_good _
theorem proper_append {l r : List (Submodule K L)} (hl : ProperList l) (hr : ProperList r) :
    ProperList (l++r) := fun _ h => (List.mem_append.mp h).elim (hl _) (hr _)
theorem flat_sum {T : Type} (S : List T) (f : T → List T) (g : T → ℚ) :
    ((S.flatMap f).map g).sum = (S.map (fun i => ((f i).map g).sum)).sum := by
  induction S with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]
end Atlas71.Multi.External
end
end
end UnitSky096

section UnitSky102
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- IrisVerticalSweep -/
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
variable {D N F Q J : R} {G : Root F}
variable {i j k m n s u A B d w : ℕ}
def verticalLimits (x y a b d w A B j τ : ℕ) :=
  widths x y a b (d-j+(x-1)*(τ-j)) (w-2*j+(y-1)*(τ-j))
    (A+a*(τ-j)) (B+b*(τ-j))
theorem Law.vertical_sweep (p : Law F J N D G) (h : Dims Q d w A B) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j (vertical F Q).natDegree l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv (le_refl _) hj
  have hr := p.balance.cap h hq (by omega) (by omega)
    (show q.natDegree ≤ j + ((vertical F Q).natDegree-j) by omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial
end
end

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisBook1080 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def book1080 : Book := ⟨685, fun i => ⟨
    Iris71.Certificate.entry 5 0x84210842108421084210841ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6314a5294a5294a5294a5294a5294aa5294a5294a5294a5294a4a5294a5294a5294a5294a5084210842108421084210839ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6294a42118c6318c6316b5ad6b5ad6b5294a5294a5294a4a5294a5294a5294a5294a529421084210842108421084210739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6314a52108420c6318c63739ce739ce6b5ad6b5ad6b18c6318c6318b5ad6b5ad6b5ad6a5294a5294a529494a5294a5294a5284210842108421084210841ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a529484210842108421084210842108421084210842108421084242108420f7bdef7b9ce739cd6b5ad6b5ac6318c6318c62d6b5ad6b5ad6a5294a5294a525294a5294a5294a108421084210841ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5210842108421084 i,
    Iris71.Certificate.entry 3 0x5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c92492492492492492492492492492492492492492492492492492492492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    Iris71.Certificate.entry 7 0x51a3468d1a254a952a54a81020408103468d1a3468d12a54a952a540810204081a3468d1a3468952a54a952a54081020408103468d1a3468d1a254a952a54a95020408102040d1a3468d1a254a952a540810204081a3468d1a344a952a54a95020408102068d1a3468d12a54a952a540810204081a3468d1a3468952a54a952a0408102040d1a3468d1a344a952a54a952a040810204081020408102068d1a34408102068d1a3468810204081a3468d1a3440810204081a3468d1a3468952a54a952a040810204081a3468d1a344a952a54a95020408102040d1a3468d1a344a952a54a952a040810204081a3468d1a3468952a54a952a5408102040810204081020408102040810204081a3468d10204081a3468d1a20408103468d1a34408102040d1a3468d1a20408102040d1a3468d1a20408102040d1a3468d1020408102040d1a3468d1a254a952a54a81020408103468d1a3468d12a54a952a54a81020408102068d1a3468d1a344a952a54a952a54081020408102068d1a3468d1a3468d1a344a952a54a952a54a952a540810204081020408102068d1a3468d1a3468d1a3468952a54a952a54a952a54a9502040810204081020408103468d102040d1a34408103468d102040d1a34688102040d1a3468d1020408103468d1a34408102040d1a3468d1020408103468d1a346881020408103468d1a346881020408103468d1a3468d1a3468d10204081020408102040d1a3468d1a3468d1a3468d1a3468810204081020408102040810204081a3468d1a3468d1a3468d1a3468d10204081020408102040810204081a3468d1a3440810204081 i,
    Iris71.Certificate.entry 14 0x2af8abe2af8abe2af8abe0050014005001400500140014005001400500140052af8abe2af8abe2af8abe2af8014005001400500140050005001400500140050014abe2af8abe2af8abe2af8abe00500140050014005001400500050014005001400500140052af8abe2af8abe2af8abe2af8abe00500140050014005001400500050014005001400500140052af8abe2af8abe2af8abe005001400500140050005001400500140050014abe2af8abe2af8abe2af8014005001400500140050005001400500140050014abe2af8abe2af8abe2af8014005001400500140050005001400500140050014abe2af8abe2af8abe2af8abe0050014005001400500140014005001400500140052af8abe2af8abe2af8abe2af80140050014005001400500140014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af801400500140050abe2af8abe2af8abe005001400500140050abe2af8abe2af8abe2af8014005001400500140050abe2af8abe2af8abe2af8abe0050014005001400500140014005001400500140050014abe2af8abe2af8abe2af80140050014005001400500050014005001400500140052af8abe2af8abe2af8abe2af80140050014005001400500140014005001400500140050014abe2af8abe2af8abe2af8abe00500140050014005001400500050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050abe2af8abe2af8abe005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af80140050014005001400500142af8abe2af8abe2af8abe0050014005001400500140014005001400500140052af8abe2af8abe2af8abe2af80140050014005001400500140014005001400500140050014abe2af8abe2af8abe2af8abe2af801400500140050014005001400500050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00500140050014005001400500140050014005001400500050014005001400500140050014005001400500140052af8abe2af801400500142af8abe2af801400500142af8abe2af801400500142af8abe2af8abe005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8014005001400500140050 i,
    Iris71.Certificate.entry 8 0x150c07040201150c07040201150c0704020118150c07040201180c07040201180c0704020120120c0704020120180c0704020120180c07040201251c120c0704020125150c0704020125150c0704020118100804020115090402011812080402011c150a0402011c180a0402011c150a04020120100804020120100804020120120904020125201008040201251008040201251008040201322010080402013220100804020132201008040201b838019f33011508030115080301200e060201200e06020125200c05020125200c0502012b2010080402012b1508040201322510080402013a180a0502013a180a0402013a2b12080402014332180a050201432b150a050201432b150a0502014d2b15090402014d32180a0502014d2b15090402015f2f01b680532b01af8a6d584227011908030119080301211b07030121070301271807030127180703012d1e0b0402012d1e0b040201502c13080301502c1308030150190b0301502c130804020159200e05020159200e05020159200e06020189431c0c05020189431c0c05020189431c0c0502019e772510080402019e772510080402019e772510080402019e673a20150e0a07050302019e894325150e0a07050302019e673a20150e0a07050302019e894d2b1c120c0806040302019e673a20150e0a0705040302019e593220150e0a0705040302011906011906011e06011e060127060127060133120501331205014b230d04014b230d0401501d0b0401501d0b04015c270b04015c270b040199561b08030199561b080301ab3d18070301ab3d18070301ab6e482d1e140d08040201ab6e482d1e140d080402019e674d3a2b2018120e0a0806040302019e89594332251c15100c090705040302019e89674d3a2b20150e0a0806040302019e775943322518100c090705040302019e67321506019e6732150601 i,
    Iris71.Certificate.entry 11 0x7d002802c03003003f400a00b00c00c00fd002802c03003003f400b81401601801801fa005c05806006007e801701601801801fa007c0880b00c00c00fd003e05c05806006007e801f02e02c03003003f401201b02202c03003003f401201401601801801fa00900a00b00c00c00fd002e03c03803003f400a008006007e801702201c01801fa006c0a009006007e801b02e02401801fa006c0a009006007e801f01e01c01801fa007c07807006007e801f02202001801fa00900f80f00e00c00fd004803c03803003f401200f00e00c00fd006207c07807006007e803103e03c03803003f401881f01e01c01801fa02dc1bfd013c0cbe801400e00be801400e00be801f01a01400fd003e03402801fa00900f80b008007e802403e02c02001fa00a80f80f00e00c00fd005405003803003f401882401e01c01801fa00e40b809008007e803902e02401801fa00e41501100e00c00fd00840c40b809008007e804205405004804003f402102a02802402001fa01301501401000c00fd00980c40b809008007e804c05405004003003f402f02efa02d43f852055f40570890d815c20826fa006003802fa006003802fa00800d006005f4010006005f401301700c00be802602e018017d005807405003003f401601d01400c00fd009e0ac09007005f402782b02401c017d009e06005002fa013c1581200e00c00fd00b007c06804003f402c01f01a01000fd00b007c06805003f404404203602c02001fa02202101b01601000fd01101080d80b008007e809d0ec09007807006007e809d0ec09007807006007e809d0ec09007807006007e809d0cc0e40f81401a02403004004007e809d1101081201401a02403004004007e809d0cc0e40f81401a02403004004007e809d1101301501b02202c0380500600800fd013a1981c81f0280340480600800c01001fa02742c03103e0500680900c01001802003f400c005fa006002fd003a017e801d00bf4013005fa009802fd0064044027d0064044027d009408806003fa01281100c007f402781c01400fe804f03802801fd00b609805003fa016c1300a007f404c05503401c017d01301540d007005f405503c02e018017d01540f00b806005f405506d08e0b00e81301801c01801fa02a8368470580740980c00e00c00fd013a1982603905407c0b81101a0240380500600800fd013a2202c0420620900d81401e02c0400600800c01001fa0274440660980e41501f0280340480700a00c01001fa02743b0580840c41201701e02c0400600800c01001fa027433031028017e809d0cc0c40a005 i,
    Iris71.Certificate.entry 35 0x5d8139b0047c9071a483b57ec28ffe9a8eca035d0b7b3eaa4bfb77604e6c01123117ba201a2d6244031931a48207f902cfaa92fcddd8139b0043cd3e4427fa585fe100d6e22d9fd7153de3eaa4bf377604e6c014ef76abf1fb9e672d3ca05515c7be17f0dcf6e97df11da3c8c07bb02736007ce0ea35cf462fce39e77bcb1e3c710648a768f233a6ec09cd801f525f53b3ccfe055e7a2fce824f5aca6d79da3c8ce8bb02736008853bbf14e8d385729cf3737a4389fbac6e74bc06ee4e3f6f06cdd8139b004808ed7d6757945e70e29add979c90ee9fc389fbc7c86fc9ae716ec09cd80235e87ec639a50edba711e50200e4449f559ccc9d2f137e4d738b7604e6c012a680e4f9f3a0ddfe37326fd926c960ed7cdc509ca41b2eb3b2734821ce8b7604e6c00ea8012bd9a914fd053654e894e6a454e550daad0c1a9a410e72abb027360073aa9416cd4519acc9b09af9e135146df7c6c89d856cd20873955d8139b004efeec49c80ed4486500ac5bc99fb84d9ab3e82394777604e6c0102ffc588a072882cf3f709b2de7d04727feec09cd802856062a33f613f82a7ece79eb8fd6df3e09f411c9ffbb0273600a1dadb1b0f29249cf1df9c12e23bf386d86763efe012ec09cd80282a3670b3da0a9cb677e704ab8efce1b471d8fbf7d0bb027360095428fe24efe191e91df05c7dd3be0bddf8763efdf3eec09cd801f084964b39545c95c70ecdf6bce1d9c8fd9bde62418bb027360070ecc01d8e1d9a5959cf83bbc138767239c6f7988fb2ec09cd801cd83c48d3865f75a473cc40534e197fd6b1bde623ecbb0273600943124074d60cdd431ac60893f35c52a16669f2bbbd4d16828615d8139b003659e2b6c69f2adb54d3e56e9e9a7caeed1345a0a13d7604e6c00da3f9aa91a759cd3734eb3de986c48f1d5cd168284f5d8139b0046cdd0cfe65d42978ccbb6b731996b0f4d5317c495ca61ee9f44eec09cd802366e866231914b00462f88342cc80e26eb98ddc25e030f74f9ed7604e6c011b37433118dacf41e31707ae8c63d39e638c61e79d5987ba7cf6bb0273600ea0c6b10c8caf56ff5d8139b0065098ed3240e8367b2ec09cd801fa3a3f314017628227e67cd656ec09cd801fea5c7e33fb3af1167ef3c92beec09cd801f689c16a3ce81ac1c7794765c4ebddb0f65d8139b003d029bcf8786998438eede384d9d7bb61c3bb0273600aa6f8194ce4ff00f29c2691e77384d273726f2963c0eec09cd80283e2700339d6651c873bff72b4e57db9db9bca58ff4bb0273600937606434d737164d9ab22299c34d01169069a026b80d6ca184add8139b00391c3590c6c666594cd34045949a6809ac13431f788b7604e6c0146f2d8759ae65f73a35254ab806c4e85978d30846ef1a18fbc45bb027360073c592894ca6715af98a97daa9322d25a74619e7a2c6ec09cd801ce49fe8431fae77ca6421734d8c6dbbbe518679e897bb0273600a7c3c3e70cadb6d3418f426aa33220be61a638a9073cc33cf44b5d8139b00672b828465dd9df910ba230e8916eaf3f602e9afd17e5ad9052caec09cd801f05a5d022e050df085d2bb26f4b7579fa5177b316382fe511fb57604e6c00f82d2e81170dcca972ec09186a5b9922778bbfd781a980ee6a05bb027360071af3a36cab098bf915d8dd6d62b4b1168454b1ab888a82720985d8139b0053b49373c54b18238cae087b6b152c694fe2ba41df7e54139047aec09cd801c6bce8db2a51c676c561ba5d24ac5cae1c9528ea6002a09c823d7604e6c00f0717bbb8edd5376fbb0273600e77d9812944daae829a37f2fa11b2004f377604e6c01bd136b312bcddd8e245104168e6f73dd444a75670ba8c42b17b9bb02736007e3bf6f5cfc7815909f1909de1bb02736007e122c204fc2479679f1909dc8bb0273600b35c873c8ee83a1f31dd0783903acf594f57604e6c00fa4e8e369dc72fbda3acf594c97604e6c0122b55c441c11e9c9f3823dbffc6ed93e03eec09cd8022eb19ced3813979bc70274099cddb27bfd5d8139b0047e2372b6694d794bcd29b17149a5364a043409e50037604e6c011f88dca49a4c6b9473498df55e6931c6724d02793f75d8139b0054a082b1062534de6cc62c7fde9910d8ce030d947f9f7604e6c0152820abb988f0b5d2314bc07626459b019cc538e2e85d8139b003705d2ffa5b592e2d0bcaad789971d280d8bb02736007d3be344cb68d533516d1aee052da363f3e5b46c9facb511bf8fdd8139b00392349212548607010a8be19209517c560429e1b57737604e6c00e9b9fbaf954b1b53a2a2f86468545f157dca786d5d65d8139b003ab20c844547ff7accac85e77a951452afb29e1b57597604e6c00f1024b5093bb6702b27b4aedba4ff3b270c9ac9d9f5933f7d876bb0273600788125a849ac9689393ad81fba2811eb78c4dc7e84fc99fbec365d8139b003c4092d424d5b918bc9d2e70501356f27e226ade67764cfdf61b2ec09cd802fef1ab2d388f7c6a247f7e5ddc9086a28c1246680ae23356230446388156aec09cd802fef1ab2d387ce87b4473d3d85490c3e8d0923d145692335622f2463881546ec09cd802fef1ab2d3881f5336471ea82c491169cd6124a3090a23332882e463881546ec09cd8014226fd54212f502c62db906cc84cbb658588e44d5d2117abc1b4201c7b2a83b97ded48796e01880e6974b3a1cb065102ec09cd8019664564d25022d5e43139312084e6b4f5508dc70d7e11737b646204db1b083c1a4b2707b4452100e6974b2a1cb0650e6ec09cd8013e49ba09217af90a62e55238544df2a47b08dea37ba11903b6c020528669c3c415c1287b4fbfca0e6974b2a1cb0650e6ec09cd8015d52e08c231f1985a3066fa1e44d5b6c0508898a3cb0fddd812a1ce1812b0372da8b98705c03ff0d57d9f1a1af1f11483684b12f5d8139b0021eae6b80384ef4f0c53d3b9b288cab979f0f99b455e2019fb650396b5cc1070c051990d975540c1b8d896e4381850ab86945d9dfbb02736004fd0eabe465f412dd0a1aadebb117b3a5d21f666c674402d73f80732dfc770e09990201b4323b60374a343d0708aef580d34bc61f7604e6c00fbd2cf131f05005e3bb02736007dbfd725cf82802ee5d8139b003b779cb84754e8ba0eec09cd801db2952a43aa745cf97604e6c00e18b36f39ba245c02bb02736007001f1ee8dd122dfe5d8139b003696b967268faf7194cf87447add8139b003696b966668df5b33ccf874477dd8139b0038191f5a66200be030c4019e64983f8ba61bb027360070323eb4cc3d3a4a6987a789b5307f174b97604e6c00e99c61eb96c1a59152d835275e5a38b8f7eec09cd801d19c11132d7a2e57c5af468170b47171ed5d8139b0036004b90e540c73394a818fcf814dcd137bbb02736006c009721ca7fdad4814ffbaa3a29b9a26ef7604e6c0154200f751343fc87f27b8a06884d1256ef8995ba0d4dd8139b00550803dd44d070a7589db9f77813425bca22656e834b7604e6c00ef2455b9118602aac230c117f435e98a6546b8981245d8139b003bc5784d04613db7c08caf15c08d799206d22f42de637604e6c0093eba32e8d17d06d81351d921a1fc0045b439036e8a088d615090fdc86d8a1d1e4fd94395d5281057d3e669bb0273600491a167d4675f4b9689983f59e0fe0022da1c5b1379c445083c387ee436c50e8dff1221caf8d3a42be9f334dd8139b001a2a02f0228f8bd4b8442cb260877e79f550c9c36f3e175918cf82c175c7a05693b2390b2a8b26e13af9abf42732c74284d4df141093bae04c125e7bdd824b80cb25d8139b00181012f802ec5f23644a4437a007d1360700d8396b6a17b85547c2dd3a722056186e780b0ff1ec01428d482027599ef504ec882050991e83041327bd7d8236dd6ea0471f316ebb02736002abc4a03c59c6b176891f3654e0f33bcb701a8b0a9e82e159b2c85e6659c10c3e937cc187ff6a5431f38c20061d437930c91480c01776b90c8301d380f86260b5debb02736002640972c0506ab6b0884176e440dec410ca17e039b202f8b47e08604e56a30c21c2e8c18acab74432192d2006481136b0c406cb68193924a3030edef59065198e57bb02736002aa6575105616e51f0a86bc7940adfd78b4056fec872ec09cd800a9f378c8156bbfda62a1af1e4c2b7f5e2d015bfb21c i⟩⟩
end Iris71.Geo.Radial
end

/- AtlasVoteLater71 -/
section
set_option maxHeartbeats 54000000
set_option maxRecDepth 46000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
open Iris71.Dual.Data
def select1080 : ℕ → ℕ := Iris71.Certificate.entry 8 0x70734655553b706846555b3b7068465b5b3b706f6346555b3b70464655553b705b465b5b3b67684646445b5b6769464655553b674946435b5b3b62646346465b5b3b62474246465b3b623c4246435b3b70714655553b70465b553b7072465b5b3b6e6c4644553b6e6d4655553b6e6446435b3b67634644553b673c465b553b673c435b5b3b6249464655553b62464646553b624643435b3b5f49464655553b5f49424655553b5f494643465b3b165d3b16573b7044555570465b5b626346553b6246465b3b62664644553b624f465b5b3b6149464644555b613c4646553b5f4f46465b5b3b5e474644553b5e474655553b5e4f46465b5b3b5c573c4644553b5c4f464646555b5c4f4646435b5b56494646554d3b564f424646553b5649424646543b504f3b164b4a493b16403f3e3d3c3b67444d3b6743513b626b444d3b626a513b6265444d3b6249434c3b60494244553b604942435b3b564f42465555564f42465b5b563c425a58564f424343593b533c42444d3b534846464d3b53524246513b4e3d4646464d3b4e3d4246464d3b4e3d4246434c3b163f484646464541163f474646464441163f47464646434116393634321d1d1d18191717163a3735331d1d1d1919171716383634321d311d19191717162b2825221f1d1c1919181818162a2724211d1e1b1a1919191716292623201d1d1b191919191767443b67433b62443b62433b62463b62463b5f3c443b5f3c433b564942443b564942433b564742443b564742433b504942443b504942433b164a3b46443b164a3b46433b163c42423b3b163c42423b4116302e25221f1d1b171717162f2d2c23211d1b171717161412100e0c0a070707050504030201161513110f0d0b09080806050503030000807f7d7b797776767676767676767676807e7c7a787676767676767676767676858384828186858383828186
theorem outside1080 : Outside catalog1080 404 27 117 116 = true := by decide +kernel
theorem verified1080 : book1080.certified catalog1080 404 27 select1080 = true := by decide +kernel
end Iris71.Geo.Radial
end
end

/- AtlasVoteResult71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
variable {lo hi : ℕ}
theorem Book.voting {e : ℕ} {idx : ℕ → ℕ} (v : b.Valid lo hi) (hd : 0 < d)
    (hc : b.certified C n d idx = true) (ho : Outside C n d j e = true) :
    Voting C (↑n/d) lo hi := by
  intro P F H g s t Γ h N pk hl hh hs on₀ p ig light hy hx ha hk ha' hk' hn hN hn₀ quart tiny
  by_cases he : 19 ≤ planeX F+2*planeY F ∨ 6 ≤ planeY F
  · exact exterior_vote ho hd he p.xy hN hy ha hk
  have h₀ : firstColumn (planeY F) ≤ planeX F := by
    unfold firstColumn
    split
    · exact hx (by assumption)
    exact p.xy
  have ht : Site (planeX F) (planeY F) (planeA F) (planeB F) :=
    ⟨h₀,by omega,hy,by omega,ha,ha',hk,hk'⟩
  obtain ⟨i,hi,j,hj,hu,hv,hcls⟩ := Book.gather hc hd ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hu
  have hz := v i hi pk hl hh hs on₀ p ig light h₁ h₂ h₃ h₄ h₅ h₆ hn hN hn₀ quart tiny
  exact ⟨j,hj,hv.relax (by positivity) hcls (by rw [h₁,h₂]) h₃ h₅ hz (Or.inr (.inl (by rw [h₁,h₂])))⟩
theorem first_vote (v : book880.Valid 980 1514) : FirstVote := by
  unfold FirstVote
  rw [show E₁ = ((15803:ℕ):ℚ)/↑(1000:ℕ) by norm_num [E₁]]
  exact Book.voting v (by decide) verified880 outside880
theorem second_vote (v : book1080.Valid 1515 5433) : SecondVote := by
  unfold SecondVote
  rw [show E₂ = ((404:ℕ):ℚ)/↑(27:ℕ) by norm_num [E₂]]
  exact Book.voting v (by decide) verified1080 outside1080
end Iris71.Geo.Radial
end
end

/- IrisRadialSpace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
structure Tray where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
def tray (F : R) (A B : ℕ) : Tray :=
  ⟨planeX F,planeY F,planeA F,planeB F,A,B⟩
abbrev Vector5 := Fin 5 →₀ ℕ
def allowed (q : Tray) (i j : ℕ) (e : Vector5) : Prop :=
  e 0 + e 1 + e 2 + q.x*i + j ≤ 88021 ∧
  e 1 + 2*e 2 + q.y*i + 2*j ≤ 28892 ∧
  e 3 + q.a*i < q.a*q.A ∧ e 4 + q.b*i < q.b*q.B
def bin (q : Tray) (i j : ℕ) : System :=
  restrictSupport Ω {e | allowed q i j e}
variable {q : Tray} {e : Vector5}
theorem mem_bin : Q ∈ bin q i j ↔ ∀ e ∈ Q.support, allowed q i j e := by
  rw [bin,mem_restrictSupport_iff]
  exact ⟨fun h e he => h he,fun h _ he => h _ he⟩
instance bin_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (bin q i j) := by
  have := (box_good slots Ω 88021 28892 ![q.a*q.A,q.b*q.B]).2
  apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω 88021 28892 ![q.a*q.A,q.b*q.B])
  intro Q hQ
  rw [boxSpace,mem_restrictSupport_iff]
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hQ _ he
  refine ⟨show e 0 + e 1 + e 2 ≤ 88021 by omega,show e 1 + 2*e 2 ≤ 28892 by omega,?_⟩
  intro k;fin_cases k
  · exact (Nat.le_add_right (e 3) _).trans h₃.le
  exact (Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight (hn : Q ≠ 0) :
    Q ∈ bin q i j ↔ wt (jetF slots) Q + q.x*i + j ≤ 88021 ∧
      wt (idxF slots) Q + q.y*i + 2*j ≤ 28892 ∧
      degreeOf 3 Q + q.a*i < q.a*q.A ∧ degreeOf 4 Q + q.b*i < q.b*q.B := by
  rw [mem_bin]
  constructor
  · intro h
    have he := support_nonempty.mpr hn
    obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ he (jetF slots)
    obtain ⟨v,hv,ev⟩ := exists_mem_eq_sup _ he (idxF slots)
    obtain ⟨s,hs,es⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 3)
    obtain ⟨t,ht,et⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 4)
    rw [wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
    exact ⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
  rintro ⟨hx,hy,ha,hb⟩ e he
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin (p : PlaneLaw P F d) :
    F*Q ∈ bin (tray F A B) i j ↔ Q ∈ bin (tray F A B) (i+1) j := by
  by_cases h : Q = 0
  · simp [h]
  rw [mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
    sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
    sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
    degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
  simp only [tray,planeX,planeA,planeB,wt,Nat.mul_succ]
  have hi := p.index
  unfold wt at hi
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def fringe (q : Tray) (i j : ℕ) : System :=
  bin q i 0 ⊓ restrictSupport Ω {e | e 2 < j}
def times (Q : R) (U : System) : System := U.map (LinearMap.mulLeft Ω Q)
instance fringe_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (fringe q i j) :=
  Submodule.finiteDimensional_of_le (show fringe q i j ≤ bin q i 0 from inf_le_left)
instance times_finite (Q : R) (U : System) [Module.Finite Ω U] : Module.Finite Ω (times Q U) :=
  inferInstanceAs (Module.Finite Ω (U.map (LinearMap.mulLeft Ω Q)))
theorem rank_times (h : Q ≠ 0) (U : System) : finrank Ω (times Q U) = finrank Ω U :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft Ω Q)
    (fun _ _ he => mul_left_cancel₀ h he) U).finrank_eq.symm
theorem low_degree (hn : Q ≠ 0) (h : Q ∈ fringe q i j) : degreeOf 2 Q < j := by
  rw [degreeOf_eq_sup]
  obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e : Vector5 => e 2)
  rw [eu]
  exact (mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint (q : Tray) (i j : ℕ) (U : System) :
    fringe q i j ⊓ times (MvPolynomial.X 2 ^ j) U = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h,Q,hQ,rfl⟩
  by_cases hn : MvPolynomial.X 2 ^ j * Q = 0
  · exact hn
  have he := low_degree hn h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X,ite_eq_left rfl,mul_one] at he
  omega
theorem allowed_step :
    allowed q i 0 (e + Finsupp.single 2 j) ↔ allowed q i j e := by
  simp [allowed]
  omega
theorem mono_bin (h : allowed q i j e) (c : Ω) : monomial e c ∈ bin q i j := by
  intro d hd
  have := support_monomial_subset hd
  rwa [mem_singleton.mp this]
theorem split_jet (q : Tray) (i j : ℕ) :
    fringe q i j ⊔ times (MvPolynomial.X 2 ^ j) (bin q i j) = bin q i 0 := by
  apply le_antisymm
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Q,hQ,rfl⟩
    rw [LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    rw [mul_comm,← monomial_add_single]
    exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
  intro Q hQ
  rw [as_sum Q]
  apply Submodule.sum_mem
  intro e he
  have ha := mem_bin.mp hQ e he
  by_cases hl : e 2 < j
  · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
    intro d hd
    rwa [mem_singleton.mp (support_monomial_subset hd)]
  apply Submodule.mem_sup_right
  let e' := e - Finsupp.single 2 j
  have hd : e' + Finsupp.single 2 j = e := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
  have h' : allowed q i j e' := allowed_step.mp (by rwa [hd])
  refine ⟨_,mono_bin h' (Q.coeff e),?_⟩
  rw [LinearMap.mulLeft_apply,mul_comm,← monomial_add_single,hd]
end Iris71.Geo.Radial
end
end

/- IrisRadialRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def successive (U : System) (F : R) (i : ℕ) := U.comap (LinearMap.mulLeft Ω (F^i))
theorem success_zero (U : System) (F : R) : successive U F 0 = U := by
  ext x;change F^0*x ∈ U ↔ x ∈ U;simp
theorem success_step :
    Q ∈ successive U F (i+1) ↔ F*Q ∈ successive U F i := by
  change F^(i+1)*Q ∈ U ↔ F^i*(F*Q) ∈ U
  rw [pow_succ,mul_assoc]
theorem success_le (p : PlaneLaw P F d) (hu : U ≤ bin (tray F A B) 0 0) (i : ℕ) :
    successive U F i ≤ bin (tray F A B) i 0 := by
  induction i with
  | zero => rwa [success_zero]
  | succ i ih => exact fun _ h => (mul_bin p).mp (ih (success_step.mp h))
theorem Law.root_le (p : Law F J N D G) (h : ¬F ∣ Q) :
    (vertical F Q).rootMultiplicity G ≤ degreeOf 2 Q := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hn : vertical F Q ≠ 0 := fun he => h (vertical_dvd p.prime p.free p.balance.positive he)
  obtain ⟨q,_,_,hl⟩ := normal_coeff (v:=G) hn
    (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) rfl
  exact (Nat.le_add_right _ _).trans hl
theorem Law.root_degree (p : Law F J N D G) (h : ¬F ∣ Q) :
    (vertical F Q).rootMultiplicity G ≤ (vertical F Q).natDegree := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hn : vertical F Q ≠ 0 := fun he => h (vertical_dvd p.prime p.free p.balance.positive he)
  obtain ⟨q,_,_,hl⟩ := normal_coeff (v:=G) hn (le_refl _) rfl
  exact (Nat.le_add_right _ _).trans hl

/- The low-degree fringe is taken modulo F. It suffices to control the degree
of the image in the vertical polynomial ring, before evaluating at the root. -/
theorem Law.success_inter (p : Law F J N D G) (V : System)
    (hj : ∀ Q ∈ successive U F i, ¬F ∣ Q → j ≤ (vertical F Q).natDegree) :
    (fringe q i j ⊔ times F V) ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
  rintro Q ⟨h,hq⟩
  suffices F ∣ Q by
    obtain ⟨Q,rfl⟩ := this
    exact ⟨Q,success_step.mpr hq,rfl⟩
  by_contra hn
  obtain ⟨L,hl,_,⟨Q',_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
  change L + F*Q' = Q at he
  have hd : ¬F ∣ L := fun h => hn (he ▸ dvd_add h (dvd_mul_right ..))
  have hv : vertical F F = 0 := by
    have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [vertical_free F p.free,hr,map_zero]
  have ht := hj Q hq hn
  rw [← he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact (low_degree (show L ≠ 0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (unpack_degree 2 L)))
theorem Law.success_rank (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hj : ∀ Q ∈ successive U F i, ¬F ∣ Q → j ≤ (vertical F Q).natDegree) :
    finrank Ω (successive U F i) + finrank Ω (bin (tray F A B) (i+1) j) ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin (tray F A B) i j) := by
  let q := tray F A B
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  let T := fringe q i j ⊔ times F V
  let L := bin q i 0
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : T ⊔ successive U F i ≤ L := sup_le
    ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
  have h₂ := Submodule.finrank_mono h₁
  have h₃ := Submodule.finrank_mono (p.success_inter (q:=q) V hj)
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have h₇ := le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
    (cut_disjoint _ _ _ _)) bot_le
  rw [h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  rw [rank_times p.prime.ne_zero] at h₃
  dsimp only [T,V,L,q] at *
  rw [rank_times hw] at h₅
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialEnvelope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

def knee134 : ℚ := 13661/100000
def weight134 (h : ℕ) : ℚ := (9920+h)/((134/1000)*p7000:ℚ)
def NarrowValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Packet g w t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
  0 < m → weight134 h*d ≤ (1/2:ℚ)*m → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (max knee134 (weight134 h*d/m))*d*e + (e+(d:ℚ))*m
structure Tangent where
  μ : ℚ
  α : ℚ
  β : ℚ
  L : ℚ
  c : ℚ
  t : ℚ
  e : ℚ
structure Fits (r : Tangent) (q : Tray) (h : ℕ) : Prop where
  a : 0 < q.a
  b : 0 < q.b
  A : 0 < q.A
  B : 0 < q.B
  first : q.a*(q.y*q.A+28892+(2*q.y-1)*14446) < p7000
  second : q.b*q.B < p7000
  Lpos : 0 < r.L
  Lbound : (9920+h:ℚ) ≤ r.L*((129/1000)*p7000) ∨
    ((9920+h:ℚ) ≤ r.L*((134/1000)*p7000) ∧ r.L ≤ r.α ∧
      10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L))
  ebound : (47294+h:ℚ) ≤ r.e*(3*h)
  α : 0 ≤ r.α
  β : 0 < r.β
  c : 0 ≤ r.c
  t : 0 ≤ r.t
  leading : 1 ≤ r.μ*r.β
  square : r.c-2*(r.μ*r.β-1)*r.t ≤ (r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
  linear : (r.μ*r.β-1)*r.t^2-2*r.c*r.t ≤ 8001/1000*r.α-4*r.L
  base : r.c*r.t^2 ≤ 4*r.L*r.α
  disc : 89 ≤ 40*(r.μ*r.β-1)*(r.α+r.L)
  pole : r.β/p7000 ≤ r.α+r.L
def envelope (r : Tangent) (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  let k := (τ:ℚ)-j
  let d := y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
  let v := y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
  i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Packet g s t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Packet g s t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (9920+h:ℚ) ≤ L*((129/1000)*p7000) →
    L*badDegree (planeX F) (planeY F) < 1 →
    let m : ℚ := badDegree (planeX F) (planeY F)
    let k : ℚ := badHeight (planeY F) (planeA F) (planeB F)
    (Γ.card:ℚ) ≤ (cost (L*m)*m+1)*k + m
end Iris71.Geo.Radial
end
end

/- AtlasRadCurve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
theorem cost_eq {u : ℚ} (hu : u < 1) :
    cost u * (1-u)^2 = max (89/10*(1-u)^2) (4 + 4001/1000*(1-u)) := by
  have hx := sub_pos.mpr hu
  rw [cost,max_mul_of_nonneg _ _ (sq_nonneg _)]
  congr 1
  field_simp
  <;> ring
theorem cost_pos (hu : u < 1) : 0 < cost u := by
  exact lt_of_lt_of_le (by norm_num : (0:ℚ) < 89/10) (le_max_left _ _)
theorem cost_lower (hu : 0 ≤ u) (hl : u < 1) : 89/10 ≤ cost u :=
  le_max_left _ _
theorem cost_curve (hu : u < 1) :
    4+4001/1000*(1-u) ≤ cost u*(1-u)^2 := by
  rw [cost_eq hu]
  exact le_max_right _ _
theorem cost_legacy (hn : 0 ≤ u) (hu : u < 1) :
    cost u*(1-u)^2 ≤ 4+5*(1-u) := by
  rw [cost_eq hu]
  apply max_le
  · nlinarith only [mul_nonneg hn (sub_nonneg.mpr hu.le),hn]
  · linarith only [hu]
structure Band (u c : ℚ) : Prop where
  lower : 0 ≤ u
  upper : u < 1
  openL : u < c
  base : 2/3 ≤ c
  peak : c < 1
  ratio : (1-c)*cost u = 2
  slope : (1-c)*(2+2*(u/(1-u))) ≤ c
theorem band (hu : 0 ≤ u) (hl : u < 1) : ∃ c, Band u c := by
  have hp := cost_pos hl
  have hq := cost_lower hu hl
  have ht := sub_pos.mpr hl
  let c := 1-2/cost u
  have hr : (1-c)*cost u = 2 := by
    unfold c
    rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have ha : 2/3 ≤ c := by nlinarith
  have hb : c < 1 := by nlinarith
  have hh : (1-c)*2 ≤ c*(1-u) := by
    have hk := cost_curve hl
    have hs : 2*(1-u)^2+4*(1-u) ≤ cost u*(1-u)^2 := by
      nlinarith only [hk,hu,hl,mul_nonneg hu ht.le]
    apply le_of_mul_le_mul_right _ (mul_pos hp ht)
    linarith only [hs,congrArg (fun z : ℚ => z*(1-u)) hr,
      congrArg (fun z : ℚ => z*(1-u)^2) hr]
  refine ⟨c,hu,hl,?_,ha,hb,hr,?_⟩
  · nlinarith
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
  linarith only [hh]
theorem Band.pos (h₀ : Band u c) : 0 < c := by linarith only [h₀.base]
theorem Band.under (h₀ : Band u c) (hr : 1 ≤ r) (hi : c*r < 1) : u*r < 1 :=
  (mul_lt_mul_of_pos_right h₀.openL (by linarith : 0 < r)).trans hi
theorem Band.progression (h₀ : Band u c) (hr : 1 ≤ r) (hi : c*r < 1) :
    (1-c*r) * cost (u*r) + 2*r*(r-1) ≤ 2 := by
  have hp : 0 < r := by linarith
  have he : 0 < 1-u := sub_pos.mpr h₀.upper
  have hm := h₀.under hr hi
  have hy : 0 ≤ r-1 := sub_nonneg.mpr hr
  have hd : 0 ≤ 1-2*(r-1) := by linarith only [mul_le_mul_of_nonneg_right h₀.base hp.le,hi]
  let t := (u/(1-u))*(r-1)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg h₀.lower he.le) hy
  have ht₁ : (1-t)*(1-u) = 1-u*r := by
    unfold t
    field_simp
    <;> ring
  have hx : 1-c*r ≤ (1-2*(r-1))*(1-c)*(1-t)^2 := by
    have hq : 1-c*r ≤ (1-2*(r-1))*(1-c)*(1-2*t) := by
      have h' := mul_le_mul_of_nonneg_right h₀.slope hy
      have hk := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hy) ht
      unfold t at hk ⊢
      linarith only [h',hk]
    exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith)
      (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
  have hh : (1-t)^2 * cost (u*r) ≤ cost u := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
    rw [mul_right_comm,← mul_pow,ht₁,mul_comm,cost_eq hm,cost_eq h₀.upper]
    have hz : 1-u*r ≤ 1-u := by linarith only [mul_nonneg h₀.lower hy]
    exact max_le_max (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hm.le) hz 2)
      (by norm_num)) (by linarith only [hz])
  have hl := mul_le_mul_of_nonneg_right hx (cost_pos hm).le
  rw [mul_assoc ((1-2*(r-1))*(1-c))] at hl
  have hk := hl.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
  rw [mul_assoc,h₀.ratio] at hk
  nlinarith
theorem Band.power (h₀ : Band u c) (hb : 0 < b) (hk : a ≤ b) (hl : c*b < a)
    (hv : v*a ≤ u*b) :
    v < 1 ∧ a*(a-c*b)*cost v + 2*b*(b-a) ≤ 2*a^2 := by
  have ha : 0 < a := (mul_pos h₀.pos hb).trans hl
  have he : 1 ≤ b/a := (one_le_div ha).mpr hk
  have hc : c*(b/a) < 1 := by
    rw [← mul_div_assoc,div_lt_one ha]
    exact hl
  have hm : v ≤ u*(b/a) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr hv
  have hh := h₀.under he hc
  have hq := h₀.progression he hc
  have hv' := mul_le_mul_of_nonneg_left (cost_mono hm hh) (sub_nonneg.mpr hc.le)
  refine ⟨hm.trans_lt hh,?_⟩
  have hx := (add_le_add_left hv' _).trans hq
  field_simp at hx
  linarith only [hx]
end Iris71.Geo.Radial
end
end

/- AtlasRayCubic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {x y v : ℚ}
theorem Fits.flat_bound (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (89/10*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 89/10 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [p.disc]
  have hb : 89/10*x*y ≤ (r.μ*r.β-1)*x^2 + 89/10*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 89/10*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.flat_balanced (p : Fits r q h)
    (hp : 10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L)) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (10000001/1000000*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 10000001/1000000 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [hp]
  have hb : 10000001/1000000*x*y ≤ (r.μ*r.β-1)*x^2 + 10000001/1000000*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 10000001/1000000*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.cubic (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ (r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
      ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y) := by
  have ha : 0 ≤ ((r.μ*r.β-1)*x + r.c*y)*(x-r.t*y)^2 :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
      (mul_nonneg p.c hy)) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right p.square (show 0 ≤ y*x^2 by positivity)
  have hc := mul_le_mul_of_nonneg_right p.linear (show 0 ≤ y^2*x by positivity)
  have hd := mul_le_mul_of_nonneg_right p.base (show 0 ≤ y^3 by positivity)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb,hc,hd]
theorem Fits.ceiling (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*(x+r.L*y)-y/p7000)*x^2 ≤ ((8001/1000*x+4*r.L*y)*y+x^2)*v) :
    x ≤ r.α*y + r.β*v := by
  have hu : 0 < (8001/1000*x+4*r.L*y)*y+x^2 := by have := p.Lpos; positivity
  apply le_of_mul_le_mul_left _ hu
  linarith only [p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end Iris71.Geo.Radial
end
end

/- AtlasRayBad71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem radius_cap {u : ℚ} (hp : 0 < m)
    (hu : (9920+h:ℚ) ≤ u*((129/1000)*p7000)) :
    radius h d m ≤ u*d/m := by
  have h₀ : 0 < (129/1000:ℚ)*p7000 := by unfold p7000;norm_num
  have h₁ : 0 < (m:ℚ) := by positivity
  rw [radius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (d:ℚ)*m by positivity)]
theorem bad_price (v : ValuePrice) : BadPrice := by
  intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
  obtain ⟨f,hf,he,hd,hz⟩ := exception_bound p ig ht l ha
  have hr : radius h (badDegree (planeX F) (planeY F)) 1 ≤
      u * badDegree (planeX F) (planeY F) := by
    simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
  have hc := v pk hl hh hs (by decide : 0 < 1) (hr.trans_lt hm) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
  simp only [Nat.cast_one,one_pow,mul_one] at hc
  dsimp only
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hm)
      (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
    (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
  linarith only [hc,hk]
end Iris71.Geo.Radial
end
end
end UnitSky102
