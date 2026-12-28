import ProximityPrize.SubmissionLower.LegacyPart071
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
set_option linter.all false
set_option Elab.async false

section AgMerge_LegacyPart096
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
section GroupLegacyPart072
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
local notation "R" => MvPolynomial σ k
variable {T : Finset ι} {v c : ι → k}
variable {p : ι → MvPolynomial σ k} {a : σ → k}
theorem high_product {B : Finset ι} (hh : b ≤ (B.filter (fun x ↦ eval a (p x) = 0)).card) :
    ∏ x ∈ B, p x ∈ thick a b := by
  let S := B.filter fun x ↦ eval a (p x) = 0
  have hs : S ⊆ B := filter_subset _ _
  have hi : ∏ x ∈ S, p x ∈ ∏ _x ∈ S, thick a 1 :=
    Ideal.prod_mem_prod fun x hx ↦ by
      rw [thick_one, aeval_eq_eval]
      exact (mem_filter.mp hx).2
  rw [prod_const] at hi
  rw [←prod_sdiff hs]
  exact Ideal.mul_mem_left _ _ (thick_anti a hh (thick_pow a _ hi))
theorem order (U W : ι → Fin e → R) (hh : (T.filter (fun x ↦ eval a (p x) ≠ 0)).card + m ≤ e) :
    (Matrix.of fun i j ↦ ∑ x ∈ T, U x i * (W x j * p x)).det ∈ thick a m := by
  rw [decompose T U (fun x j ↦ W x j * p x)]
  refine Ideal.sum_mem _ fun f hf ↦ ?_
  by_cases hi : Function.Injective f
  · rw [prod_mul_distrib]
    apply Ideal.mul_mem_left
    apply Ideal.mul_mem_left
    apply high_product (p:=fun j ↦ p (f j))
    have hc : (univ.filter (fun j ↦ ¬eval a (p (f j)) = 0)).card ≤
        (T.filter (fun x ↦ eval a (p x) ≠ 0)).card :=
      card_le_card_of_injOn f (fun j hj ↦ mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp hf j,(mem_filter.mp hj).2⟩) hi.injOn
    have ht := card_filter_add_card_filter_not (s:=univ) (fun j ↦ eval a (p (f j)) = 0)
    rw [card_univ,Fintype.card_fin] at ht
    omega
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    rw [det_zero_of_column_eq hne (by intro l; simp only [of_apply,hij]),zero_mul]
    exact Ideal.zero_mem _
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
theorem exact_support (q : ι → k) (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (he : (T.filter (fun x ↦ q x ≠ 0)).card = e) :
    (Matrix.of fun i j : Fin e ↦ ∑ x ∈ T, dual T v x * (v x)⁻¹^(i.val+1) * (v x^j.val * q x)).det ≠ 0 := by
  let S := T.filter fun x ↦ q x ≠ 0
  let h : Fin e ≃ ↥S := (equivFinOfCardEq he).symm
  let u : Fin e → k := fun i ↦ v (h i).val
  let D : Fin e → k := fun i ↦ dual T v (h i).val * (u i)⁻¹ * q (h i).val
  have hi : Function.Injective u := hv.comp (Subtype.val_injective.comp h.injective)
  have hd (i : Fin e) : D i ≠ 0 := by
    have hx := mem_filter.mp (h i).property
    exact mul_ne_zero (mul_ne_zero (dual_ne hv hx.1) (inv_ne_zero (hn _ hx.1))) hx.2
  let L := Matrix.vandermonde (fun i ↦ (u i)⁻¹)
  let B := Matrix.vandermonde u
  have hy : (Matrix.of fun i j : Fin e ↦ ∑ x ∈ T, dual T v x * (v x)⁻¹^(i.val+1) * (v x^j.val * q x)) =
      L.transpose * (Matrix.of fun i j ↦ D i * B i j) := by
    ext i j
    rw [of_apply,Matrix.mul_apply]
    have hh : ∀ x ∈ T, dual T v x * (v x)⁻¹^(i.val+1) * (v x^j.val * q x) ≠ 0 → q x ≠ 0 := by
      intro x hx hq hz
      simp [hz] at hq
    rw [←sum_filter_of_ne hh,sum_subtype S (fun _ ↦ Iff.rfl),←Equiv.sum_comp h]
    refine sum_congr rfl fun l hl ↦ ?_
    simp only [L,B,transpose_apply,of_apply,vandermonde_apply,D,u,pow_succ]
    ring
  rw [hy,det_mul,det_transpose,det_mul_column]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr (inv_injective.comp hi))
    (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ hd i)
      (det_vandermonde_ne_zero_iff.mpr hi))
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
def raw (e : ℕ) (T : Finset ι) (v : ι → k) (p : ι → MvPolynomial σ k) :=
  Matrix.of fun i j : Fin e ↦ ∑ x ∈ T,
    C (dual T v x * (v x)⁻¹ ^ (i.val+1)) * (C (v x^j.val) * p x)
theorem raw_order (h : (T.filter (fun x ↦ eval a (p x) ≠ 0)).card + m ≤ e) :
    (raw e T v p).det ∈ thick a m :=
  order _ _ h
theorem raw_exact (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (he : (T.filter (fun x ↦ eval a (p x) ≠ 0)).card = e) :
    eval a (raw e T v p).det ≠ 0 := by
  rw [RingHom.map_det]
  have hm : (eval a).mapMatrix (raw e T v p) =
      Matrix.of fun i j : Fin e ↦ ∑ x ∈ T, dual T v x * (v x)⁻¹ ^ (i.val+1) *
        (v x^j.val * eval a (p x)) := by
    ext i j
    simp [RingHom.mapMatrix_apply,raw]
  rw [hm]
  exact exact_support _ hv hn he
def tests (d : ℕ) (v c : ι → k) (B : MvPolynomial σ k) (G : ℕ → MvPolynomial σ k)
    (x : ι) : MvPolynomial σ k :=
  (∑ l ∈ range (d+1), C (v x^l) * (B^(d-l) * G l)) - C (c x) * B^d
def target (T : Finset ι) (v c : ι → k) (i j : ℕ) : k :=
  ∑ x ∈ T, dual T v x * (v x)⁻¹ ^ (i+1) * (v x^j * c x)
theorem raw_tests (i j : Fin e) :
    raw e T v (tests d v c B G) i j =
      (∑ l ∈ range (d+1), C (moment T v i.val (j.val+l)) * (B^(d-l) * G l)) -
        C (target T v c i.val j.val) * B^d := by
  simp only [raw,of_apply,tests,mul_sub,sum_sub_distrib,Finset.mul_sum]
  rw [sum_comm]
  congr 1
  · refine sum_congr rfl fun l _ ↦ ?_
    simp only [moment,map_sum,sum_mul,map_mul,pow_add]
    refine sum_congr rfl fun x _ ↦ ?_
    ring
  · simp only [target,map_sum,sum_mul,map_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    ring
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
def entry (d : ℕ) (T : Finset ι) (v c : ι → k) (B : MvPolynomial σ k)
    (G : ℕ → MvPolynomial σ k) (i j u : ℕ) : MvPolynomial σ k :=
  (∑ l ∈ range (d+1), if l ≤ u then C (moment T v i (j+l)) * (B^(u-l)*G l) else 0) -
    C (target T v c i j) * B^u
theorem entry_cost (hB : WeightCap w n B)
    (hG : ∀ l ≤ d, WeightCap w (m+l*n) (G l)) (i j u : ℕ) :
    WeightCap w (m+u*n) (entry d T v c B G i j u) := by
  refine WeightCap.sub (WeightCap.sum ?_) (((hB.pow u).mono (by omega)).scal _)
  intro l hl
  have hh := Nat.le_of_lt_succ (mem_range.mp hl)
  split
  next he =>
    refine (((hB.pow (u-l)).mul (hG _ hh)).mono ?_).scal _
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right n he
    omega
  exact WeightCap.zero
theorem entry_scale (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (ht : e+d ≤ T.card) (i j : Fin e) (u : ℕ) (hu : i.val ≤ j.val + u) :
    B^d * entry d T v c B G i.val j.val u =
      B^u * raw e T v (tests d v c B G) i j := by
  rw [entry,raw_tests,mul_sub,mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun l hl ↦ ?_
    have hh := Nat.le_of_lt_succ (mem_range.mp hl)
    split
    next he =>
      have hq : B^d * B^(u-l) = B^u * B^(d-l) := by
        rw [←pow_add,←pow_add,show d+(u-l) = u+(d-l) by omega]
      linear_combination C (moment T v i.val (j.val+l)) * G l * hq
    next he =>
      rw [moment_zero hv hn _ _ (by omega) (by omega),map_zero,zero_mul,mul_zero,mul_zero]
  · ring
def row (e i : ℕ) := i - e/2
def col (e j : ℕ) := e/2 - j
def short (d e : ℕ) (T : Finset ι) (v c : ι → k) (B : MvPolynomial σ k) (G : ℕ → MvPolynomial σ k) :=
  Matrix.of fun i j : Fin e ↦ entry d T v c B G i.val j.val (row e i.val + col e j.val)
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
def spanCost (e : ℕ) : ℕ := (∑ i : Fin e, row e i.val) + ∑ j : Fin e, col e j.val
theorem scale_det (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (ht : e+d ≤ T.card) :
    (B^d)^e * (short d e T v c B G).det =
      B^(spanCost e) * (raw e T v (tests d v c B G)).det := by
  let L := raw e T v (tests d v c B G)
  let M : Matrix (Fin e) (Fin e) (MvPolynomial σ k) := Matrix.of fun i j ↦ B^(row e i.val) * L i j
  have he : (B^d) • short d e T v c B G =
      Matrix.of fun i j ↦ B^(col e j.val) * M i j := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,M,L,short,of_apply]
    rw [entry_scale hv hn ht _ _ _ (by unfold row col; omega),pow_add]
    rw [mul_assoc,mul_left_comm]
  apply_fun Matrix.det at he
  rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul_row,Matrix.det_mul_column] at he
  simp only [L,prod_pow_eq_pow_sum,←mul_assoc,←pow_add] at he
  rw [spanCost,add_comm _ (∑ j : Fin e, col e j.val)]
  exact he
theorem short_exact (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (ht : e+d ≤ T.card) (hb : eval a B ≠ 0)
    (he : (T.filter (fun x ↦ eval a (tests d v c B G x) ≠ 0)).card = e) :
    eval a (short d e T v c B G).det ≠ 0 := by
  have hs := congrArg (eval a) (scale_det (c:=c) (B:=B) (G:=G) hv hn ht)
  rw [map_mul,map_mul,map_pow (eval a) B (spanCost e)] at hs
  intro h
  rw [h,mul_zero] at hs
  exact mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn he) hs.symm
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
theorem cancel {q : MvPolynomial σ k} (hb : eval a B ≠ 0) (hp : B*q ∈ thick a m) :
    q ∈ thick a m := by
  induction m with
  | zero => exact in_thick.mpr fun l h ↦ False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    have h₀ := ih (thick_anti a (Nat.le_succ _) hp)
    have hv : C (eval a B) - B ∈ thick a 1 := by
      rw [thick_one,aeval_eq_eval,map_sub,eval_C,sub_self]
    have hy := (thick a (m+1)).add_mem (thick_mul h₀ hv) hp
    rw [mul_comm q,sub_mul,sub_add_cancel] at hy
    have hu := Ideal.mul_mem_left _ (C ((eval a B)⁻¹)) hy
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb,map_one,one_mul] at hu
theorem short_order (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (ht : e+d ≤ T.card) (hb : eval a B ≠ 0)
    (he : (T.filter (fun x ↦ eval a (tests d v c B G x) ≠ 0)).card + m ≤ e) :
    (short d e T v c B G).det ∈ thick a m := by
  have hh : eval a ((B^d)^e) ≠ 0 := by
    rw [map_pow,map_pow]
    exact pow_ne_zero _ (pow_ne_zero _ hb)
  apply cancel hh
  rw [scale_det hv hn ht]
  exact Ideal.mul_mem_left _ _ (raw_order he)
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
theorem triangle (h u : ℕ) :
    (∑ i ∈ range (h+u), ((i-h)+(h-i))) * 2 + u = h*(h+1) + u*u := by
  rw [sum_range_add]
  have ha : ∑ i ∈ range h, ((i-h)+(h-i)) = ∑ i ∈ range h, (i+1) := by
    rw [←sum_range_reflect (fun i ↦ i+1)]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    omega
  have hb : ∑ i ∈ range u, ((h+i-h)+(h-(h+i))) = ∑ i ∈ range u, i := by
    exact sum_congr rfl fun i _ ↦ by omega
  rw [ha,hb,sum_add_distrib,sum_const,smul_eq_mul,card_range,add_mul,add_mul,
    sum_range_id_mul_two,sum_range_id_mul_two]
  cases h <;> cases u <;> simp only [Nat.succ_sub_one,Nat.zero_sub] <;> ring
theorem span_le (e : ℕ) : spanCost e * 4 ≤ e * e := by
  rw [spanCost,←sum_add_distrib]
  have hx := triangle (e/2) (e-e/2)
  rw [Nat.add_sub_of_le (by omega : e/2 ≤ e)] at hx
  change (∑ i : Fin e, ((i.val-e/2) + (e/2-i.val))) * 4 ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i-e/2)+(e/2-i))]
  rcases (by omega : e-e/2 = e/2 ∨ e-e/2 = e/2+1) with h|h
  · rw [h] at hx
    nlinarith [show e = e/2 + e/2 by omega]
  · rw [h] at hx
    nlinarith [show e = e/2 + e/2 + 1 by omega]
theorem short_price (hB : WeightCap w n B)
    (hG : ∀ l ≤ d, WeightCap w (m+l*n) (G l)) :
    WeightCap w (e*m+spanCost e*n) (short d e T v c B G).det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ ↦ ?_
  rw [← map_intCast (MvPolynomial.C (σ := σ) (R := k))]
  refine WeightCap.scal ?_ _
  let r : Fin e → ℕ := fun j ↦ row e (π j).val
  let u : Fin e → ℕ := fun j ↦ col e j.val
  have he : ∑ j : Fin e, (m+(r j+u j)*n) = e*m + spanCost e * n := by
    unfold spanCost r u
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sum_mul,
      sum_add_distrib,Equiv.sum_comp π (fun j : Fin e ↦ row e j.val)]
  rw [←he]
  exact WeightCap.prod fun i _ ↦ entry_cost hB hG _ _ _
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
variable {A : ℕ}
theorem rotate {H : Finset ι} (ha : 0 < A) (hc : H.card = A) (hb : b ≤ A) :
    ∃ U : Fin A → Finset ι, (∀ i, U i ⊆ H ∧ (U i).card = b) ∧ ∀ W : Finset ι,
      ∑ i, (U i ∩ W).card = b * (H ∩ W).card := by
  let _ : NeZero A := ⟨ha.ne'⟩
  let f : Fin A ≃ ↥H := (equivFinOfCardEq hc).symm
  obtain ⟨J,_,hj⟩ := Finset.exists_subset_card_eq
    (by rw [card_univ,Fintype.card_fin];exact hb : b ≤ (univ : Finset (Fin A)).card)
  let g : Fin A → Fin A → ι := fun i j ↦ (f (i + j)).val
  have hg (i : Fin A) : Function.Injective (g i) :=
    fun _ _ h ↦ add_left_cancel (f.injective (Subtype.ext h))
  let U := fun i ↦ J.image (g i)
  refine ⟨U,fun i ↦ ⟨?_,(card_image_of_injective _ (hg i)).trans hj⟩,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (f (i+j)).property
  intro W
  let v (x : ι) : ℕ := if x ∈ W then 1 else 0
  have weight (L : Finset ι) : (L ∩ W).card = ∑ x ∈ L, v x := by
    rw [show L ∩ W = L.filter (fun x ↦ x ∈ W) by ext;simp,card_filter]
  simp_rw [weight,U,sum_image (f:=v) (hg _).injOn]
  rw [sum_comm,←hj]
  apply sum_const_nat
  intro j hj
  have he := Equiv.sum_comp ((Equiv.addRight j).trans f) (fun x ↦ v x.val)
  exact he.trans (sum_finset_coe v H)
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
variable {A : ℕ} {H : Finset ι}
theorem sum_order {α : Type*} {S : Finset α} {q : α → MvPolynomial σ k} {f : α → ℕ}
    (h : ∀ i ∈ S, q i ∈ thick a (f i)) :
    ∏ i ∈ S, q i ∈ thick a (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty]
    exact in_thick.mpr fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact thick_mul (h i (mem_insert_self _ _))
      (ih fun j hj ↦ h _ (mem_insert_of_mem hj))
def errors (T : Finset ι) (p : ι → MvPolynomial σ k) (x : σ → k) :=
  T.filter fun i ↦ eval x (p i) ≠ 0
theorem erase_errors (J : Finset ι) :
    errors (T \ J) p a = errors T p a \ J := by
  ext i
  simp only [errors,mem_filter,mem_sdiff]
  tauto
theorem count_block (J : Finset ι) (h : (errors T p a).card ≤ e) :
    (errors (T \ J) p a).card + (J ∩ errors T p a).card ≤ e := by
  rw [erase_errors,inter_comm]
  rwa [card_sdiff_add_card_inter]
theorem smaller {U : Fin A → Finset ι} (h : ∀ i, U i ⊆ H ∧ (U i).card = b)
    (ht : e+d+b ≤ T.card) (ht' : H ⊆ T) (i : Fin A) :
    e+d ≤ (T \ U i).card := by
  rw [card_sdiff_of_subset ((h i).1.trans ht'),(h i).2]
  omega
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
variable {A : ℕ} {H : Finset ι}
theorem cycle (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (he : (errors T (tests d v c B G) a).card = e)
    (hB : eval a B ≠ 0) (ha : 0 < A) (hb : b ≤ A)
    (ht : e+d+b ≤ T.card) (hc : H.card = A)
    (hs : H ⊆ T) (hh : Disjoint H (errors T (tests d v c B G) a)) :
    ∃ q : MvPolynomial σ k, eval a q ≠ 0 ∧
      (∀ (w : σ → ℕ) m n, WeightCap w n B → (∀ l ≤ d, WeightCap w (m+l*n) (G l)) →
        WeightCap w (A*(e*m+spanCost e*n)) q) ∧
      ∀ y : σ → k, eval y B ≠ 0 → (errors T (tests d v c B G) y).card ≤ e →
        b ≤ (H ∩ errors T (tests d v c B G) y).card → q ∈ thick y (b*b) := by
  obtain ⟨U,hu,hsum⟩ := rotate ha hc hb
  let W := fun i ↦ (short d e (T \ U i) v c B G).det
  refine ⟨∏ i, W i,?_,?_,?_⟩
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    apply short_exact hv (fun x hx ↦ hn x (mem_sdiff.mp hx).1)
      (smaller hu ht hs i) hB
    change (errors (T \ U i) _ a).card = _
    have hd : Disjoint (errors T (tests d v c B G) a) (U i) := hh.symm.mono_right (hu i).1
    rw [erase_errors,sdiff_eq_self_of_disjoint hd,he]
  · intro w m n hw hg
    have hq := WeightCap.prod (f:=W) (g:=fun _ ↦ e*m+spanCost e*n) (S:=univ)
      (fun i _ ↦ short_price hw hg)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hq
    exact hq
  intro y hy hm hn'
  let L := errors T (tests d v c B G) y
  have hh' : b*b ≤ ∑ i, (U i ∩ L).card := by
    rw [hsum]
    exact Nat.mul_le_mul_left b hn'
  apply thick_anti y hh'
  exact sum_order fun i _ ↦ short_order hv (fun x hx ↦ hn x (mem_sdiff.mp hx).1)
    (smaller hu ht hs i) hy (count_block (U i) hm)
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
def warp (E : ℕ) (c : A) (f : A[X]) := reflect E (taylor c f)
@[simp] theorem warp_zero (c : A) (E : ℕ) : warp E c 0 = 0 := by
  rw [warp,map_zero,reflect_zero]
theorem warp_add (E : ℕ) (c : A) (f g : A[X]) :
    warp E c (f+g) = warp E c f + warp E c g := by
  rw [warp,warp,warp,map_add,reflect_add]
theorem warp_sum {I : Type*} (s : Finset I) (v : I → A[X]) :
    warp E c (∑ i ∈ s, v i) = ∑ i ∈ s, warp E c (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,warp_add,ih]
theorem warp_mul (hf : f.natDegree ≤ E) (hg : g.natDegree ≤ d) :
    warp (E+d) c (f*g) = warp E c f * warp d c g := by
  rw [warp,warp,warp,taylor_mul]
  apply reflect_mul <;> rw [natDegree_taylor] <;> assumption
theorem warp_const (f : A[X]) (x : A) :
    warp E c (C x * f) = C x * warp E c f := by
  rw [warp,warp,taylor_mul,taylor_C,reflect_C_mul]
theorem warp_pow (hf : f.natDegree ≤ d) (i : ℕ) :
    warp (i*d) c (f^i) = (warp d c f)^i := by
  induction i with
  | zero => simp [warp,taylor_one,reflect_one]
  | succ i ih =>
    rw [Nat.succ_mul,pow_succ,warp_mul
      (natDegree_pow_le.trans (Nat.mul_le_mul_left i hf)) hf,ih,pow_succ]
theorem warp_inj (E : ℕ) (c : A) : Function.Injective (warp E c) := by
  intro f g h
  apply taylor_injective c
  have h' := congrArg (reflect E) h
  rwa [warp,warp,reflect_reflect,reflect_reflect] at h'
theorem warp_deg (hf : f.natDegree ≤ E) : (warp E c f).natDegree ≤ E := by
  exact natDegree_reflect_le.trans (max_le le_rfl ((natDegree_taylor f c).le.trans hf))
theorem warp_lead (E : ℕ) (c : A) (f : A[X]) :
    (warp E c f).coeff E = f.eval c := by
  rw [warp,coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,taylor_eval,zero_add]
theorem warp_one (hf : f.natDegree ≤ E) : (warp E c f).eval 1 = f.eval (1+c) := by
  let i : Invertible (1 : A) := ⟨1,one_mul _,one_mul _⟩
  have h := eval₂_reflect_mul_pow (RingHom.id A) 1 E (taylor c f)
    ((natDegree_taylor ..).le.trans hf)
  rw [invOf_one,one_pow,mul_one,eval₂_id,eval₂_id,taylor_eval] at h
  exact h
theorem warp_map (φ : A →+* B) :
    (warp E c f).map φ = warp E (φ c) (f.map φ) := by
  rw [warp,warp,← reflect_map,map_taylor]
theorem warp_at {F : Type*} [Field F] {c x : F} {f : F[X]}
    (hf : f.natDegree ≤ d) (hx : x ≠ c) :
    (warp d c f).eval (x-c)⁻¹ * (x-c)^d = f.eval x := by
  let i := invertibleOfNonzero (sub_ne_zero.mpr hx)
  have h := eval₂_reflect_mul_pow (RingHom.id F) (x-c) d (taylor c f)
    ((natDegree_taylor ..).le.trans hf)
  rw [invOf_eq_inv,eval₂_id,eval₂_id,taylor_eval,sub_add_cancel] at h
  exact h
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
def Fit (q : Polynomial (Polynomial A)) (E d : ℕ) :=
  ∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i*d ≤ E
def shift (E d : ℕ) (c : A) (q : Polynomial (Polynomial A)) :=
  ∑ i ∈ q.support, C (warp (E-i*d) c (q.coeff i)) * X^i
theorem coeff_shift (i : ℕ) :
    (shift E d c q).coeff i = warp (E-i*d) c (q.coeff i) := by
  rw [shift,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  intro hi
  have hz : q.coeff i = 0 := not_not.mp (mt Polynomial.mem_support_iff.mpr hi)
  simp [hz]
theorem shift_support : (shift E d c q).support = q.support := by
  ext i
  rw [Polynomial.mem_support_iff,Polynomial.mem_support_iff,coeff_shift]
  exact ⟨fun h h0 => h (by rw [h0,warp_zero]),fun h h0 =>
    h ((warp_inj _ c) (h0.trans (warp_zero c _).symm))⟩
theorem shift_deg : (shift E d c q).natDegree = q.natDegree := by
  rw [natDegree,degree,shift_support]
  rfl
theorem Fit.slice (h : Fit q E d) (i : ℕ) : (q.coeff i).natDegree ≤ E-i*d := by
  by_cases hn : q.coeff i = 0
  · simp [hn]
  have := h i hn
  omega
theorem Fit.limit (h : Fit q E d) (i : ℕ) : (q.coeff i).natDegree ≤ E :=
  (h.slice i).trans (Nat.sub_le E _)
theorem Fit.shifting (h : Fit q E d) (c : A) : Fit (shift E d c q) E d := by
  intro i hi
  rw [coeff_shift] at hi ⊢
  have ht := h i (fun hz => hi (by rw [hz,warp_zero]))
  exact (Nat.add_le_add_right (warp_deg (c:=c) (h.slice i)) _).trans (by omega)
theorem Fit.mapping (h : Fit q E d) (φ : A →+* B) :
    Fit (q.map (mapRingHom φ)) E d := by
  intro i hi
  rw [coeff_map,coe_mapRingHom] at hi ⊢
  exact (Nat.add_le_add_right natDegree_map_le _).trans
    (h i (fun hz => hi (by rw [hz,Polynomial.map_zero])))
theorem shift_map (φ : A →+* B) : (shift E d c q).map (mapRingHom φ) =
    shift E d (φ c) (q.map (mapRingHom φ)) := by
  ext i : 2
  rw [coeff_map,coeff_shift,coeff_shift,coeff_map,coe_mapRingHom,warp_map]
theorem Fit.dy (h : Fit q E d) : Fit (derivative q) (E-d) d := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have ht := h (i+1) (left_ne_zero_of_mul hi)
  rw [Nat.succ_mul] at ht
  have hc : (↑i+1 : A[X]) = C ((i : A)+1) := by simp
  rw [hc]
  exact (Nat.add_le_add_right (natDegree_mul_C_le ..) _).trans (by omega)
theorem shift_dy : derivative (shift E d c q) = shift (E-d) d c (derivative q) := by
  ext i : 2
  rw [coeff_derivative,coeff_shift,coeff_shift,coeff_derivative,Nat.succ_mul,
    Nat.sub_sub,add_comm (i*d),show (↑i+1 : A[X]) = C ((i : A)+1) by simp,
    mul_comm _ (C _),mul_comm (q.coeff _) (C _),warp_const]
end Koala73.Polar
end
end
end GroupLegacyPart072

section GroupLegacyPart073
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open TrivSqZeroExt
variable {S E : Type*} [CommRing S] [CommRing E] [Algebra S E]
local notation "φ" => algebraMap S E
variable (E) in
def pairHom (d : Derivation ℤ S S) : S →+* TrivSqZeroExt E E where
  toFun x := (φ x, φ (d x))
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one φ
    change φ (d 1) = 0
    rw [d.map_one_eq_zero,map_zero]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ x y
    rw [snd_mul]
    simp only [snd_mk,fst_mk,d.leibniz,smul_eq_mul,map_add,map_mul,
      MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
    rw [mul_comm (φ y)]
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero φ
    change φ (d 0) = 0
    rw [map_zero,map_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add φ x y
    change φ (d (x+y)) = φ (d x) + φ (d y)
    rw [map_add,map_add]
def takeSnd (f : E →+* TrivSqZeroExt E E) (h : ∀ x, (f x).fst = x) :
    Derivation ℤ E E :=
  Derivation.mk' ((sndHom E E).toAddMonoidHom.comp f.toAddMonoidHom).toIntLinearMap
    (fun x y => by
      change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
      rw [map_mul,snd_mul,h,h,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
        smul_eq_mul,smul_eq_mul,mul_comm _ y])
variable (E) in
theorem prolong [Algebra.FormallySmooth S E] (d : Derivation ℤ S S) :
    ∃ D : Derivation ℤ E E, ∀ x, D (φ x) = φ (d x) := by
  letI : Algebra S (TrivSqZeroExt E E) := (pairHom E d).toAlgebra
  let g : TrivSqZeroExt E E →ₐ[S] E := {
    toRingHom := (fstHom E E E).toRingHom
    commutes' := fun _ => rfl
  }
  have hg : Function.Surjective g := fst_surjective
  have hh : IsNilpotent (RingHom.ker g) := ⟨2,kerIdeal_sq E E⟩
  let h := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S E) g hg hh
  have he (x : E) : (h x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S E) g hg hh x
  refine ⟨takeSnd h.toRingHom he,fun x => ?_⟩
  change (h (φ x)).snd = _
  rw [h.commutes]
  rfl
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
theorem residue_dvd (hπ : Irreducible π₀) (x : A) :
    residue A x = 0 ↔ π₀ ∣ x := by
  rw [residue_eq_zero_iff,(irreducible_iff_uniformizer π₀).mp hπ,
    Ideal.mem_span_singleton]
def residueSimple (F A : Type*) [Field F] [CommRing A] [Algebra F A] :=
  ∀ x : A, ∃ p : F[X], ¬ IsUnit (aeval x p) ∧ IsUnit (aeval x (derivative p))
theorem simple_of_sep [Algebra F (ResidueField A)] [IsScalarTower F A (ResidueField A)]
    [Algebra.IsSeparable F (ResidueField A)] :
    residueSimple F A := by
  intro x
  let ρ := IsScalarTower.toAlgHom F A (ResidueField A)
  have he : (ρ : A → ResidueField A) = residue A := rfl
  let p := minpoly F (ρ x)
  have hz : aeval (ρ x) p = 0 := minpoly.aeval _ _
  have hp : p.Separable := Algebra.IsSeparable.isSeparable _ _
  have hh := hp.aeval_derivative_ne_zero hz
  rw [aeval_algHom_apply,he] at hz hh
  exact ⟨p,fun hu => ((residue_ne_zero_iff_isUnit _).mpr hu) hz,
    (residue_ne_zero_iff_isUnit _).mp hh⟩
theorem res_poly (d : A → ResidueField A)
    (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a*b) = residue A a * d b + residue A b * d a)
    (hc : ∀ c, d (algebraMap F A c) = 0) (x : A) (p : F[X]) :
    d (aeval x p) = residue A (aeval x (derivative p)) * d x := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, hc, derivative_C, map_zero, map_zero, zero_mul]
  | add p q hp hq => rw [map_add, hadd, hp, hq, map_add, map_add, map_add, add_mul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,derivative_mul, derivative_X,map_mul,hmul,ih]
    simp only [map_add,map_mul,aeval_X,map_one]
    ring
theorem residue_vanish (hs : residueSimple F A) (hπ : Irreducible π₀)
    (d : A → ResidueField A)
    (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a*b) = residue A a * d b + residue A b * d a)
    (hc : ∀ c, d (algebraMap F A c) = 0) (ht : d π₀ = 0) (x : A) : d x = 0 := by
  obtain ⟨p,hp,hu⟩ := hs x
  obtain ⟨b,hb⟩ := (residue_dvd hπ _).mp (not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp hp))
  have he := res_poly d hadd hmul hc x p
  rw [hb,hmul,ht,(residue_dvd hπ _).mpr (dvd_refl _),mul_zero,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left ((residue_ne_zero_iff_isUnit _).mpr hu)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
local notation "ι" => algebraMap A L
local notation "ι₀" => algebraMap F A
variable {D R : Derivation ℤ L L} {a : A}
def clears (D : Derivation ℤ L L) (a : A) : Prop :=
  ∀ x : A, ι a * D (ι x) ∈ (ι).range
def hasDenom (A : Type*) [CommRing A] [Algebra A L] (D : Derivation ℤ L L) : Prop :=
  ∃ a : A, a ≠ 0 ∧ clears D a
def preserves (A : Type*) [CommRing A] [Algebra A L] (D : Derivation ℤ L L) : Prop :=
  ∀ x : A, D (algebraMap A L x) ∈ (algebraMap A L).range
theorem factor_out (hπ : Irreducible π₀) (hf : clears D (π₀*a))
    (hc : ∀ c : F, D (ι (ι₀ c)) ∈ (ι).range) (ht : D (ι π₀) ∈ (ι).range)
    (hs : residueSimple F A) : clears D a := by
  choose d hd using fun x => RingHom.mem_range.mp (hf x)
  have hadd (x y : A) : d (x+y) = d x + d y := by
    apply IsFractionRing.injective A L
    simp only [map_add,hd,mul_add]
  have hmul (x y : A) : d (x*y) = x * d y + y * d x := by
    apply IsFractionRing.injective A L
    simp only [map_add,map_mul,hd,Derivation.leibniz,smul_eq_mul]
    ring
  have hv (x : A) (hx : D (ι x) ∈ (ι).range) : residue A (d x) = 0 := by
    obtain ⟨y,hy⟩ := RingHom.mem_range.mp hx
    apply (residue_dvd hπ _).mpr
    refine ⟨a*y,IsFractionRing.injective A L ?_⟩
    rw [hd,← hy,map_mul,map_mul,map_mul,mul_assoc]
  have he (x : A) : residue A (d x) = 0 :=
    residue_vanish hs hπ (fun z => residue A (d z))
      (fun x y => by rw [hadd,map_add])
      (fun x y => by rw [hmul,map_add,map_mul,map_mul])
      (fun c => hv _ (hc c)) (hv _ ht) x
  intro x
  obtain ⟨y,hy⟩ := (residue_dvd hπ _).mp (he x)
  refine RingHom.mem_range.mpr ⟨y,?_⟩
  have hh := hd x
  rw [hy,map_mul,map_mul,mul_assoc] at hh
  exact mul_left_cancel₀ ((map_ne_zero_iff ι (IsFractionRing.injective A L)).mpr hπ.ne_zero) hh
theorem regular (hπ : Irreducible π₀) (hf : hasDenom A D)
    (hc : ∀ c : F, D (ι (ι₀ c)) ∈ (ι).range) (ht : D (ι π₀) ∈ (ι).range)
    (hs : residueSimple F A) : preserves A D := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hπ
  clear ha
  induction n with
  | zero =>
    rw [pow_zero,mul_one] at h
    intro x
    obtain ⟨y,hy⟩ := RingHom.mem_range.mp (h x)
    refine RingHom.mem_range.mpr ⟨↑u⁻¹ * y,?_⟩
    rw [map_mul,hy,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_left_comm] at h
    exact ih (factor_out hπ h hc ht hs)
end Koala73.Polar
end
end
end GroupLegacyPart073

section GroupLegacyPart074
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
local notation "ι" => algebraMap A L
local notation "ι₀" => algebraMap F A
variable {D R : Derivation ℤ L L} {a : A}
variable [Algebra.EssFiniteType ℤ A]
theorem denominator (D : Derivation ℤ L L) : hasDenom A D := by
  let d := D.compAlgebraMap A
  have hf := Submodule.fg_range d.liftKaehlerDifferential
  have he : IsFractional (nonZeroDivisors A) d.liftKaehlerDifferential.range :=
    FractionalIdeal.isFractional_of_fg hf
  obtain ⟨b,hb,h⟩ := he
  refine ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp hb,fun x => ?_⟩
  have hm : d x ∈ d.liftKaehlerDifferential.range :=
    ⟨KaehlerDifferential.D ℤ A x,Derivation.liftKaehlerDifferential_comp_D _ _⟩
  have hr := h (d x) hm
  rw [Algebra.smul_def] at hr
  exact hr
theorem pivot (hπ : Irreducible π₀) (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hs : residueSimple F A) (hx : D (ι a) = 1) : D (ι π₀) ≠ 0 := by
  intro hz
  let E := (ι π₀)⁻¹ • D
  have ht : E (ι π₀) ∈ (ι).range := by
    simp only [E,smul_apply,hz,smul_zero]
    exact Subring.zero_mem _
  have hh (c : F) : E (ι (ι₀ c)) ∈ (ι).range := by
    simp only [E,smul_apply,hc,smul_zero]
    exact Subring.zero_mem _
  obtain ⟨b,hb⟩ := RingHom.mem_range.mp ((regular hπ (denominator E) hh ht hs) a)
  simp only [E,smul_apply,hx,smul_eq_mul,mul_one] at hb
  have hv : ι π₀ ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective A L)).mpr hπ.ne_zero
  have hu : π₀*b = 1 := IsFractionRing.injective A L (by rw [map_mul,hb,mul_inv_cancel₀ hv,map_one])
  exact hπ.not_isUnit ⟨⟨π₀,b,hu,(mul_comm ..).trans hu⟩,rfl⟩
theorem adapt_at (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hr : ∀ c : F, R (ι (ι₀ c)) ∈ (ι).range)
    (hs : residueSimple F A) (hx : D (ι a) = 1) :
    ∃ (c : L) (π₀ : A), Irreducible π₀ ∧ (R - c • D) (ι π₀) = 0 ∧ preserves A (R - c • D) := by
  obtain ⟨π₀,hπ⟩ := exists_irreducible A
  have hn := pivot hπ hc hs hx
  let c := R (ι π₀) / D (ι π₀)
  have ht : (R - c • D) (ι π₀) = 0 := by
    rw [sub_apply,smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  refine ⟨c,π₀,hπ,ht,regular hπ (denominator _) ?_ ?_ hs⟩
  · intro t
    rw [sub_apply,smul_apply,hc,smul_zero,sub_zero]
    exact hr t
  · rw [ht]
    exact Subring.zero_mem _
end Koala73.Polar
end
end
end GroupLegacyPart074

section GroupLegacyPart075
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
local notation "ι" => algebraMap A L
local notation "ι₀" => algebraMap F A
variable {D R : Derivation ℤ L L} {a : A}
def logarithmic (A : Type*) [CommRing A] [Algebra A L] (D : Derivation ℤ L L) : Prop :=
  ∀ x : L, ∃ t : A, D x = x * algebraMap A L t
omit [IsFractionRing A L] in
theorem log_on_ring (hπ : Irreducible π₀) (hd : D (ι π₀) = 0) (hp : preserves A D)
    (x : A) : ∃ t : A, D (ι x) = ι x * ι t := by
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,map_zero,map_zero,zero_mul]⟩
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  obtain ⟨c,hc⟩ := RingHom.mem_range.mp (hp (u : A))
  obtain ⟨b,rfl⟩ := (show (u : A) ∣ c from u.isUnit.dvd)
  refine ⟨b,?_⟩
  rw [map_mul] at hc
  rw [map_mul,map_pow,D.leibniz,D.leibniz_pow,hd,smul_zero,smul_zero,
    smul_eq_mul,smul_eq_mul,mul_zero,zero_add,← hc]
  ring
theorem log_on_field (hπ : Irreducible π₀) (hd : D (ι π₀) = 0) (hp : preserves A D) :
    logarithmic A D := by
  intro x
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective A x
  have hn : ι b ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective A L)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have he : ι a = x * ι b := (div_eq_iff hn).mp h
  obtain ⟨r,hr⟩ := log_on_ring hπ hd hp a
  obtain ⟨s,hs⟩ := log_on_ring hπ hd hp b
  refine ⟨r-s,mul_left_cancel₀ hn ?_⟩
  rw [he,D.leibniz,smul_eq_mul,smul_eq_mul,hs] at hr
  rw [map_sub,eq_sub_of_add_eq' hr]
  ring
variable [Algebra.EssFiniteType ℤ A]
theorem adapt (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hr : ∀ c : F, R (ι (ι₀ c)) ∈ (ι).range)
    (hs : residueSimple F A) (hx : D (ι a) = 1) :
    ∃ c : L, logarithmic A (R - c • D) := by
  obtain ⟨c,b,hb,he,hp⟩ := adapt_at hc hr hs hx
  exact ⟨c,log_on_field hb he hp⟩
theorem tangent (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hr : ∀ c : F, R (ι (ι₀ c)) ∈ (ι).range)
    (hs : residueSimple F A) (hx : D (ι a) = 1)
    (x y : L) (hd : D x = 1) (hz : R x = 0) :
    ∃ u v : A, R y = y * ι u + x * D y * ι v := by
  obtain ⟨c,hl⟩ := adapt hc hr hs hx
  obtain ⟨u,hu⟩ := hl y
  obtain ⟨v,hv⟩ := hl x
  rw [sub_apply,smul_apply,smul_eq_mul,hz,hd,mul_one,zero_sub] at hv
  rw [sub_apply,smul_apply,smul_eq_mul] at hu
  refine ⟨u,-v,?_⟩
  rw [map_neg,sub_eq_iff_eq_add.mp hu,neg_eq_iff_eq_neg.mp hv]
  ring
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {p : ℕ}
variable {x : E} {g : F[X]} {f : Polynomial (F[X])}
theorem sep_below [CharP F p] (hn : g ≠ 0) (hd : g.natDegree < p)
    (hh : aeval x g = 0) : IsSeparable F x := by
  have ha : IsAlgebraic F x := ⟨g,hn,hh⟩
  have hi := minpoly.irreducible (isAlgebraic_iff_isIntegral.mp ha)
  have hlt := (natDegree_le_of_dvd (minpoly.dvd F x hh) hn).trans_lt hd
  rcases separable_or p hi with he|⟨_,q,hq,he⟩
  · exact he
  rw [← he,natDegree_expand] at hlt
  exact False.elim ((not_le_of_gt hlt) (Nat.le_mul_of_pos_left _ hq.natDegree_pos))
theorem primitive_map (hp : f.IsPrimitive) (x : E) :
    f.map (aeval (R:=F) x).toRingHom ≠ 0 := by
  intro h
  apply minpoly.not_isUnit F x
  apply (isPrimitive_iff_isUnit_of_C_dvd.mp hp)
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply minpoly.dvd
  have he := congrArg (fun q : E[X] => q.coeff i) h
  rw [coeff_map,coeff_zero] at he
  exact he
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] {p : ℕ}
theorem inj_base (K : Type*) [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [IsScalarTower F[X] K L] :
    Function.Injective (algebraMap F[X] L) := by
  rw [IsScalarTower.algebraMap_eq F[X] K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)
theorem primitive_relation (F : Type*) [Field F]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra F[X] L] [IsScalarTower F[X] K L]
    (h : finrank K L < p) (y : L) :
    ∃ q : Polynomial (F[X]), q.IsPrimitive ∧ q.natDegree < p ∧ aeval y q = 0 := by
  let r := minpoly K y
  let S := nonZeroDivisors F[X]
  let q := IsLocalization.integerNormalization S r
  have hdeg : q.natDegree ≤ r.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (IsFractionRing.coeff_integerNormalization_eq_zero_iff r j).mpr
      (coeff_eq_zero_of_natDegree_lt hj)
  have hn : q ≠ 0 := fun he =>
    minpoly.ne_zero (IsIntegral.of_finite K y)
      (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  have hz : aeval y q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero S r (minpoly.aeval K y)
  refine ⟨q.primPart,isPrimitive_primPart q,?_,?_⟩
  · rw [natDegree_primPart]
    exact hdeg.trans_lt ((minpoly.natDegree_le y).trans_lt h)
  rw [eq_C_content_mul_primPart q,map_mul,aeval_C] at hz
  exact (mul_eq_zero.mp hz).resolve_left (fun he =>
    hn (content_eq_zero_iff.mp ((map_eq_zero_iff _ (inj_base K)).mp he)))
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F[X] A] [Algebra A L] [IsFractionRing A L] [IsScalarTower F[X] A L]
    [Algebra F A] [IsScalarTower F F[X] A] [Algebra F (IsLocalRing.ResidueField A)]
    [IsScalarTower F A (IsLocalRing.ResidueField A)]
open IsLocalRing
theorem read_at (A : Type*) [CommRing A] [IsLocalRing A]
    [Algebra F[X] A] [Algebra F A] [IsScalarTower F F[X] A]
    [Algebra F (ResidueField A)] [IsScalarTower F A (ResidueField A)] :
    (residue A).comp (algebraMap F[X] A) =
      (aeval (R:=F) (residue A (algebraMap F[X] A X))).toRingHom := by
  apply RingHom.ext
  intro q
  let τ := IsScalarTower.toAlgHom F F[X] A
  let ρ := IsScalarTower.toAlgHom F A (ResidueField A)
  change ρ (τ q) = aeval (ρ (τ X)) q
  rw [aeval_algHom_apply,aeval_algHom_apply,aeval_X_left_apply]
end Koala73.Polar
end
end
end GroupLegacyPart075

section GroupLegacyPart076
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {L A : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable (A) in
theorem either_inverse (x : L) : x ∈ (ι).range ∨ x⁻¹ ∈ (ι).range := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
  have hn : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c,h|h⟩ := ValuationRing.cond a b
  · right
    rw [inv_div]
    have he : ι a ≠ 0 := fun ha => hn (by rw [← h,map_mul,ha,zero_mul])
    exact RingHom.mem_range.mpr ⟨c, (eq_div_iff he).mpr (by rw [mul_comm,← map_mul,h])⟩
  · left
    exact RingHom.mem_range.mpr ⟨c,(eq_div_iff hn).mpr (by rw [mul_comm,← map_mul,h])⟩
variable (A) in
theorem pick_ratio (v : ℕ → L) (s : Finset ℕ) (hn : s.Nonempty) (hv : ∀ i ∈ s, v i ≠ 0) :
    ∃ j ∈ s, ∀ i ∈ s, v i / v j ∈ (ι).range := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty hn)
  | @insert a s _ ih =>
    have ha := hv a (mem_insert_self ..)
    have hx : v a / v a ∈ (ι).range := by rw [div_self ha];exact one_mem _
    rcases s.eq_empty_or_nonempty with he|he
    · subst s
      refine ⟨a,mem_insert_self ..,?_⟩
      simpa using hx
    obtain ⟨j,hj,hm⟩ := ih he fun i hi => hv _ (mem_insert_of_mem hi)
    have hj' : j ∈ insert a s := mem_insert_of_mem hj
    rcases either_inverse A (v a / v j) with ht|ht
    · refine ⟨j,hj',?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ht
      exact hm i hi
    rw [inv_div] at ht
    refine ⟨a,mem_insert_self ..,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hx
    have hh := Subring.mul_mem _ (hm i hi) ht
    rwa [div_mul_div_cancel₀ (hv j hj')] at hh
variable {E : Type*} [Field E] [Algebra E L]
variable (A) in
theorem model_poly {q : E[X]} (hq : q ≠ 0) :
    ∃ (c : E) (b : A[X]) (j : ℕ), b.map ι = (C c * q).map (algebraMap E L) ∧
      b.coeff j = 1 ∧ b.natDegree ≤ q.natDegree := by
  let v := fun i => algebraMap E L (q.coeff i)
  obtain ⟨j,hj,ht⟩ := pick_ratio A v q.support (support_nonempty.mpr hq)
    (fun i hi => (map_ne_zero_iff _ (algebraMap E L).injective).mpr (Polynomial.mem_support_iff.mp hi))
  let c := (q.coeff j)⁻¹
  have hw : (C c * q).map (algebraMap E L) ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map,coeff_C_mul,mul_comm,show q.coeff i * c = q.coeff i / q.coeff j from
      (div_eq_mul_inv ..).symm,map_div₀]
    by_cases hi : i ∈ q.support
    · exact (RingHom.mem_range.mp (ht i hi))
    rw [notMem_support_iff.mp hi,map_zero,zero_div]
    exact ⟨_,map_zero _⟩
  obtain ⟨b,hb⟩ := hw
  change b.map ι = _ at hb
  refine ⟨c,b,j,hb,?_,?_⟩
  · apply IsFractionRing.injective A L
    rw [← coeff_map,hb,coeff_map,coeff_C_mul,show c = (q.coeff j)⁻¹ from rfl,inv_mul_cancel₀ (Polynomial.mem_support_iff.mp hj),map_one,map_one]
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective A L),hb]
  exact natDegree_map_le.trans (natDegree_C_mul_le ..)
end Koala73.Polar
end
end
end GroupLegacyPart076

section GroupLegacyPart077
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {L A : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {E F : Type*} [Field E] [Field F] [Algebra E L] {p : ℕ}
    [Algebra F (ResidueField A)] [CharP F p]
local notation "S₀" => separableClosure F (ResidueField A)
def Good (F E A L : Type*) [Field F] [Field E] [CommRing A] [IsLocalRing A] [Field L]
    [Algebra E L] [Algebra A L] [Algebra F (ResidueField A)] : Prop :=
  ∀ b : A, algebraMap A L b ∈ Set.range (algebraMap E L) → IsSeparable F (residue A b)
theorem down_step (h : Good F E A L) {q : E[X]} (hq : q ≠ 0) (hd : q.natDegree < p)
    (b : A) (hb : aeval (ι b) q = 0) : IsSeparable F (residue A b) := by
  obtain ⟨c,f,j,hf,hj,ht⟩ := model_poly (L:=L) A hq
  have hv : f.eval b = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero,← eval₂_at_apply,eval₂_eq_eval_map,hf,← eval₂_eq_eval_map,← aeval_def,map_mul,hb,mul_zero]
  have hs : f.map (residue A) ∈ lifts (algebraMap S₀ (ResidueField A)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    have hh : ι (f.coeff i) ∈ Set.range (algebraMap E L) :=
      ⟨(C c*q).coeff i,by rw [← coeff_map,← hf,coeff_map]⟩
    exact ⟨⟨_,mem_separableClosure_iff.mpr (h _ hh)⟩,rfl⟩
  obtain ⟨g,hg⟩ := hs
  change g.map (algebraMap S₀ (ResidueField A)) = f.map (residue A) at hg
  have hn : g ≠ 0 := by
    intro he
    rw [he,Polynomial.map_zero] at hg
    have hh := congrArg (fun v : (ResidueField A)[X] => v.coeff j) hg
    simp only [coeff_zero,coeff_map,hj,map_one,zero_ne_one] at hh
  have hh : g.natDegree < p := by
    rw [← natDegree_map_eq_of_injective (algebraMap S₀ (ResidueField A)).injective,hg]
    exact natDegree_map_le.trans_lt (ht.trans_lt hd)
  have : CharP S₀ p := CharP.of_ringHom_of_ne_zero (algebraMap F S₀) p (by omega)
  apply IsSeparable.of_algebra_isSeparable_of_isSeparable F
    (sep_below hn hh (x:=residue A b) ?_)
  rw [aeval_def,eval₂_eq_eval_map,hg,eval_map,eval₂_at_apply,hv,map_zero]
end Koala73.Polar
end
end
end GroupLegacyPart077

section GroupLegacyPart078
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {L A : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {E F : Type*} [Field E] [Field F] [Algebra E L] {p : ℕ}
    [Algebra F (ResidueField A)] [CharP F p]
local notation "S₀" => separableClosure F (ResidueField A)
open IntermediateField
variable {q : E[X]}
theorem adjoining (h : Good F E A L) (x : L) (hx : x ∈ q.rootSet L) (hd : q.natDegree < p) :
    ∀ b : A, ι b ∈ E⟮x⟯ → IsSeparable F (residue A b) := by
  obtain ⟨hn,he⟩ := mem_rootSet.mp hx
  have hi := isAlgebraic_iff_isIntegral.mp (show IsAlgebraic E x from ⟨q,hn,he⟩)
  have := IntermediateField.adjoin.finiteDimensional hi
  have hlt : finrank E E⟮x⟯ < p := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd E _ he) hn).trans_lt hd
  intro b hb
  let y : E⟮x⟯ := ⟨ι b,hb⟩
  apply down_step h (minpoly.ne_zero (IsIntegral.of_finite E y))
    ((minpoly.natDegree_le y).trans_lt hlt)
  change aeval (algebraMap E⟮x⟯ L y) (minpoly E y) = 0
  rw [aeval_algebraMap_apply,minpoly.aeval,map_zero]
theorem successive (h : Good F E A L) (s : Finset L) (hs : (s:Set L) ⊆ q.rootSet L)
    (hd : q.natDegree < p) :
    ∀ b : A, ι b ∈ adjoin E (s:Set L) → IsSeparable F (residue A b) := by
  induction s using Finset.induction_on with
  | empty =>
    intro b hb
    rw [coe_empty,adjoin_empty,IntermediateField.mem_bot] at hb
    exact h b hb
  | @insert x s _ ih =>
    rw [coe_insert] at hs ⊢
    let J := adjoin E (s:Set L)
    have hh : Good F J A L := by
      rintro b ⟨y,hy⟩
      apply ih (Set.Subset.trans (Set.subset_insert x _) hs)
      rw [← hy]
      exact y.property
    have hx : x ∈ (q.map (algebraMap E J)).rootSet L := by
      obtain ⟨hn,hz⟩ := mem_rootSet.mp (hs (Set.mem_insert ..))
      exact mem_rootSet.mpr ⟨(Polynomial.map_ne_zero_iff
        (algebraMap E J).injective).mpr hn, by rw [aeval_map_algebraMap,hz]⟩
    have he : (adjoin J ({x} : Set L)).restrictScalars E = adjoin E (insert x (s:Set L)) := by
      rw [restrictScalars_adjoin,Set.union_singleton]
      exact adjoin_insert_adjoin E (s:Set L) x
    rw [← he]
    exact adjoining hh x hx (natDegree_map_le.trans_lt hd)
end Koala73.Polar
end
end
end GroupLegacyPart078

section GroupLegacyPart079
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {L A : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {E F : Type*} [Field E] [Field F] [Algebra E L] {p : ℕ}
    [Algebra F (ResidueField A)] [CharP F p]
local notation "S₀" => separableClosure F (ResidueField A)
open IntermediateField
variable {q : E[X]}
def SmallSplit (E L : Type*) [Field E] [Field L] [Algebra E L] (p : ℕ) : Prop :=
  ∃ q : E[X], q.natDegree < p ∧ IsSplittingField E L q
theorem split_safe (h : Good F E A L) (ht : SmallSplit E L p) :
    Algebra.IsSeparable F (ResidueField A) := by
  obtain ⟨q,hd,hi⟩ := ht
  have hs : adjoin E (q.rootSet L) = ⊤ := by
    apply top_unique
    have hl : Algebra.adjoin E (q.rootSet L) ≤
        (adjoin E (q.rootSet L)).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin E _)
    rw [IsSplittingField.adjoin_rootSet] at hl
    exact fun _ hx => hl hx
  constructor
  intro z
  obtain ⟨b,rfl⟩ := residue_surjective z
  have hh := q.rootSet_finite L
  apply successive h hh.toFinset (by rw [Set.Finite.coe_toFinset]) hd b
  rw [Set.Finite.coe_toFinset,hs]
  exact mem_top
variable [Algebra F[X] E] [IsFractionRing F[X] E] [Algebra F[X] L]
  [IsScalarTower F[X] E L] [Algebra F[X] A] [IsScalarTower F[X] A L]
  [Algebra F A] [IsScalarTower F F[X] A] [IsScalarTower F A (ResidueField A)]
variable {G : F[X]}
theorem ground_safe (E L : Type*) [Field E] [Field L]
    [Algebra F[X] E] [IsFractionRing F[X] E] [Algebra E L]
    [Algebra F[X] L] [IsScalarTower F[X] E L] [Algebra A L] [IsFractionRing A L]
    [IsScalarTower F[X] A L]
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (he : residue A (algebraMap F[X] A G) = 0) : Good F E A L := by
  let x := residue A (algebraMap F[X] A X)
  have hz : aeval x G = 0 := by
    change ((aeval (R:=F) (residue A (algebraMap F[X] A X))).toRingHom G) = 0
    rw [← read_at]
    exact he
  let t : S₀ := ⟨x,mem_separableClosure_iff.mpr (sep_below hn hd hz)⟩
  have hp : 1 < p := by
    have ht : p ≠ 1 := fun ht => one_ne_zero (α:=F) (by simpa [ht] using CharP.cast_eq_zero F p)
    omega
  have : CharP S₀ p := CharP.of_ringHom_of_ne_zero (algebraMap F S₀) p (by omega)
  rintro b ⟨y,hy⟩
  obtain ⟨v,hv,hlt,hev⟩ := primitive_relation F (K:=E) (L:=E)
    (by rwa [Module.finrank_self]) y
  have hb : aeval b v = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero,← aeval_algebraMap_apply,← hy,aeval_algebraMap_apply,hev,map_zero]
  apply IsSeparable.of_algebra_isSeparable_of_isSeparable F
    (sep_below (p:=p) (primitive_map hv t) (natDegree_map_le.trans_lt hlt)
      (x:=residue A b) ?_)
  rw [aeval_def,eval₂_eq_eval_map,Polynomial.map_map]
  have hc : (algebraMap S₀ (ResidueField A)).comp (aeval (R:=F) t).toRingHom =
      (aeval (R:=F) x).toRingHom := by
    apply RingHom.ext
    intro z
    exact (aeval_algHom_apply (separableClosure F (ResidueField A)).val t z).symm
  rw [hc]
  change eval _ (v.map (aeval (R:=F) (residue A (algebraMap F[X] A X))).toRingHom) = _
  rw [eval_map,← read_at,← Polynomial.hom_eval₂,← aeval_def,hb,map_zero]
end Koala73.Polar
end
end
end GroupLegacyPart079

section GroupLegacyPart080
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] {p : ℕ}
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F[X] A] [Algebra A L] [IsFractionRing A L] [IsScalarTower F[X] A L]
    [Algebra F A] [IsScalarTower F F[X] A] [Algebra F (IsLocalRing.ResidueField A)]
    [IsScalarTower F A (IsLocalRing.ResidueField A)]
open IsLocalRing
variable {G : F[X]} [CharP F p]
include K L in
theorem simple_point (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (he : residue A (algebraMap F[X] A G) = 0) : residueSimple F A := by
  have : Algebra.IsSeparable F (ResidueField A) :=
    split_safe (ground_safe K L hn hd he) h
  exact simple_of_sep
variable [Algebra.EssFiniteType ℤ A]
variable {D R : Derivation ℤ L L}
local notation "ι" => algebraMap A L
local notation "ι₁" => algebraMap F[X] L
include K in
theorem local_gradient (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (he : residue A (algebraMap F[X] A G) = 0)
    (hbase : ∀ c : F, D (ι₁ (C c)) = 0)
    (hreg : ∀ c : F, ∃ c' : F, R (ι₁ (C c)) = ι₁ (C c'))
    (hx : D (ι₁ X) = 1) (x y : L) (hdx : D x = 1) (hz : R x = 0) :
    ∃ u v : A, R y = y * ι u + x * D y * ι v := by
  have eq (c : F) : ι (algebraMap F A c) = ι₁ (C c) := by
    rw [IsScalarTower.algebraMap_apply F F[X] A,
        IsScalarTower.algebraMap_apply F[X] A L]
    rfl
  have hc (c : F) : D (ι (algebraMap F A c)) = 0 := by rw [eq,hbase]
  have hr (c : F) : R (ι (algebraMap F A c)) ∈ (ι).range := by
    obtain ⟨e,h'⟩ := hreg c
    rw [eq,h',← eq]
    exact RingHom.mem_range.mpr ⟨_,rfl⟩
  rw [IsScalarTower.algebraMap_apply F[X] A L] at hx
  exact tangent hc hr (simple_point h hn hd he) hx x y hdx hz
end Koala73.Polar
end
end
end GroupLegacyPart080

section GroupLegacyPart081
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {P Q U V : L[X]} {c : L}
def bounded (A : Type*) [CommRing A] [Algebra A L] (c : L) (P : L[X]) : Prop :=
  ∀ i : ℕ, c * P.coeff i ∈ (algebraMap A L).range
def dominates (A : Type*) [CommRing A] [Algebra A L] (P Q : L[X]) : Prop :=
  ∀ c : L, bounded A c P → bounded A c Q
variable (A) in
theorem clear_poly (P : L[X]) :
    ∃ (a : A) (q : A[X]), ι a ≠ 0 ∧ q.map ι = C (ι a) * P := by
  obtain ⟨a,ha,hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) P
  refine ⟨a,_,IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha,hq.trans ?_⟩
  rw [← algebraMap_smul L,Polynomial.smul_eq_C_mul]
omit [IsDomain A] in
theorem product_dvd [NormalizedGCDMonoid A] {a : A} {p q : A[X]}
    (h : ∀ i : ℕ, a ∣ (p*q).coeff i) (i j : ℕ) :
    a ∣ p.coeff i * q.coeff j := by
  have hd : a ∣ (p*q).content :=
    dvd_content_iff_C_dvd.mpr ((C_dvd_iff_dvd_coeff ..).mpr h)
  exact (hd.trans (associated_content_mul p q).dvd).trans
    (mul_dvd_mul (content_dvd_coeff i) (content_dvd_coeff j))
theorem scaled_dvd {a x : A} {y : L} (ha : ι a ≠ 0) (hx : ι x = ι a * y) :
    a ∣ x ↔ y ∈ (ι).range := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [map_mul] at hx
    exact RingHom.mem_range.mpr ⟨_,mul_left_cancel₀ ha hx⟩
  intro h
  obtain ⟨b,rfl⟩ := RingHom.mem_range.mp h
  exact ⟨b,IsFractionRing.injective A L (hx.trans (map_mul ..).symm)⟩
variable [NormalizedGCDMonoid A]
theorem split_product (hp : bounded A c (P*Q)) (i j : ℕ) :
    c * (P.coeff i * Q.coeff j) ∈ (ι).range := by
  obtain ⟨a,p,ha,he⟩ := clear_poly A (C c * P)
  obtain ⟨b,q,hb,hf⟩ := clear_poly A Q
  have hn : ι (a*b) ≠ 0 := by rw [map_mul];exact mul_ne_zero ha hb
  have hw : (p*q).map ι = C (ι (a*b)) * (C c * (P*Q)) := by
    rw [Polynomial.map_mul,he,hf,map_mul,map_mul]
    ring
  have hx (n : ℕ) : a*b ∣ (p*q).coeff n := by
    have hr := congrArg (fun v : L[X] => v.coeff n) hw
    rw [coeff_map,coeff_C_mul,coeff_C_mul] at hr
    exact (scaled_dvd hn hr).mpr (hp n)
  apply (scaled_dvd (x := p.coeff i * q.coeff j) hn _).mp (product_dvd hx i j)
  rw [map_mul,← coeff_map,← coeff_map,he,hf,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,map_mul]
  ring
end Koala73.Polar
end
end
end GroupLegacyPart081

section GroupLegacyPart082
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {P Q U V : L[X]} {c : L}
omit [IsDomain A] [IsFractionRing A L] in
theorem dominates.refl (A : Type*) [CommRing A] [Algebra A L] (P : L[X]) :
    dominates A P P := fun _ h => h
variable [NormalizedGCDMonoid A]
theorem dominates.mul (hp : dominates A P U) (hq : dominates A Q V) :
    dominates A (P*Q) (U*V) := by
  intro c h n
  rw [coeff_mul,mul_sum]
  apply Subring.sum_mem
  rintro ⟨i,j⟩ _
  rw [← mul_assoc]
  apply hq
  intro k
  rw [mul_right_comm]
  apply hp
  intro l
  rw [mul_right_comm,mul_assoc]
  exact split_product h l k
theorem dominates.list {ι' : Type*} {f g : ι' → L[X]} (s : Multiset ι')
    (h : ∀ i ∈ s, dominates A (f i) (g i)) :
    dominates A (s.map f).prod (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero]; exact dominates.refl _ _
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul
      (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))
omit [IsDomain A] [IsFractionRing A L] [NormalizedGCDMonoid A] in
theorem triple {x y z r : L} {a b d : A} (he : r = x*ι a + y*ι b + z*ι d) :
    dominates A (C x + C y * X + C z * X^2)
      (C x + C y * X + C z * X^2 + C r * X^3) := by
  intro c h n
  rw [coeff_add,mul_add]
  apply Subring.add_mem _ (h n)
  rw [coeff_C_mul_X_pow]
  split
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_mul_X,
      coeff_mul_X_zero, Nat.reduceEqDiff, ite_true, ite_false, zero_add,add_zero] at h0 h1 h2
    rw [he,mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc]
    exact Subring.add_mem _ (Subring.add_mem _
      (Subring.mul_mem _ h0 (RingHom.mem_range.mpr ⟨_,rfl⟩))
      (Subring.mul_mem _ h1 (RingHom.mem_range.mpr ⟨_,rfl⟩)))
      (Subring.mul_mem _ h2 (RingHom.mem_range.mpr ⟨_,rfl⟩))
  rw [mul_zero]
  exact Subring.zero_mem _
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {S L : Type u} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra.EssFiniteType ℤ S]
theorem everywhere {x : L} {s t : S} (hs : s ≠ 0)
    (he : algebraMap S L t = algebraMap S L s * x)
    (loc : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra S A] [Algebra A L] [IsScalarTower S A L] [IsFractionRing A L]
      [Algebra.EssFiniteType ℤ A],
      residue A (algebraMap S A s) = 0 → x ∈ (algebraMap A L).range) :
    x ∈ (algebraMap S L).range := by
  change x ∈ Set.range (algebraMap S L)
  rw [← Algebra.mem_bot,← MaximalSpectrum.iInf_localization_eq_bot S L,Algebra.mem_iInf]
  intro v
  let A := Localization.subalgebra.ofField L _ v.asIdeal.primeCompl_le_nonZeroDivisors
  change x ∈ A
  by_cases hv : s ∈ v.asIdeal
  · have hp : v.asIdeal ≠ ⊥ := by
      intro hb
      rw [hb,Ideal.mem_bot] at hv
      exact hs hv
    have h1 : IsLocalization.AtPrime A v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField _ _ _
    have h2 := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hp A
    have h3 : Algebra.EssFiniteType S A :=
      .of_isLocalization _ v.asIdeal.primeCompl
    have h4 : Algebra.EssFiniteType ℤ A := .comp _ S _
    have hm : residue A (algebraMap S A s) = 0 :=
      (residue_eq_zero_iff _).mpr
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff A v.asIdeal s).mpr hv)
    obtain ⟨y,rfl⟩ := RingHom.mem_range.mp (loc A hm)
    exact y.property
  · refine ⟨t,s,hv,?_⟩
    rw [he,mul_comm,inv_mul_cancel_left₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hs
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
include K in
theorem return_base {s t : F[X]} (hs : s ≠ 0)
    (loc : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsFractionRing A L]
      [Algebra.EssFiniteType ℤ A],
      residue A (algebraMap F[X] A s) = 0 → ρ t / ρ s ∈ (algebraMap A L).range) :
    s ∣ t := by
  let S := integralClosure F[X] L
  let x := algebraMap F[X] K t / algebraMap F[X] K s
  have hsn := (map_ne_zero_iff ρ (inj_base K)).mpr hs
  have hv : algebraMap K L x = ρ t / ρ s := by
    rw [IsScalarTower.algebraMap_apply F[X] K L,
      IsScalarTower.algebraMap_apply F[X] K L]
    exact map_div₀ _ _ _
  have : IsDedekindDomain S := integralClosure.isDedekindDomain F[X] K L
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L S
  have : Module.Finite F[X] S := IsIntegralClosure.finite F[X] K L S
  have : Algebra.EssFiniteType ℤ S := .comp _ F[X] _
  have hse : algebraMap F[X] S s ≠ 0 := by
    intro h
    rw [IsScalarTower.algebraMap_apply F[X] S L,h,map_zero] at hsn
    exact hsn rfl
  have hh : algebraMap S L (algebraMap F[X] S t) =
      algebraMap S L (algebraMap F[X] S s) * algebraMap K L x := by
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,hv,
      mul_div_cancel₀ _ hsn]
  have hi : algebraMap K L x ∈ S := by
    obtain ⟨y,hy⟩ := RingHom.mem_range.mp (everywhere hse hh (by
      intro A _ _ _ _ _ _ _ _ h
      letI : Algebra F[X] A := ((algebraMap S A).comp (algebraMap F[X] S)).toAlgebra
      have : IsScalarTower F[X] A L := by
        apply IsScalarTower.of_algebraMap_eq
        intro z
        rw [IsScalarTower.algebraMap_apply F[X] S L,IsScalarTower.algebraMap_apply S A L]
        rfl
      rw [hv]
      exact loc A h))
    rw [← hy]
    exact y.property
  have hx : IsIntegral F[X] x :=
    (isIntegral_algebraMap_iff (B:=L)).mp ((mem_integralClosure_iff _ _).mp hi)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective F[X] K)).mpr hs
  refine ⟨b,IsFractionRing.injective F[X] K ?_⟩
  rw [map_mul,hb,mul_div_cancel₀ _ hn]
end Koala73.Polar
end
end
end GroupLegacyPart082

section GroupLegacyPart083
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing
variable {F L A : Type*} [Field F] [Field L] [CommRing A] [IsDomain A]
    [Algebra F[X] L] [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L]
    [IsLocalRing A]
local notation "ρ" => algebraMap F[X] L
local notation "φ" => algebraMap F[X] A
local notation "ι" => algebraMap A L
variable {S : Finset F} {U : F[X]} {D R : Derivation ℤ L L}
def nodes (S : Finset F) := ∏ i ∈ S, (X - C i)
theorem one_vanish (h : ¬IsUnit (φ (nodes S))) :
    ∃ i ∈ S, φ (nodes S) ∣ φ (X - C i) := by
  let f := (residue A).comp φ
  have hz : f (nodes S) = 0 :=
    not_not.mp (mt (residue_ne_zero_iff_isUnit _).mp h)
  rw [nodes,map_prod] at hz
  obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hz
  let Z := ∏ j ∈ S.erase i, (X - C j)
  have hu : IsUnit (φ Z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change f Z ≠ 0
    unfold Z
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj hh
    rw [map_sub,sub_eq_zero] at hh he
    exact (mem_erase.mp hj).1 ((f.comp C).injective (hh.symm.trans he))
  refine ⟨i,hi,?_⟩
  have hZ : nodes S = (X - C i) * Z := (mul_prod_erase _ (fun j => X - C j) hi).symm
  rw [hZ,map_mul]
  obtain ⟨t,ht⟩ := (show φ Z ∣ 1 from hu.dvd)
  exact ⟨t,by rw [mul_assoc,← ht,mul_one]⟩
def fixedSites (R : Derivation ℤ L L) (S : Finset F) (U : F[X]) : Prop :=
  ∀ i ∈ S, R (ρ (C i)) = 0 ∧ R (ρ (C (U.eval i))) = 0
omit [Algebra A L] [IsScalarTower F[X] A L] in
theorem pick_center (hs : fixedSites R S U) :
    ∃ i r : F, R (ρ (C i)) = 0 ∧ R (ρ (C r)) = 0 ∧
      φ (nodes S) ∣ φ (X - C i) ∧ φ (nodes S) ∣ φ (U - C r) := by
  by_cases hh : IsUnit (φ (nodes S))
  · exact ⟨0,0,by rw [map_zero,map_zero,map_zero],by rw [map_zero,map_zero,map_zero],
      hh.dvd,hh.dvd⟩
  obtain ⟨i,hi,h⟩ := one_vanish hh
  exact ⟨i,_,(hs i hi).1,(hs i hi).2,h,h.trans
    (map_dvd φ X_sub_C_dvd_sub_C_eval)⟩
end Koala73.Polar
end
end
end GroupLegacyPart083

section GroupLegacyPart084
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F[X] A] [Algebra A L] [IsFractionRing A L] [IsScalarTower F[X] A L]
    [Algebra.EssFiniteType ℤ A]
local notation "φ" => algebraMap F[X] A
local notation "ι" => algebraMap A L
variable {D R : Derivation ℤ L L} {S : Finset F} {U G : F[X]}
def form {M : Type*} [CommRing M] (x y z : M) := C x + C y * X + C z * X^2
structure Frame (F : Type u) [Field F] [Algebra F[X] L] (D R : Derivation ℤ L L) : Prop where
  base : ∀ c : F, D ((algebraMap F[X] L) (C c)) = 0
  reg : ∀ c : F, ∃ c' : F, R ((algebraMap F[X] L) (C c)) = (algebraMap F[X] L) (C c')
  dx : D ((algebraMap F[X] L) X) = 1
  rx : R ((algebraMap F[X] L) X) = 0
def low (S : Finset F) (U : F[X]) (y a b : L) : L[X] :=
  form ((y - ρ U) * a) (ρ (nodes S) * b) (ρ (nodes S) * a)
def high (S : Finset F) (U : F[X]) (y a b c : L) : L[X] :=
  low S U y a b + C c * X^3
include K in
theorem branch [CharP F p] (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p) (he : residue A (φ G) = 0)
    (fr : Frame F D R) (hs : fixedSites R S U)
    (y a b c : L) (hb : b + a * D y = 0) (hc : c + a * R y = 0) :
    dominates A (low S U y a b) (high S U y a b c) := by
  letI : Algebra F A := ((φ).comp C).toAlgebra
  have : IsScalarTower F F[X] A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨i,r,hi,hr,⟨s,hsx⟩,⟨t,hst⟩⟩ := pick_center (A:=A) hs
  have hdx : D (ρ X - ρ (C i)) = 1 := by rw [map_sub,fr.base,fr.dx,sub_zero]
  have hrx : R (ρ X - ρ (C i)) = 0 := by rw [map_sub,fr.rx,hi,sub_zero]
  obtain ⟨u,v,huv⟩ := local_gradient h hn hd he fr.base fr.reg fr.dx _ (y-ρ (C r)) hdx hrx
  rw [map_sub,hr,sub_zero,map_sub,fr.base,sub_zero] at huv
  have h1 : ρ X - ρ (C i) = ρ (nodes S) * ι s := by
    rw [← map_sub,IsScalarTower.algebraMap_apply F[X] A L,hsx,map_mul,
      ← IsScalarTower.algebraMap_apply]
  have h2 : y - ρ (C r) = y - ρ U + ρ (nodes S) * ι t := by
    rw [IsScalarTower.algebraMap_apply F[X] A L (nodes S),← map_mul,← hst,← IsScalarTower.algebraMap_apply,map_sub]
    ring
  rw [h1,h2] at huv
  apply triple (a := -u) (b := s*v) (d := -(t*u))
  rw [eq_neg_of_add_eq_zero_left hc,eq_neg_of_add_eq_zero_left hb,huv,
    map_neg,map_neg,map_mul,map_mul]
  ring
end Koala73.Polar
end
end
end GroupLegacyPart084

section GroupLegacyPart085
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
variable {D R : Derivation ℤ L L} {S : Finset F} {U G : F[X]}
variable {P Q : Polynomial (F[X])}
include K in
theorem global_factor (hn : G ≠ 0)
    (hd : ∀ i, G ∣ P.coeff i)
    (hl : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsFractionRing A L]
      [Algebra.EssFiniteType ℤ A],
      residue A (algebraMap F[X] A G) = 0 → dominates A (P.map ρ) (Q.map ρ))
    (i : ℕ) : G ∣ Q.coeff i := by
  apply return_base (K:=K) (L:=L) hn
  intro A _ _ _ _ _ _ _ _ hm
  have hg := (map_ne_zero_iff ρ (inj_base K)).mpr hn
  have hb : bounded A (ρ G)⁻¹ (P.map ρ) := by
    intro j
    obtain ⟨r,hr⟩ := hd j
    rw [coeff_map,hr,map_mul,inv_mul_cancel_left₀ hg]
    exact RingHom.mem_range.mpr
      ⟨algebraMap F[X] A r,(IsScalarTower.algebraMap_apply F[X] A L r).symm⟩
  have he := hl A hm _ hb i
  rw [coeff_map,mul_comm,← div_eq_mul_inv] at he
  exact he
include K in
theorem polar [CharP F p] (h : SmallSplit K L p)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (fr : Frame F D R) (hs : fixedSites R S U)
    (m : Multiset L) (d : L) (a b c : L → L)
    (hb : ∀ y ∈ m, b y + a y * D y = 0) (hc : ∀ y ∈ m, c y + a y * R y = 0)
    (hl : P.map ρ = C d * (m.map (fun y => low S U y (a y) (b y))).prod)
    (hr : Q.map ρ = C d * (m.map (fun y => high S U y (a y) (b y) (c y))).prod)
    (hm : ∀ j, G ∣ P.coeff j) (i : ℕ) :
    G ∣ Q.coeff i := by
  apply global_factor (K:=K) (L:=L) hn hm _ i
  intro A _ _ _ _ _ _ _ _ he
  letI : NormalizedGCDMonoid A := Classical.arbitrary _
  rw [hl,hr]
  apply (dominates.refl A (C d)).mul
  apply dominates.list
  exact fun y hy => branch h hn hd he fr hs _ _ _ _ (hb y hy) (hc y hy)
end Koala73.Polar
end
end
end GroupLegacyPart085

section GroupLegacyPart086
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
omit [Algebra.EssFiniteType ℤ F[X]] in
include K in
theorem smooth_tower : Algebra.FormallySmooth F[X] L := by
  have : Algebra.FormallySmooth F[X] K :=
    .of_isLocalization (nonZeroDivisors F[X])
  have := Algebra.FormallyEtale.of_isSeparable K L
  exact Algebra.FormallySmooth.comp F[X] K L
omit [Algebra.EssFiniteType ℤ F[X]] in
include K in
theorem build_frame [Differential F] :
    ∃ D R : Derivation ℤ L L, Frame F D R ∧
      (∀ b, D (ρ b) = ρ (derivative b)) ∧
      (∀ b, R (ρ b) = ρ (Differential.implicitDeriv 0 b)) := by
  have := smooth_tower (F:=F) (K:=K) (L:=L)
  obtain ⟨D,hd⟩ := prolong L ((derivative' (R:=F)).restrictScalars ℤ)
  obtain ⟨R,hr⟩ := prolong L (Differential.implicitDeriv (0 : F[X]))
  have he (b : F[X]) : D (ρ b) = ρ (derivative b) := hd b
  refine ⟨D,R,⟨fun c => ?_,fun c => ?_,?_,?_⟩,he,hr⟩
  · rw [he,derivative_C,map_zero]
  · refine ⟨Differential.deriv c,?_⟩
    rw [hr,Differential.implicitDeriv_C]
  · rw [he,derivative_X,map_one]
  · rw [hr,Differential.implicitDeriv_X,map_zero]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B L : Type*} [CommRing A] [CommRing B] [Field L]
variable {a b c d q : A[X]} {h : A →+* L} {m n : ℕ}
def arrow (x y z t : A) : A[X] := form x y z + C t * X^3
def cubic (a b c d : A[X]) : Polynomial (A[X]) :=
  a.map C + b.map C * C X + c.map C * C (X^2) + d.map C * C (X^3)
def output (m n : ℕ) (q a b c d : A[X]) : A[X] :=
  resultant (q.map C) (cubic a b c d) m n
theorem cubic_le (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    (cubic a b c d).natDegree ≤ n := by
  have h (p : A[X]) (s : A[X]) (hp : p.natDegree ≤ n) :
      (p.map C * C s).natDegree ≤ n :=
    (natDegree_mul_C_le ..).trans (natDegree_map_le.trans hp)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_map_le.trans ha) (h _ _ hb)) (h _ _ hc)) (h _ _ hd)
theorem cube_map (ψ : A →+* B) (p : A[X]) :
    (p.map C).map (mapRingHom ψ) = (p.map ψ).map C := by
  rw [Polynomial.map_map,Polynomial.map_map]
  have he : (mapRingHom ψ).comp C = (C (R:=B)).comp ψ := by
    apply RingHom.ext
    exact fun x => map_C ψ
  rw [he]
theorem cubic_map (ψ : A →+* B) :
    (cubic a b c d).map (mapRingHom ψ) =
      cubic (a.map ψ) (b.map ψ) (c.map ψ) (d.map ψ) := by
  simp only [cubic,Polynomial.map_add,Polynomial.map_mul,cube_map,map_C,
    coe_mapRingHom,Polynomial.map_pow,Polynomial.map_X]
theorem output_map (ψ : A →+* B) :
    (output m n q a b c d).map ψ =
      output m n (q.map ψ) (a.map ψ) (b.map ψ) (c.map ψ) (d.map ψ) := by
  unfold output
  rw [← coe_mapRingHom,← resultant_map_map,cube_map,cubic_map]
  rfl
theorem cubic_eval (x : A) :
    (cubic a b c d).eval (C x) =
      arrow (a.eval x) (b.eval x) (c.eval x) (d.eval x) := by
  unfold cubic arrow form
  simp only [eval_add,eval_mul,eval_C,eval_map,eval₂_hom]
theorem output_product {q a b c d : L[X]}
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) (hs : q.Splits) :
    output q.natDegree n q a b c d =
      C (q.leadingCoeff^n) *
      (q.roots.map fun y => arrow (a.eval y) (b.eval y) (c.eval y) (d.eval y)).prod := by
  have he := resultant_eq_prod_eval _ _ _ (cubic_le ha hb hc hd) (hs.map C)
  rw [natDegree_map_eq_of_injective C_injective,
    leadingCoeff_map_of_injective C_injective,hs.roots_map,
    Multiset.map_map] at he
  rw [output,he,map_pow]
  congr 2
  exact Multiset.map_congr rfl (fun y hy => cubic_eval y)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B]
variable {d : Derivation ℤ A A} {e : Derivation ℤ B B}
variable {ψ : A →+* B}
def byCoeff (d : Derivation ℤ A A) : Derivation ℤ A[X] A[X] :=
  letI : Differential A := ⟨d⟩
  Differential.mapCoeffs
def speed (A : Type*) [CommRing A] : Derivation ℤ A[X] A[X] :=
  derivative'.restrictScalars ℤ
theorem speed_eq (q : A[X]) : speed A q = derivative q := rfl
theorem byCoeff_at (d : Derivation ℤ A A) (q : A[X]) (i : ℕ) :
    (byCoeff d q).coeff i = d (q.coeff i) := rfl
theorem byCoeff_le (d : Derivation ℤ A A) (q : A[X]) :
    (byCoeff d q).natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [byCoeff_at,coeff_eq_zero_of_natDegree_lt hi,map_zero]
theorem byCoeff_commute (hd : ∀ a, e (ψ a) = ψ (d a)) (q : A[X]) :
    byCoeff e (q.map ψ) = (byCoeff d q).map ψ := by
  ext i
  rw [byCoeff_at,coeff_map,coeff_map,byCoeff_at,hd]
theorem rule [Algebra A B] (hd : ∀ a, e (algebraMap A B a) = algebraMap A B (d a))
    (q : A[X]) (x : B) :
    e (eval x (q.map (algebraMap A B))) =
      eval x ((byCoeff d q).map (algebraMap A B)) +
      eval x ((derivative q).map (algebraMap A B)) * e x := by
  letI : Differential A := ⟨d⟩
  letI : Differential B := ⟨e⟩
  have : DifferentialAlgebra A B := ⟨hd⟩
  simp only [eval_map,← aeval_def]
  exact Differential.deriv_aeval_eq x q
theorem rule_root [Algebra A B] (hd : ∀ a, e (algebraMap A B a) = algebraMap A B (d a))
    {q : A[X]} {x : B} (hx : eval x (q.map (algebraMap A B)) = 0) :
    eval x ((byCoeff d q).map (algebraMap A B)) +
      eval x ((derivative q).map (algebraMap A B)) * e x = 0 := by
  rw [← rule hd,hx,map_zero]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B L : Type*} [CommRing A] [CommRing B] [Field L]
variable {a b c d q : A[X]} {h : A →+* L} {m n : ℕ}
def probe (m n : ℕ) (l u : A) (q a b c : A[X]) : A[X] :=
  output m n q ((X - C u)*a) (C l*b) (C l*a) c
theorem probe_map (ψ : A →+* B) {l u : A} :
    (probe m n l u q a b c).map ψ =
      probe m n (ψ l) (ψ u) (q.map ψ) (a.map ψ) (b.map ψ) (c.map ψ) := by
  simp only [probe,output_map,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C]
theorem probe_product (l u : A)
    (he : q.natDegree = m) (hh : Function.Injective h)
    (ha : a.natDegree < n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hs : (q.map h).Splits) :
    (probe m n l u q a b c).map h =
      C ((q.map h).leadingCoeff^n) *
      ((q.map h).roots.map fun y => arrow
        ((y - h u) * eval y (a.map h)) (h l * eval y (b.map h))
        (h l * eval y (a.map h)) (eval y (c.map h))).prod := by
  have hx : ((X - C (h u)) * a.map h).natDegree ≤ n := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_sub_C, natDegree_map_eq_of_injective hh]
    omega
  have hy : (C (h l) * b.map h).natDegree ≤ n :=
    (natDegree_C_mul_le ..).trans (natDegree_map_le.trans hb)
  have hz : (C (h l) * a.map h).natDegree ≤ n :=
    (natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha.le)
  rw [probe_map,probe,← he,← natDegree_map_eq_of_injective hh q,
    output_product hx hy hz (natDegree_map_le.trans hc) hs]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
theorem arrow_zero (x y z : A) : arrow x y z 0 = form x y z := by
  rw [arrow,map_zero,zero_mul,add_zero]
end Koala73.Polar
end
end
end GroupLegacyPart086

section GroupLegacyPart087
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
variable {S : Finset F} {U G : F[X]} {q : Polynomial (F[X])} {m : ℕ}
variable [CharP F p] {d : Derivation ℤ F F}
def response (m : ℕ) (l U : F[X]) (q : Polynomial (F[X])) (d : Derivation ℤ F F) :=
  probe m m l U q (derivative q) (byCoeff (speed F) q) (byCoeff (byCoeff d) q)
def bare (m : ℕ) (l U : F[X]) (q : Polynomial (F[X])) :=
  probe m m l U q (derivative q) (byCoeff (speed F) q) 0
def steady (d : Derivation ℤ F F) (S : Finset F) (U : F[X]) : Prop :=
  ∀ i ∈ S, d i = 0 ∧ d (U.eval i) = 0
theorem constant_d (d : Derivation ℤ F F) (x : F) :
    byCoeff d (C x) = C (d x) := by
  letI : Differential F := ⟨d⟩
  exact Differential.mapCoeffs_C x
include K in
theorem common_factor (h : SmallSplit K L p) (hs : (q.map ρ).Splits)
    (he : q.natDegree = m) (hm : 0 < m) (hst : steady d S U)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (hv : ∀ j, G ∣ (bare m (nodes S) U q).coeff j) (i : ℕ) :
    G ∣ (response m (nodes S) U q d).coeff i := by
  letI : Differential F := ⟨d⟩
  obtain ⟨D,R,fr,hD,hR⟩ := build_frame (F:=F) (K:=K) (L:=L)
  have hR' (a : F[X]) : R (ρ a) = ρ (byCoeff d a) := by
    rw [hR,Differential.implicitDeriv,add_apply,smul_apply,smul_eq_mul,zero_mul,add_zero]
    rfl
  have hst' : fixedSites R S U := by
    intro t ht
    rw [hR',hR',constant_d,constant_d,(hst t ht).1,(hst t ht).2,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  let j := derivative q
  let b := byCoeff (speed F) q
  let c := byCoeff (byCoeff d) q
  let read (p : Polynomial (F[X])) (y : L) := eval y (p.map ρ)
  have hj : j.natDegree < m := (natDegree_derivative_lt
    (show q.natDegree ≠ 0 by omega)).trans_eq he
  have hb : b.natDegree ≤ m := (byCoeff_le _ _).trans_eq he
  have hc : c.natDegree ≤ m := (byCoeff_le _ _).trans_eq he
  refine polar h hn hd fr hst' (q.map ρ).roots ((q.map ρ).leadingCoeff ^ m)
    (read j) (read b) (read c) ?_ ?_ ?_ ?_ hv i
  · intro y hy
    exact rule_root (d:=speed F) hD (isRoot_of_mem_roots hy)
  · intro y hy
    exact rule_root hR' (isRoot_of_mem_roots hy)
  · have hu := probe_product (nodes S) U he (inj_base K) hj hb
      (show (0 : Polynomial (F[X])).natDegree ≤ m by simp) hs
    simp only [Polynomial.map_zero,eval_zero,arrow_zero] at hu
    exact hu
  · exact probe_product (nodes S) U he (inj_base K) hj hb hc hs
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
variable {F : Type u} [Field F] [Algebra.EssFiniteType ℤ F[X]]
variable {S : Finset F} {U G : F[X]} {q : Polynomial (F[X])} {m p : ℕ}
variable [CharP F p] {d : Derivation ℤ F F}
local notation "κ" => FractionRing (F[X])
local notation "η" => algebraMap F[X] (FractionRing (F[X]))
theorem universal (hh : m < p)
    (hq : (q.map η).Separable) (he : q.natDegree = m) (hm : 0 < m) (hst : steady d S U)
    (hn : G ≠ 0) (hd : G.natDegree < p)
    (hv : ∀ j, G ∣ (bare m (nodes S) U q).coeff j) (i : ℕ) :
    G ∣ (response m (nodes S) U q d).coeff i := by
  let L := (q.map η).SplittingField
  have : IsScalarTower F[X] κ L := by infer_instance
  have : IsGalois κ L := IsGalois.of_separable_splitting_field hq
  have hs : (q.map (algebraMap F[X] L)).Splits := by
    rw [IsScalarTower.algebraMap_eq F[X] κ L,← Polynomial.map_map]
    exact SplittingField.splits _
  have hl : SmallSplit κ L p := by
    refine ⟨q.map η,?_,inferInstance⟩
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective F[X] κ),he]
    exact hh
  exact common_factor hl hs he hm hst hn hd hv i
end Koala73.Polar
end
end
end GroupLegacyPart087

section GroupLegacyPart088
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
local notation "ι" => algebraMap A L
variable {P Q U V : L[X]} {c : L}
omit [IsDomain A] [IsFractionRing A L] in
theorem back (x y z t : L) : dominates A (arrow x y z t) (arrow x y z 0) := by
  intro a ha i
  rw [arrow_zero,form]
  by_cases hi : i = 3
  · rw [hi]
    simp [coeff_mul_X]
  have he := ha i
  rw [arrow,form,coeff_add,coeff_C_mul_X_pow,ite_eq_right hi,add_zero] at he
  exact he
omit [IsDomain A] [IsFractionRing A L] in
theorem last_w (x y z t : L) : dominates A (arrow x y z t) (C t) := by
  intro a ha i
  have ht : a*t ∈ (ι).range := by
    have he := ha 3
    simp only [arrow,form,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_mul_X,
      Nat.reduceEqDiff,ite_true,ite_false,zero_add,add_zero] at he
    exact he
  rw [coeff_C]
  split
  · exact ht
  rw [mul_zero]
  exact Subring.zero_mem _
section Base
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {a b c r q : Polynomial (F[X])} {x y z t G : F[X]} {n : ℕ}
theorem swap_tail [Algebra.EssFiniteType ℤ F[X]]
    (hs : (q.map η).Separable)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hr : r.natDegree ≤ n)
    (hn : G ≠ 0)
    (hd : ∀ i, G ∣ (arrow x y z t * output q.natDegree n q a b c r).coeff i)
    (j : ℕ) : G ∣ (C t * output q.natDegree n q a b c 0).coeff j := by
  let K := FractionRing F[X]
  let M := (q.map η).SplittingField
  have : IsGalois K M := IsGalois.of_separable_splitting_field hs
  let ψ := algebraMap F[X] M
  have hi : Function.Injective ψ := inj_base K
  have hsp : (q.map ψ).Splits := by
    unfold ψ
    rw [IsScalarTower.algebraMap_eq F[X] K M,← Polynomial.map_map]
    exact SplittingField.splits _
  apply global_factor (K:=K) (L:=M) hn hd _ j
  intro O _ _ _ _ _ _ _ _ _
  letI : NormalizedGCDMonoid O := Classical.arbitrary _
  have ee : (arrow x y z t).map ψ = arrow (ψ x) (ψ y) (ψ z) (ψ t) := by
    simp only [arrow,form,Polynomial.map_add,Polynomial.map_mul,map_C,
      Polynomial.map_pow,Polynomial.map_X]
  rw [Polynomial.map_mul,Polynomial.map_mul,ee,map_C]
  apply (last_w (A:=O) (ψ x) (ψ y) (ψ z) (ψ t)).mul
  have hh (p : Polynomial F[X]) (h : p.natDegree ≤ n) :
      (output q.natDegree n q a b c p).map ψ =
        C ((q.map ψ).leadingCoeff^n) * ((q.map ψ).roots.map fun u =>
        arrow (eval u (a.map ψ)) (eval u (b.map ψ))
          (eval u (c.map ψ)) (eval u (p.map ψ))).prod := by
    rw [output_map,← natDegree_map_eq_of_injective hi q]
    exact output_product (natDegree_map_le.trans ha) (natDegree_map_le.trans hb)
      (natDegree_map_le.trans hc) (natDegree_map_le.trans h) hsp
  rw [hh _ hr,hh _ (by simp)]
  apply (dominates.refl _ _).mul
  apply dominates.list
  intro u _
  simp only [Polynomial.map_zero,eval_zero]
  exact back _ _ _ _
end Base
end Koala73.Polar
end
end
end GroupLegacyPart088

section GroupLegacyPart089
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B L : Type*} [CommRing A] [CommRing B] [Field L]
variable {a b c d q : A[X]} {h : A →+* L} {m n : ℕ}
variable [IsDomain A] {f : A} {v : A[X]}
theorem extract (he : q.natDegree = m) (hv : q = (X - C f) * v)
    (hn : q ≠ 0) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    output m n q a b c d =
    arrow (a.eval f) (b.eval f) (c.eval f) (d.eval f) *
      output v.natDegree n v a b c d := by
  have hne : v ≠ 0 := by intro h; rw [h,mul_zero] at hv;exact hn hv
  rw [hv,natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at he
  rw [output,output,hv,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    map_C,← he]
  have hh := resultant_mul_left (X - C (C f)) (v.map C) (cubic a b c d) n
    (cubic_le ha hb hc hd)
  rw [natDegree_X_sub_C,natDegree_map_eq_of_injective C_injective,
    resultant_X_sub_C_left _ _ _ (cubic_le ha hb hc hd),cubic_eval] at hh
  exact hh
section Base
variable {F : Type*} [Field F] [Algebra.EssFiniteType ℤ F[X]]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {a b c d q : Polynomial (F[X])} {f G : F[X]}
theorem detect
    (he : q.natDegree = m) (hn : q ≠ 0) (hs : (q.map η).Separable)
    (hf : q.eval f = 0)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n)
    (hg : G ≠ 0)
    (hp : ∀ i, G ∣ (output m n q a b c d).coeff i) :
    ∃ T : Polynomial (F[X]), output m n q a b c 0 =
      form (a.eval f) (b.eval f) (c.eval f) * T ∧ G ∣ d.eval f * T.content := by
  obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr (show q.IsRoot f from hf)
  refine ⟨output v.natDegree n v a b c 0,?_,?_⟩
  · rw [extract he hv hn ha hb hc (show (0 : Polynomial F[X]).natDegree ≤ n by simp),
      eval_zero,arrow_zero]
  have hsv : (v.map η).Separable := by
    rw [hv,Polynomial.map_mul] at hs
    exact hs.of_dvd (dvd_mul_left ..)
  rw [extract he hv hn ha hb hc hd] at hp
  have hx := swap_tail hsv ha hb hc hd hg hp
  have h0 := dvd_content_iff_C_dvd.mpr ((C_dvd_iff_dvd_coeff ..).mpr hx)
  rw [content_C_mul] at h0
  exact h0.trans (mul_dvd_mul (by simp) (dvd_refl _))
end Base
end Koala73.Polar
end
end
end GroupLegacyPart089

section GroupLegacyPart090
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {m n d : ℕ} {U G f : F[X]} {q P r : Polynomial F[X]} {S H : Finset F}
theorem nodes_ne (S : Finset F) : nodes S ≠ 0 := (monic_prod_X_sub_C id S).ne_zero
theorem nodes_deg (S : Finset F) : (nodes S).natDegree = S.card := by
  unfold nodes
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
  simp
theorem vanishes (hh : ∀ x ∈ H, f.eval x = 0) : nodes H ∣ f := by
  induction H using Finset.induction_on generalizing f with
  | empty => simp [nodes]
  | @insert i H hi ih =>
    obtain ⟨a,rfl⟩ := dvd_iff_isRoot.mpr (show f.IsRoot i from hh i (mem_insert_self ..))
    unfold nodes
    rw [prod_insert hi]
    apply mul_dvd_mul (dvd_refl _)
    apply ih
    intro y hy
    have he := hh y (mem_insert_of_mem hy)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hi))
theorem root_chain (hf : q.eval f = 0) :
    (byCoeff (speed F) q).eval f + (derivative q).eval f * derivative f = 0 := by
  have he (p : F[X]) : speed F ((algebraMap F[X] F[X]) p) =
      (algebraMap F[X] F[X]) (speed F p) := rfl
  have hz : eval f (q.map (algebraMap F[X] F[X])) = 0 := by
    simpa only [Algebra.algebraMap_self,Polynomial.map_id] using hf
  simpa only [Algebra.algebraMap_self,Polynomial.map_id,speed_eq] using rule_root he hz
theorem form_dvd {a b c t : F[X]} (ha : t ∣ a) (hb : t ∣ b) (hc : t ∣ c) :
    t ∣ (form a b c).content := by
  apply dvd_content_iff_C_dvd.mpr
  exact dvd_add (dvd_add (_root_.map_dvd C ha)
    (dvd_mul_of_dvd_left (_root_.map_dvd C hb) X)) (dvd_mul_of_dvd_left (_root_.map_dvd C hc) _)
theorem hit_divides (hh : H ⊆ S)
    (hu : ∀ x ∈ H, f.eval x = U.eval x) (hf : q.eval f = 0) :
    nodes H * (derivative q).eval f ∣
    (form (eval f ((X - C U) * derivative q))
      (eval f (C (nodes S) * byCoeff (speed F) q))
      (eval f (C (nodes S) * derivative q))).content := by
  have hm : nodes H ∣ f - U := vanishes fun x hx => by rw [eval_sub,hu x hx,sub_self]
  have hp : nodes H ∣ nodes S := prod_dvd_prod_of_subset _ _ _ hh
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,eval_mul,eval_C,
    eq_neg_of_add_eq_zero_left (root_chain hf)]
  exact form_dvd (mul_dvd_mul hm (dvd_refl _))
    (mul_dvd_mul hp (dvd_neg.mpr (dvd_mul_right ..))) (mul_dvd_mul hp (dvd_refl _))
end Koala73.Polar
end
end
end GroupLegacyPart090

section GroupLegacyPart091
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {m n d : ℕ} {U G f : F[X]} {q P r : Polynomial F[X]} {S H : Finset F}
theorem meter {t h u : F[X]} {B T : Polynomial F[X]}
    (hg : G ≠ 0) (hp : P ≠ 0)
    (he : C G * P = B * T)
    (hh : t*h ∣ B.content)
    (hc : G ∣ u*T.content)
    (hu : u ≠ 0) (hd : u.natDegree ≤ h.natDegree + d) :
    t.natDegree ≤ P.content.natDegree + d := by
  have hx : B ≠ 0 ∧ T ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [← he]
    exact mul_ne_zero (C_ne_zero.mpr hg) hp
  have hB := mt content_eq_zero_iff.mp hx.1
  have hT := mt content_eq_zero_iff.mp hx.2
  have hP := mt content_eq_zero_iff.mp hp
  have ht : t*h ≠ 0 := ne_zero_of_dvd_ne_zero hB hh
  have h1 := natDegree_le_of_dvd hh hB
  have h2 := natDegree_le_of_dvd hc (mul_ne_zero hu hT)
  rw [natDegree_mul (mul_ne_zero_iff.mp ht).1 (mul_ne_zero_iff.mp ht).2] at h1
  rw [natDegree_mul hu hT] at h2
  have h3 := congrArg (fun x : Polynomial (F[X]) => x.content.natDegree) he
  rw [content_C_mul,content_mul,natDegree_mul hB hT,
    natDegree_mul (by simpa using hg : normalize G ≠ 0) hP,natDegree_normalize] at h3
  omega
end Koala73.Polar
end
end
end GroupLegacyPart091

section GroupLegacyPart092
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap F[X] (FractionRing F[X])
variable {m n d : ℕ} {U G f : F[X]} {q P r : Polynomial F[X]} {S H : Finset F}
theorem charge_one [Algebra.EssFiniteType ℤ F[X]]
    (he : q.natDegree = m) (hm : 0 < m) (hs : (q.map η).Separable)
    (hh : H ⊆ S) (hu : ∀ x ∈ H, f.eval x = U.eval x) (hf : q.eval f = 0)
    (hr : r.natDegree ≤ m) (hn : r.eval f ≠ 0)
    (hd : (r.eval f).natDegree ≤ ((derivative q).eval f).natDegree + d)
    (hg : G ≠ 0) (hp : P ≠ 0)
    (h0 : bare m (nodes S) U q = C G * P)
    (h1 : ∀ i, G ∣ (probe m m (nodes S) U q (derivative q) (byCoeff (speed F) q) r).coeff i) :
    H.card ≤ P.content.natDegree + d := by
  have hq : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at he
    omega
  have hj : (derivative q).natDegree < m :=
    (natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)).trans_eq he
  have ha : ((X - C U)*derivative q).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega
  have hb : (C (nodes S)*byCoeff (speed F) q).natDegree ≤ m :=
    (natDegree_C_mul_le ..).trans ((byCoeff_le ..).trans_eq he)
  have hc : (C (nodes S)*derivative q).natDegree ≤ m :=
    (natDegree_C_mul_le ..).trans hj.le
  obtain ⟨T,hT,ht⟩ := detect he hq hs hf ha hb hc hr hg h1
  rw [← nodes_deg H]
  exact meter hg hp (h0.symm.trans hT) (hit_divides hh hu hf) ht hn hd
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {a b : A} {e h m n : ℕ}
structure Size (A : Type*) [CommRing A] where
  ok : A → ℕ → Prop
  up : ∀ {a e h}, ok a e → e ≤ h → ok a h
  zero : ∀ e, ok 0 e
  one : ok 1 0
  add : ∀ {a b e}, ok a e → ok b e → ok (a+b) e
  neg : ∀ {a e}, ok a e → ok (-a) e
  mul : ∀ {a b e h}, ok a e → ok b h → ok (a*b) (e+h)
namespace Size
variable (d : Size A)
theorem sum_ok {I : Type*} {s : Finset I} {f : I → A}
    (h : ∀ i ∈ s, d.ok (f i) e) : d.ok (∑ i ∈ s, f i) e := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact d.zero e
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact d.add (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem prod_ok {I : Type*} {s : Finset I} {f : I → A}
    (h : ∀ i ∈ s, d.ok (f i) e) : d.ok (∏ i ∈ s, f i) (s.card*e) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,zero_mul]; exact d.one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact d.mul (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))
def lift : Size A[X] where
  ok q E := ∀ i, d.ok (q.coeff i) E
  up hp hh i := d.up (hp i) hh
  zero E i := by rw [coeff_zero]; exact d.zero _
  one i := by rw [coeff_one]; split; exact d.one; exact d.zero _
  add hp hq i := by rw [coeff_add]; exact d.add (hp i) (hq i)
  neg hp i := by rw [coeff_neg]; exact d.neg (hp i)
  mul hp hq i := by
    rw [coeff_mul]
    apply d.sum_ok
    exact fun j _ => d.mul (hp _) (hq _)
def deg (A : Type*) [CommRing A] : Size A[X] where
  ok q E := q.natDegree ≤ E
  up hp hh := hp.trans hh
  zero E := by simp
  one := by simp
  add := natDegree_add_le_of_degree_le
  neg hp := by rw [natDegree_neg]; exact hp
  mul hp hq := natDegree_mul_le.trans (Nat.add_le_add hp hq)
theorem res {q r : A[X]} (m n : ℕ) (hq : d.lift.ok q e) (hr : d.lift.ok r h) :
    d.ok (resultant q r m n) (m*h+n*e) := by
  let M := q.sylvester r m n
  have hl (i : Fin (m + n)) (l : Fin m) : d.ok (M i (l.castAdd n)) h := by
    simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply hr
    · apply d.zero
  have hu (i : Fin (m + n)) (l : Fin n) : d.ok (M i (l.natAdd m)) e := by
    simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply hq
    · apply d.zero
  change d.ok M.det _
  rw [Matrix.det_apply]
  apply d.sum_ok
  intro π _
  have hp : d.ok (∏ i, M (π i) i) (m*h+n*e) := by
    rw [Fin.prod_univ_add]
    apply d.mul
    · simpa only [card_univ,Fintype.card_fin] using
        d.prod_ok (s:=univ) (f:=fun l : Fin m => M (π (l.castAdd n)) (l.castAdd n))
          (fun l _ => hl _ l)
    · simpa only [card_univ,Fintype.card_fin] using
        d.prod_ok (s:=univ) (f:=fun l : Fin n => M (π (l.natAdd m)) (l.natAdd m))
          (fun l _ => hu _ l)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh | hh
  · simpa [hh] using hp
  · simpa [hh] using d.neg hp
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Size
variable {A : Type*} [CommRing A] {e h m n : ℕ}
    {a b c q : A[X]} {l U : A} (d : Size A)
theorem c_ok {v : A} (hv : d.ok v h) : d.lift.ok (C v) h := by
  intro j
  rw [coeff_C]
  split
  · exact hv
  exact d.zero _
theorem x_ok (h : ℕ) : d.lift.ok X h := by
  intro j
  rw [coeff_X]
  split
  · exact d.up d.one (Nat.zero_le _)
  exact d.zero _
theorem xp_ok (n : ℕ) : d.lift.ok (X^n) 0 := by
  intro j
  rw [coeff_X_pow]
  split
  · exact d.one
  exact d.zero _
theorem cast_ok (n : ℕ) : d.ok n 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; apply d.zero
  | succ n ih => rw [Nat.cast_succ]; exact d.add ih d.one
theorem der_ok (hq : d.lift.ok q e) : d.lift.ok (derivative q) e := by
  intro j
  rw [coeff_derivative]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_zero] using d.mul (hq (j+1)) (d.cast_ok (j+1))
theorem poly_ok (hq : d.lift.ok q e) : d.lift.lift.ok (q.map C) e := by
  intro j
  rw [coeff_map]
  exact d.c_ok (hq j)
theorem prod_ok_xp (hq : d.lift.ok q e) (i : ℕ) :
    d.lift.lift.ok (q.map C * C (X^i)) e :=
  d.lift.lift.mul (d.poly_ok hq) (d.lift.c_ok (d.xp_ok i))
theorem box (ha : d.lift.ok a e) (hb : d.lift.ok b e)
    (hc : d.lift.ok c e) :
    d.lift.lift.ok (cubic a b c 0) e := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero]
  apply d.lift.lift.add _ (d.prod_ok_xp hc 2)
  apply d.lift.lift.add (d.poly_ok ha)
  simpa only [pow_one] using d.prod_ok_xp hb 1
theorem box_probe (m : ℕ) (hl : d.ok l h) (hu : d.ok U h)
    (hq : d.lift.ok q e) (ha : d.lift.ok a e) (hb : d.lift.ok b e) :
    d.lift.ok (probe m m l U q a b 0) (m*(h+e)+m*e) := by
  apply d.lift.res m m (d.poly_ok hq)
  apply d.box
  · rw [sub_eq_add_neg]
    exact d.lift.mul (d.lift.add (d.x_ok h) (d.lift.neg (d.c_ok hu))) ha
  · exact d.lift.mul (d.c_ok hl) hb
  · exact d.lift.mul (d.c_ok hl) ha
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [CommRing L] {m e H n : ℕ}
    {q : Polynomial (Polynomial A)} {l U : Polynomial A}
def seed (m : ℕ) (l U : A[X]) (q : Polynomial (Polynomial A)) :=
  probe m m l U q (derivative q) (byCoeff (speed A) q) 0
def extra (m : ℕ) (l U : A[X]) (q : Polynomial (Polynomial A)) (d : Derivation ℤ A A) :=
  probe m m l U q (derivative q) (byCoeff (speed A) q) (byCoeff (byCoeff d) q)
theorem seed_deg {q : Polynomial (Polynomial A)}
    (hl : l.natDegree ≤ n) (hu : U.natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ e) :
    ∀ i, ((seed m l U q).coeff i).natDegree ≤ m*(n+e)+m*e := by
  apply (Size.deg A).box_probe m hl hu hq ((Size.deg A).der_ok hq)
  intro i
  rw [byCoeff_at,speed_eq]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hq i))
theorem seed_height (d : Size A) (hl : d.lift.ok l 0) (hu : d.lift.ok U 0)
    (hq : d.lift.lift.ok q H) : d.lift.lift.ok (seed m l U q) (2*m*H) := by
  have hb : d.lift.lift.ok (byCoeff (speed A) q) H := by
    intro i
    rw [byCoeff_at,speed_eq]
    exact d.der_ok (hq i)
  have h := d.lift.box_probe m hl hu hq (d.lift.der_ok hq) hb
  rw [zero_add,← two_mul,← mul_assoc] at h
  exact h
theorem box_width [Nontrivial A] (a b c : A[X]) :
    (Size.deg A).lift.ok (cubic a b c 0) 2 := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero]
  intro i
  rw [coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,coeff_map,coeff_map,coeff_map]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le ..).trans (by simp)
  exact (natDegree_C_mul_le ..).trans (by simp)
theorem seed_width [Nontrivial A] : (seed m l U q).natDegree ≤ 2*m := by
  have hq : (Size.deg A[X]).lift.ok (q.map C) 0 := by
    intro i
    rw [coeff_map]
    exact (natDegree_C _).le
  rw [mul_comm,← Nat.add_zero (m*2),← Nat.mul_zero m]
  apply (Size.deg A[X]).res m m hq
  apply box_width
theorem seed_map (ψ : A →+* L) : (seed m l U q).map (mapRingHom ψ) =
    seed m (l.map ψ) (U.map ψ) (q.map (mapRingHom ψ)) := by
  have hd (p : A[X]) : speed L (mapRingHom ψ p) = mapRingHom ψ (speed A p) := by
    rw [speed_eq,speed_eq,coe_mapRingHom,derivative_map]
  rw [seed,seed,probe_map,byCoeff_commute hd,derivative_map,Polynomial.map_zero]
  rfl
theorem extra_map (ψ : A →+* L) {d : Derivation ℤ A A} {D : Derivation ℤ L L}
    (hd : ∀ a, D (ψ a) = ψ (d a)) : (extra m l U q d).map (mapRingHom ψ) =
    extra m (l.map ψ) (U.map ψ) (q.map (mapRingHom ψ)) D := by
  have hs (p : A[X]) : speed L (mapRingHom ψ p) = mapRingHom ψ (speed A p) := by
    rw [speed_eq,speed_eq,coe_mapRingHom,derivative_map]
  have hv (p : A[X]) : byCoeff D (mapRingHom ψ p) = mapRingHom ψ (byCoeff d p) :=
    byCoeff_commute hd p
  rw [extra,extra,probe_map,byCoeff_commute hs,derivative_map,byCoeff_commute hv]
  rfl
end Koala73.Polar
end
end
end GroupLegacyPart092

section GroupLegacyPart093
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S H : Finset F}
    {m d : ℕ} {q : Polynomial (Polynomial F)} {l U : F[X]}
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
theorem arrow_ne {x y z t : F} (hz : z ≠ 0) : arrow x y z t ≠ 0 := by
  intro hh
  have he := congrArg (fun p : F[X] => p.coeff 2) hh
  simp [arrow,form,coeff_mul_X] at he
  exact hz he
theorem seed_active {A L : Type*} [CommRing A] [Field L] {q : Polynomial (Polynomial A)}
    {l U : A[X]} (φ : A[X] →+* L) (hi : Function.Injective φ)
    (hs : (q.map φ).Separable) (ht : (q.map φ).Splits)
    (he : q.natDegree = m) (hm : 0 < m) (hl : l ≠ 0) :
    seed m l U q ≠ 0 := by
  intro hn
  have hj := (natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)).trans_eq he
  have hk := (byCoeff_le (speed A) q).trans_eq he
  have h := probe_product l U he hi hj hk
    (show (0 : Polynomial (Polynomial A)).natDegree ≤ m by simp) ht
  rw [← seed,hn,Polynomial.map_zero] at h
  apply (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero m
    (leadingCoeff_ne_zero.mpr hs.ne_zero))) ?_) h.symm
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨y,hy,hyz⟩ := Multiset.mem_map.mp hz
  apply arrow_ne _ hyz
  apply mul_ne_zero (fun h0 => hl (hi (h0.trans (map_zero φ).symm)))
  rw [← derivative_map]
  have hx : eval y (q.map φ) = 0 := isRoot_of_mem_roots hy
  exact hs.aeval_derivative_ne_zero (x:=y) hx
theorem seed_ne (he : q.natDegree = m) (hm : 0 < m) (hl : l ≠ 0)
    (hs : (q.map η).Separable) : seed m l U q ≠ 0 := by
  let L := (q.map η).SplittingField
  let ρ := algebraMap (FractionRing F[X]) L
  have hi := ρ.injective.comp (IsFractionRing.injective F[X] (FractionRing F[X]))
  apply seed_active (ρ.comp η) hi _ _ he hm hl
  · rw [← Polynomial.map_map]
    exact hs.map
  rw [← Polynomial.map_map]
  exact SplittingField.splits _
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A L : Type*} [CommRing A] [Field L] {m : ℕ} {q r : A[X]}
theorem padded_test {q r : L[X]} (he : q.natDegree = m) (hm : 0 < m)
    (hr : r.natDegree ≤ m) : resultant q r m m ≠ 0 ↔ IsCoprime q r := by
  have hn : q ≠ 0 := by intro h; rw [h,natDegree_zero] at he;omega
  have h := resultant_add_right_deg q r m r.natDegree (m-r.natDegree) le_rfl
  rw [Nat.add_sub_of_le hr] at h
  rw [h,← he,coeff_natDegree,mul_ne_zero_iff]
  exact ⟨fun hx => of_not_not (fun hh => hx.2 (resultant_eq_zero_iff.mpr ⟨.inl hn,hh⟩)),
    fun hc => ⟨pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn),resultant_ne_zero q r hc⟩⟩
theorem via_map (φ : A →+* L) (hi : Function.Injective φ)
    (he : q.natDegree = m) (hm : 0 < m) (hr : r.natDegree ≤ m) :
    resultant q r m m ≠ 0 ↔ IsCoprime (q.map φ) (r.map φ) := by
  rw [← padded_test ((natDegree_map_eq_of_injective hi q).trans he) hm (natDegree_map_le.trans hr),
    resultant_map_map,ne_eq,ne_eq,map_eq_zero_iff _ hi]
theorem sep_test (φ : A →+* L) (hi : Function.Injective φ)
    (he : q.natDegree = m) (hm : 0 < m) :
    resultant q (derivative q) m m ≠ 0 ↔ (q.map φ).Separable := by
  have hr : (derivative q).natDegree ≤ m :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans_eq he)
  rw [via_map φ hi he hm hr,← derivative_map]
  rfl
theorem eval_ne_in {q r : L[X]} {x : L} (hc : IsCoprime q r) (hf : q.eval x = 0) :
    r.eval x ≠ 0 := by
  intro h
  obtain ⟨u,v,hu⟩ := hc
  apply zero_ne_one (α:=L)
  have ht := congrArg (eval x) hu
  rwa [eval_add,eval_mul,eval_mul,hf,h,mul_zero,mul_zero,add_zero,eval_one] at ht
theorem eval_ne_test (φ : A →+* L) (hi : Function.Injective φ)
    (he : q.natDegree = m) (hm : 0 < m) (hr : r.natDegree ≤ m)
    (hc : resultant q r m m ≠ 0) {x : A} (hx : q.eval x = 0) : r.eval x ≠ 0 := by
  have hv := (via_map φ hi he hm hr).mp hc
  have ht : (q.map φ).eval (φ x) = 0 := by rw [eval_map,eval₂_at_apply,hx,map_zero]
  have hh := eval_ne_in hv ht
  rw [eval_map,eval₂_at_apply,ne_eq,map_eq_zero_iff _ hi] at hh
  exact hh
end Koala73.Polar
end
end
end GroupLegacyPart093

section GroupLegacyPart094
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S H : Finset F}
    {m d : ℕ} {q : Polynomial (Polynomial F)} {l U : F[X]}
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
theorem nodes_map {L : Type*} [Field L] (ι : F →+* L) :
    (nodes S).map ι = nodes (S.image ι) := by
  rw [nodes,nodes,Polynomial.map_prod,prod_image ι.injective.injOn]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub,Polynomial.map_X,map_C]
theorem fixed_lift {L : Type*} [Field L] {D : Derivation ℤ L L} {ι : F →+* L}
    (h : ∀ x, D (ι x) = 0) :
    steady D (S.image ι) (U.map ι) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rw [eval_map,eval₂_at_apply]
  exact ⟨h _,h _⟩
theorem fixed_desc (f : F[X]) (z : F) : (f.map C).map (evalRingHom z) = f := by
  rw [Polynomial.map_map]
  have hh : (evalRingHom z).comp C = RingHom.id F := by
    apply RingHom.ext
    exact fun a => eval_C
  rw [hh,Polynomial.map_id]
theorem constant_height (f : F[X]) : (Size.deg F).lift.ok (f.map C) 0 := by
  intro i
  rw [coeff_map]
  exact (natDegree_C _).le
theorem has_type [Fintype F] : Algebra.EssFiniteType ℤ (Polynomial F) := by
  have : Module.Finite ℤ F := Module.Finite.of_finite
  exact Algebra.EssFiniteType.comp ℤ F F[X]
theorem has_type_generic [Fintype F] :
    Algebra.EssFiniteType ℤ (Polynomial (FractionRing F[X])) := by
  have := has_type (F:=F)
  have : Algebra.EssFiniteType ℤ (FractionRing F[X]) := by
    have : Algebra.EssFiniteType F[X] (FractionRing F[X]) :=
      .of_isLocalization _ (nonZeroDivisors F[X])
    exact Algebra.EssFiniteType.comp ℤ F[X] (FractionRing F[X])
  exact Algebra.EssFiniteType.comp ℤ (FractionRing F[X]) _
end Koala73.Polar
end
end
end GroupLegacyPart094

section GroupLegacyPart095
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 70000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R L : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R] [Field L] [Algebra R L] [IsFractionRing R L]
local notation "η" => algebraMap R L
local notation "Bi" => Polynomial R
local notation "Aj" => Polynomial (Polynomial R)
local notation "π₁" => (mapRingHom η)
theorem clear_factor {p : L[X]} (hp : p ≠ 0) :
    ∃ q : Bi, q.IsPrimitive ∧ Associated (q.map η) p := by
  let S := nonZeroDivisors R
  let q := IsLocalization.integerNormalization S p
  have hq : q ≠ 0 := fun he => hp (IsFractionRing.integerNormalization_eq_zero_iff.mp he)
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec S p
  have hu : IsUnit (η b) := IsLocalization.map_units L (⟨b,hb⟩ : S)
  have hv : IsUnit (η q.content) := isUnit_iff_ne_zero.mpr (fun he =>
    hq (content_eq_zero_iff.mp ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he)))
  have h' : q.map η = C (η b) * p := by
    change Polynomial.map η (IsLocalization.integerNormalization S p) = _
    rw [h, C_mul',algebraMap_smul]
  rw [eq_C_content_mul_primPart q,Polynomial.map_mul,map_C] at h'
  refine ⟨q.primPart,isPrimitive_primPart _,?_⟩
  apply (associated_mul_unit_right (q.primPart.map η) _ (isUnit_C.mpr hv)).trans
  rw [mul_comm,h',mul_comm]
  exact associated_mul_unit_left p _ (isUnit_C.mpr hu)
theorem primitive_over {P : Aj} (hp : P.IsPrimitive) : (P.map π₁).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at *
  intro p hd
  have hn : (P.map π₁) ≠ 0 := by
    intro hh
    apply (isPrimitive_iff_isUnit_of_C_dvd.mpr hp).ne_zero
    apply Polynomial.map_injective π₁ (Polynomial.map_injective η (IsFractionRing.injective _ _))
    rw [hh,Polynomial.map_zero]
  obtain ⟨q,hq,he⟩ := clear_factor (R:=R) (show p ≠ 0 from fun h =>
    hn (by rw [h,map_zero,zero_dvd_iff] at hd; exact hd))
  have hu : IsUnit q := by
    apply hp
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply hq.dvd_of_fraction_map_dvd_fraction_map (K:=L)
    apply he.dvd_iff_dvd_left.mpr
    have hi := (C_dvd_iff_dvd_coeff _ _).mp hd i
    rw [coeff_map] at hi
    exact hi
  exact he.isUnit_iff.mp (hu.map π₁)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F K : Type*} [Field F] [Fintype F] [Field K]
theorem avoid_roots (ι : F →+* K) (P : Polynomial K[X]) (R : K[X])
    (hp : P.IsPrimitive) (hr : R ≠ 0)
    (h : R.natDegree*P.natDegree < Fintype.card F) :
    ∃ c : F, IsCoprime R (P.eval (C (ι c))) := by
  let L := AlgebraicClosure K
  let ρ := algebraMap K L
  let T := (R.aroots L).toFinset
  let Q := fun x : L => P.map (aeval (R:=K) x).toRingHom
  let U := T.biUnion (fun x => (Q x).roots.toFinset)
  have hU : U.card < (univ.image (ρ.comp ι)).card := by
    rw [card_image_of_injective _ (ρ.comp ι).injective,card_univ]
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) h
    have ht : T.card ≤ R.natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' (R.map ρ)).trans natDegree_map_le)
    apply le_trans _ (Nat.mul_le_mul_right _ ht)
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun x _ => (Multiset.toFinset_card_le _).trans
      ((card_roots' (Q x)).trans natDegree_map_le)
  obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp (mt card_le_card (not_le_of_gt hU))
  obtain ⟨c,_,rfl⟩ := mem_image.mp hw
  refine ⟨c,(isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr ?_⟩
  intro x
  refine or_iff_not_imp_left.mpr fun hrx hx => hn ?_
  have ht : x ∈ T := Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hr,not_not.mp hrx⟩)
  have hnq : Q x ≠ 0 := by
    intro he
    apply minpoly.not_isUnit K x
    apply (isPrimitive_iff_isUnit_of_C_dvd.mp hp)
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply minpoly.dvd
    have hh := congrArg (fun p : L[X] => p.coeff i) he
    dsimp [Q] at hh
    rw [coeff_map] at hh
    exact hh
  refine mem_biUnion.mpr ⟨x,ht,Multiset.mem_toFinset.mpr ((mem_roots hnq).mpr ?_)⟩
  change (Q x).eval (algebraMap K L (ι c)) = 0
  rw [← aeval_C x,show Q x = P.map (aeval (R:=K) x).toRingHom from rfl,eval_map]
  exact (eval₂_at_apply (p:=P) (aeval (R:=K) x).toRingHom (C (ι c))).trans hx
end Koala73.Polar
end
end
end GroupLegacyPart095

section GroupLegacyPart096
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
def specialize (P : Aj) (z : F) : Bi :=
  P.map (mapRingHom (evalRingHom z))
theorem picked_dvd (P : Aj) (z c : F) :
    (specialize P z).content ∣ (P.eval (C (C c))).map (evalRingHom z) := by
  let φ := mapRingHom (evalRingHom z)
  have ht : C (specialize P z).content ∣ specialize P z :=
    (dvd_content_iff_C_dvd).mp dvd_rfl
  have hm := map_dvd (evalRingHom (φ (C (C c)))) ht
  change eval (φ (C (C c))) (C _) ∣ eval (φ (C (C c))) (P.map φ) at hm
  rw [eval_C,eval_map,eval₂_at_apply] at hm
  exact hm
theorem pick_max (hp : P ≠ 0) :
    ∃ j, P.coeff j ≠ 0 ∧ ∀ i, (P.coeff i).natDegree ≤ (P.coeff j).natDegree := by
  obtain ⟨j,hj,h⟩ := exists_max_image P.support (fun i => (P.coeff i).natDegree)
    (support_nonempty.mpr hp)
  refine ⟨j,Polynomial.mem_support_iff.mp hj,fun i => ?_⟩
  by_cases hn : P.coeff i = 0
  · rw [hn,natDegree_zero]; exact Nat.zero_le _
  exact h i (Polynomial.mem_support_iff.mpr hn)
theorem pick_good [Fintype F] {j : ℕ} (hp : P.IsPrimitive) (hr : P.coeff j ≠ 0)
    (hc : (P.coeff j).natDegree * P.natDegree < Fintype.card F) :
    ∃ c : F, IsCoprime ((P.coeff j).map η) ((P.eval (C (C c))).map η) := by
  let L := FractionRing F[X]
  let ι := (η).comp (C : F →+* F[X])
  have hi := IsFractionRing.injective F[X] L
  have hn : (P.coeff j).map η ≠ 0 :=
    fun h => hr (Polynomial.map_injective η hi (h.trans (Polynomial.map_zero η).symm))
  have ht := Nat.mul_le_mul (natDegree_map_le (p:=P.coeff j) (f:=η))
    (natDegree_map_le (p:=P) (f:=π₁))
  obtain ⟨c,hc⟩ := avoid_roots ι (P.map π₁) ((P.coeff j).map η)
    (primitive_over (L:=L) hp) hn (ht.trans_lt hc)
  have he : (P.eval (C (C c))).map η = eval (C (ι c)) (P.map π₁) := by
    rw [eval_map]
    have hι : C (ι c) = π₁ (C (C c)) := by
      change C (η (C c)) = (C (C c)).map η
      rw [Polynomial.map_C]
    rw [hι,eval₂_at_apply]
    rfl
  exact ⟨c,by rw [he]; exact hc⟩
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
theorem Fit.eval_le (h : Fit q E d) (hf : f.natDegree ≤ d) : (q.eval f).natDegree ≤ E := by
  rw [eval_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact natDegree_mul_le.trans
    ((Nat.add_le_add_left (natDegree_pow_le.trans (Nat.mul_le_mul_left i hf)) _).trans
      (h i (Polynomial.mem_support_iff.mp hi)))
theorem Fit.eval_shift (h : Fit q E d) (hf : f.natDegree ≤ d) :
    (shift E d c q).eval (warp d c f) = warp E c (q.eval f) := by
  rw [eval_eq_sum,eval_eq_sum,Polynomial.sum,Polynomial.sum,shift_support,warp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have ht := h i (Polynomial.mem_support_iff.mp hi)
  have hm := warp_mul (c:=c) (h.slice i)
    (natDegree_pow_le (n:=i) (p:=f) |>.trans (Nat.mul_le_mul_left i hf))
  rw [Nat.sub_add_cancel (show i*d ≤ E by omega),warp_pow hf] at hm
  rw [coeff_shift]
  exact hm.symm
theorem Fit.one (h : Fit q E d) :
    (shift E d c q).map (evalRingHom 1) = q.map (evalRingHom (1+c)) := by
  ext i : 2
  rw [coeff_map,coeff_map,coeff_shift,coe_evalRingHom,coe_evalRingHom]
  exact warp_one (h.slice i)
theorem Fit.eval_dy (h : Fit q E d) (hf : f.natDegree ≤ d) :
    (derivative (shift E d c q)).eval (warp d c f) =
      warp (E-d) c ((derivative q).eval f) := by
  rw [shift_dy,h.dy.eval_shift hf]
theorem Fit.top_deg (h : Fit q E d) (hf : f.natDegree ≤ d)
    (hc : ((derivative q).eval f).eval c ≠ 0) :
    E ≤ ((derivative (shift E d c q)).eval (warp d c f)).natDegree + d := by
  rw [h.eval_dy hf]
  apply Nat.sub_le_iff_le_add.mp
  apply le_natDegree_of_ne_zero
  rwa [warp_lead]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
theorem Size.zero_pow (v : Size A) {x : A} (hx : v.ok x 0) (n : ℕ) :
    v.ok (x^n) 0 := by
  induction n with
  | zero => rw [pow_zero]; exact v.one
  | succ n ih => rw [pow_succ]; exact v.mul ih hx
theorem Size.warp_ok (v : Size A) (hc : v.ok c 0) (hf : v.lift.ok f m) :
    v.lift.ok (warp E c f) m := by
  have h : v.lift.ok (taylor c f) m := by
    rw [taylor_apply,comp_eq_sum_left,Polynomial.sum]
    apply v.lift.sum_ok
    intro i _
    exact v.lift.mul (v.c_ok (hf i)) (v.lift.zero_pow (v.lift.add (v.x_ok 0) (v.c_ok hc)) i)
  intro i
  rw [warp,coeff_reflect]
  apply h
theorem Size.shift_ok (v : Size A) (hc : v.ok c 0) (hq : v.lift.lift.ok q m) :
    v.lift.lift.ok (shift E d c q) m := by
  intro i
  rw [coeff_shift]
  exact v.warp_ok hc (hq i)
theorem flat_point {D : Derivation ℤ A A} {x : A} (hx : D x = 0)
    (f : A[X]) : D (evalRingHom x f) = evalRingHom x (byCoeff D f) := by
  have hv := rule (e:=D) (d:=D) (fun a => (rfl : D (algebraMap A A a) = _)) f x
  rw [hx,mul_zero,add_zero,Algebra.algebraMap_self,Polynomial.map_id,Polynomial.map_id] at hv
  exact hv
theorem shift_diff (h : Fit q E d) {D : Derivation ℤ A A} (hc : D c = 0) :
    (byCoeff (byCoeff D) (shift E d c q)).map (evalRingHom 1) =
      (byCoeff (byCoeff D) q).map (evalRingHom (1+c)) := by
  have hv : D (1+c) = 0 := by rw [map_add,D.map_one_eq_zero,hc,add_zero]
  rw [← byCoeff_commute (flat_point D.map_one_eq_zero),h.one,
    byCoeff_commute (flat_point hv)]
theorem shift_check (h : Fit q E d) {D : Derivation ℤ A A} (hc : D c = 0) :
    (resultant (shift E d c q) (byCoeff (byCoeff D) (shift E d c q)) m m).eval 1 =
      (resultant q (byCoeff (byCoeff D) q) m m).eval (1+c) := by
  rw [← coe_evalRingHom,← coe_evalRingHom,← resultant_map_map,← resultant_map_map,
    shift_diff h hc,h.one]
theorem shift_sep (h : Fit q E d) :
    (resultant (shift E d c q) (derivative (shift E d c q)) m m).eval 1 =
      (resultant q (derivative q) m m).eval (1+c) := by
  rw [← coe_evalRingHom,← coe_evalRingHom,← resultant_map_map,← resultant_map_map,
    ← derivative_map,← derivative_map,h.one]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] [Fintype F] {S s : Finset F} {E e : ℕ}
theorem choose_point (T : Polynomial (Polynomial F)) (Q : F → F[X])
    (ht : T ≠ 0) (hT : T.natDegree ≤ e) (hq : ∀ z ∈ s, (Q z).natDegree ≤ E)
    (hcard : S.card + e + s.card*E < Fintype.card F) :
    ∃ c : F, c ∉ S ∧ T.eval (1+C c) ≠ 0 ∧ ∀ z ∈ s, Q z ≠ 0 → (Q z).eval c ≠ 0 := by
  let U := univ.filter fun c : F => T.eval (1+C c) = 0
  have hU : U.card ≤ e := by
    have h : U.card ≤ T.roots.toFinset.card := by
      apply card_le_card_of_injOn (fun c => 1+C c)
      · intro c hc
        exact Multiset.mem_toFinset.mpr ((mem_roots ht).mpr (mem_filter.mp hc).2)
      intro x _ y _ he
      exact C_injective (add_left_cancel he)
    exact h.trans ((Multiset.toFinset_card_le _).trans ((card_roots' T).trans hT))
  let V := s.biUnion fun z => (Q z).roots.toFinset
  have hV : V.card ≤ s.card*E := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun z hz => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq z hz))
  have hW : (S ∪ U ∪ V).card < (univ : Finset F).card := by
    rw [card_univ]
    exact (card_union_le ..).trans_lt
      ((Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left hU _)) hV).trans_lt hcard)
  obtain ⟨c,_,hc⟩ := Finset.not_subset.mp (mt card_le_card (not_le_of_gt hW))
  rw [mem_union,mem_union,not_or,not_or] at hc
  exact ⟨c,hc.1.1,fun he => hc.1.2 (mem_filter.mpr ⟨mem_univ _,he⟩),fun z hz hn he =>
    hc.2 (mem_biUnion.mpr ⟨z,hz,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)⟩)⟩
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
variable {T : Finset ι} {v c : ι → k}
variable {a : σ → k} {p : ι → MvPolynomial σ k}
variable {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k} {w : σ → ℕ}
theorem defect {M : Matrix (Fin e) (Fin e) (MvPolynomial σ k)} (U V : Fin d → Fin e → k)
    (h : ∀ i j, eval a (M i j) = ∑ l, U l i * V l j) (he : d+m ≤ e) :
    M.det ∈ thick a m := by
  let Y : Fin d ⊕ Fin e → Fin e → MvPolynomial σ k := Sum.elim (fun l i ↦ C (U l i))
    (fun l i ↦ M i l - C (eval a (M i l)))
  let Z : Fin d ⊕ Fin e → Fin e → MvPolynomial σ k := Sum.elim (fun l j ↦ C (V l j))
    (fun l j ↦ if l=j then 1 else 0)
  have hh : M = Matrix.of fun i j ↦ ∑ l, Y l i * Z l j := by
    ext i j : 1
    simp only [of_apply,Fintype.sum_sum_type,Y,Z,Sum.elim_inl,Sum.elim_inr,
      ←map_mul,←map_sum,←h,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    ring
  rw [hh,decompose univ Y Z]
  refine Ideal.sum_mem _ fun f _ ↦ ?_
  apply Ideal.mul_mem_right
  by_cases hf : Function.Injective f
  · rw [det_apply']
    refine Ideal.sum_mem _ fun π _ ↦ Ideal.mul_mem_left _ _ ?_
    apply high_product
    have ha : (univ.filter (fun j ↦ ¬eval a (Y (f j) (π j)) = 0)).card ≤ d := by
      let W := (univ : Finset (Fin d)).image (Sum.inl : Fin d → Fin d ⊕ Fin e)
      have hc : W.card ≤ d := card_image_le.trans (by simp)
      refine le_trans (card_le_card_of_injOn f ?_ hf.injOn) hc
      intro j hj
      have hn := (mem_filter.mp hj).2
      cases ht : f j with
      | inl x => exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
      | inr x => simp [Y,ht] at hn
    simp only [of_apply]
    have ht := card_filter_add_card_filter_not (s:=univ) (fun j ↦ eval a (Y (f j) (π j)) = 0)
    rw [card_univ,Fintype.card_fin] at ht
    omega
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,hij,hne⟩ := hf
  rw [det_zero_of_column_eq hne (by intro l; simp only [of_apply,hij])]
  exact Ideal.zero_mem _
end Koala73.Window
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {T S : Finset (σ → k)} {P : Ideal (MvPolynomial σ k)} {b : ℚ}
  {t : (σ → k) → ℕ} {g : MvPolynomial σ k} {L : ℕ}
theorem Cap.shift {F : ℕ → ℕ} {d : ℕ} {c : ℚ} (h : Cap F d c) (l : ℕ) :
    Cap (fun n => F (n + l)) d c := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.taylor (l : ℚ) Q,by rwa [Polynomial.natDegree_taylor],
    by rwa [Polynomial.coeff_taylor_of_natDegree_le _ hq],?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [Polynomial.taylor_eval,← Nat.cast_add]
  exact hn _ (by omega)
theorem local_mono (P : Ideal R) (x : σ → k) {a b : ℕ} (h : a ≤ b) :
    localSize P x a ≤ localSize P x b := by
  have hi : P ⊔ thick x (b+1) ≤ P ⊔ thick x (a+1) :=
    sup_le_sup_left (thick_anti x (by omega)) _
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (Ideal.Quotient.factorₐ k hi).toLinearMap) (Ideal.Quotient.factor_surjective hi)
def spread (P : Ideal R) (S : Finset (σ → k)) (t : (σ → k) → ℕ) (n : ℕ) :=
  ∑ x ∈ S, ∑ j ∈ range (t x), localSize P x (n+j)
theorem spread_ge (n : ℕ) : (∑ x ∈ S, localSize P x n * t x) ≤ spread P S t n := by
  apply sum_le_sum
  intro x _
  have he := sum_le_sum (s := range (t x)) (f := fun _ => localSize P x n)
    (g := fun j => localSize P x (n+j)) (fun j _ => local_mono P x (by omega))
  simpa only [sum_const,card_range,smul_eq_mul,mul_comm] using he
theorem spread_step (hv : ∀ x ∈ S, g ∈ thick x (t x)) (ht : ∀ x ∈ S, t x ≤ L)
    (n : ℕ) : spread P S t (n+1) ≤ volume (P ⊔ Ideal.span {g}) S (n+1+L) + spread P S t n := by
  rw [volume,spread,spread,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have he := sum_range_succ' (fun j => localSize P x (n+j)) (t x)
  rw [sum_range_succ] at he
  have heq : (fun j => localSize P x (n+(j+1))) = (fun j => localSize P x (n+1+j)) := by
    funext j
    rw [show n + (j+1) = n+1+j by omega]
  rw [heq] at he
  simp only [Nat.add_zero] at he
  have hi := local_step P P g x n (t x) Ideal.le_colon (hv x hx)
  have hl := local_mono (P ⊔ Ideal.span {g}) x
    (show n+t x ≤ n+1+L by have := ht x hx; omega)
  refine Nat.add_le_add_iff_right.mp (show _ + localSize P x n ≤ _ from ?_)
  rw [← he]
  omega
end Koala73.Geometry
end
end
end GroupLegacyPart096
end AgMerge_LegacyPart096

section GroupLegacyPart100
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
structure Weights (c : Finset Z) (j : Z → σ → k) (w : σ → ℕ) (P : Ideal R) (L : ℕ) where
  m : Z → ℚ
  pos : ∀ z ∈ c, 0 ≤ m z
  cut : ∀ {g : R} {n : ℕ}, g ∉ P → WeightCap w n g →
    ∀ t : Z → ℕ, (∀ z ∈ c, t z ≤ L) → (∀ z ∈ c, g ∈ thick (j z) (t z)) →
      (∑ z ∈ c, m z*t z) ≤ (n : ℚ)+1
end Koala73.Geometry
end
end
end GroupLegacyPart100

section GroupLegacyPart101
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
namespace Weights
variable (W : Weights c j w P L) {n : ℕ} {g : MvPolynomial σ k}
def trim (hu : u ⊆ c) : Weights u j w P L where
  m := W.m
  pos := fun z hz => W.pos z (hu hz)
  cut := by
    intro g n hg hc t ht hv
    let r (z : Z) := if z ∈ u then t z else 0
    have h1 (z : Z) (_ : z ∈ c) : r z ≤ L := by
      unfold r
      split
      · exact ht _ (by assumption)
      · exact Nat.zero_le _
    have h2 (z : Z) (_ : z ∈ c) : g ∈ thick (j z) (r z) := by
      unfold r
      split
      · exact hv _ (by assumption)
      · exact in_thick.mpr fun _ h => by omega
    refine le_trans (le_of_eq ?_) (W.cut hg hc r h1 h2)
    calc
      _ = ∑ z ∈ u, W.m z * r z := sum_congr rfl fun z hz => by simp [r,hz]
      _ = _ := sum_subset hu fun z _ hz => by simp [r,hz]
theorem cost (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g) (hv : ∀ z ∈ c, eval (j z) g = 0) :
    (∑ z ∈ c, W.m z) ≤ n+1 := by
  simpa using W.cut hg hc (fun _ => 1) (fun _ _ => hl)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval]; exact hv z hz))
theorem atom (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g) {z : Z} (hz : z ∈ c)
    (hv : eval (j z) g = 0) : W.m z ≤ n+1 := by
  simpa only [sum_singleton,trim] using (W.trim (singleton_subset_iff.mpr hz)).cost
    hl hg hc (fun i hi => by rwa [mem_singleton.mp hi])
theorem retain (hu : u ⊆ c) (hl : 0 < L) (hg : g ∉ P) (hc : WeightCap w n g)
    (hv : ∀ z ∈ c, z ∉ u → eval (j z) g = 0) :
    (∑ z ∈ c, W.m z) - (n+1) ≤ ∑ z ∈ u, (W.trim hu).m z := by
  have hh : (∑ z ∈ c \ u, W.m z) ≤ n+1 :=
    (W.trim sdiff_subset).cost hl hg hc
      (fun z hz => hv z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
  change _ ≤ ∑ z ∈ u, W.m z
  rw [sum_sdiff_eq_sub hu] at hh
  linarith
end Weights
end Koala73.Geometry
end
end
end GroupLegacyPart101

section GroupLegacyPart102
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
namespace Weights
variable (W : Weights c j w P L)
def total := ∑ z ∈ c, W.m z
end Weights
end Koala73.Geometry
end
end
end GroupLegacyPart102

section GroupLegacyPart103
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
variable {Z : Type*} {c u : Finset Z} {P : Ideal (MvPolynomial σ k)} {j : Z → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
variable {τ : Type*} {F : τ → MvPolynomial σ k} {j' : Z → τ → k} {w' : τ → ℕ}
theorem mapped_eval {x : σ → k} {y : τ → k} (hx : ∀ i, eval x (F i) = y i)
    (p : MvPolynomial τ k) : eval x (aeval (R := k) F p) = eval y p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,eval_X,hx]
theorem mapped_thick {x : σ → k} {y : τ → k} (hx : ∀ i, eval x (F i) = y i)
    {p : MvPolynomial τ k} (hp : p ∈ thick y L) : aeval (R := k) F p ∈ thick x L := by
  have h1 : (thick y 1).map (aeval (R := k) F) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change aeval (R := k) F g ∈ thick x 1
    rw [thick_one,aeval_eq_eval,mapped_eval hx,←aeval_eq_eval]
    exact thick_one.mp hg
  have ht : (thick y L).map (aeval (R := k) F) ≤ thick x L := by
    rw [thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
    exact Ideal.pow_right_mono h1 _
  exact ht (Ideal.mem_map_of_mem _ hp)
theorem mapped_price [Fintype τ] (hf : ∀ i, (F i).totalDegree ≤ w' i)
    {p : MvPolynomial τ k} (hp : WeightCap w' L p) : (aeval (R := k) F p).totalDegree ≤ L := by
  have hh : WeightCap (fun _ => 1) L (aeval (R := k) F p) := by
    refine hp.substitute (aeval (R := k) F).toRingHom (fun r => ?_) (fun i => ?_)
    · change WeightCap _ _ (aeval (R := k) F (C r))
      rw [aeval_C]
      exact WeightCap.const _
    · change WeightCap _ _ (aeval (R := k) F (X i))
      rw [aeval_X]
      exact WeightCap.of_total (hf _)
  apply Finset.sup_le
  intro i hi
  change Finsupp.degree i ≤ L
  rw [Finsupp.degree_eq_weight_one]
  exact hh i hi
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R : Type*} [CommRing R] {a b : R} {h k m n u v d E : ℕ} {P Q : R[X]}
namespace Size
variable (s : Size R)
def within (a : R) (u h : ℕ) := a ≠ 0 → ∃ v, s.ok a v ∧ v + u ≤ h
theorem within_zero : s.within 0 u h := fun hn => (hn rfl).elim
theorem within_ok (h₁ : s.within a u h) (hh : h ≤ k+u) : s.ok a k := by
  by_cases ha : a = 0
  · rw [ha]; exact s.zero _
  obtain ⟨i,hi,hv⟩ := h₁ ha
  exact s.up hi (by omega)
theorem within_mul (ha : s.within a u h) (hb : s.within b v k) :
    s.within (a*b) (u+v) (h+k) := by
  intro hn
  obtain ⟨i,hi,hi'⟩ := ha (fun he => hn (he ▸ zero_mul b))
  obtain ⟨j,hj,hj'⟩ := hb (fun he => hn (he ▸ mul_zero a))
  exact ⟨_,s.mul hi hj,by omega⟩
theorem within_prod {I : Type*} {t : Finset I} {f : I → R} {u h : I → ℕ}
    (ha : ∀ i ∈ t, s.within (f i) (u i) (h i)) :
    s.within (∏ i ∈ t, f i) (∑ i ∈ t, u i) (∑ i ∈ t, h i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact fun _ => ⟨0,s.one,le_rfl⟩
  | @insert i t hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact s.within_mul (ha i (mem_insert_self _ _))
      (ih (fun j hj => ha _ (mem_insert_of_mem hj)))
def graded (P : R[X]) (h d : ℕ) := ∀ i, s.within (P.coeff i) (i*d) h
theorem entry (hp : s.graded P h d) {i j : ℕ} (hi : j ≤ i) :
    s.within (P.coeff (i-j)) (i*d) (h+j*d) := by
  intro ha
  obtain ⟨e,he,he'⟩ := hp (i-j) ha
  have : (i-j)*d+j*d = i*d := by rw [← add_mul,Nat.sub_add_cancel hi]
  exact ⟨e,he,by omega⟩
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R : Type*} [CommRing R] {a b : R} {h k m n u v d E : ℕ} {P Q : R[X]}
namespace Size
variable (s : Size R)
theorem graded_res (hp : s.graded P h d) (hq : s.graded Q k d)
    (hs : m*k+n*h ≤ E+m*n*d) : s.ok (resultant P Q m n) E := by
  let M := P.sylvester Q m n
  change s.ok M.det _
  rw [Matrix.det_apply]
  apply s.sum_ok
  intro π _
  let w := fun i : Fin (m+n) => (π i).val * d
  have hl (l : Fin m) : s.within (M (π (l.castAdd n)) (l.castAdd n))
      (w (l.castAdd n)) (k+l.val*d) := by
    simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · next he => exact s.entry hq he.1
    · exact s.within_zero
  have hr (l : Fin n) : s.within (M (π (l.natAdd m)) (l.natAdd m))
      (w (l.natAdd m)) (h+l.val*d) := by
    simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · next he => exact s.entry hp he.1
    · exact s.within_zero
  have hu := s.within_mul (s.within_prod (t:=univ) (fun l _ => hl l))
    (s.within_prod (t:=univ) (fun l _ => hr l))
  have he : s.ok (∏ i, M (π i) i) E := by
    rw [Fin.prod_univ_add]
    apply s.within_ok hu
    rw [← Fin.sum_univ_add w]
    change _ ≤ E+∑ i, (π i).val*d
    rw [Equiv.sum_comp π (fun i => i.val*d),Fin.sum_univ_add (fun i => i.val*d)]
    simp only [Fin.val_natAdd,Fin.val_castAdd,add_mul,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
    rw [show n*(m*d)=m*n*d by ring]
    omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with ee | ee
  · simpa [ee] using he
  · simpa [ee] using s.neg he
end Size
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {m n u v d E e : ℕ}
  {P Q R : Polynomial (Polynomial A)} {l U : A[X]}
theorem Fit.tall (h : Fit P E d) (he : E ≤ e) : Fit P e d :=
  fun i hi => (h i hi).trans he
theorem Fit.times_const (h : Fit P E d) (hl : l.natDegree ≤ n) :
    Fit (C l * P) (n+E) d := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have hk := h i (right_ne_zero_of_mul hi)
  have := natDegree_mul_le (p:=l) (q:=P.coeff i)
  omega
theorem Fit.difference (h : Fit P E d) (hk : Fit Q E d) :
    Fit (P-Q) E d := by
  intro i hi
  rw [coeff_sub] at hi ⊢
  by_cases hp : P.coeff i = 0
  · rw [hp,zero_sub,natDegree_neg]
    exact hk _ (fun he => hi (by rw [hp,he,sub_zero]))
  by_cases hq : Q.coeff i = 0
  · rw [hq,sub_zero]; exact h _ hp
  exact (Nat.add_le_add_right (natDegree_sub_le ..) _).trans (by
    have := h _ hp; have := hk _ hq; omega)
theorem Fit.radial (h : Fit P E d) :
    Fit (Polynomial.X*derivative P) E d := by
  intro i hi
  cases i with
  | zero => simp at hi
  | succ i =>
    rw [coeff_X_mul,coeff_derivative] at hi ⊢
    have hc : (↑i+1 : A[X]) = C ((i : A)+1) := by simp
    rw [hc]
    exact (Nat.add_le_add_right (natDegree_mul_C_le ..) _).trans
      (h _ (left_ne_zero_of_mul hi))
theorem Fit.base (h : Fit P E d) : Fit (byCoeff (speed A) P) E d := by
  intro i hi
  rw [byCoeff_at,speed_eq] at hi ⊢
  have hp := h i (fun he => hi (by rw [he,map_zero]))
  exact (Nat.add_le_add_right ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) _).trans hp
theorem Fit.packed (h : Fit P E d) :
    (Size.deg A).lift.graded (P.map C) E d := by
  intro i
  rw [coeff_map]
  exact fun hn => ⟨_, (Size.deg A).c_ok (v:=P.coeff i) (show (Size.deg A).ok _ (P.coeff i).natDegree from le_rfl),
    h _ (fun he => hn (by rw [he,map_zero]))⟩
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {m n u v d E e : ℕ}
  {P Q R : Polynomial (Polynomial A)} {l U : A[X]}
theorem cubic_graded (hP : Fit P E d) (hQ : Fit Q E d) (hR : Fit R E d) :
    (Size.deg A).lift.graded (cubic P Q R 0) E d := by
  let δ := Size.deg A
  intro i
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero,coeff_add,coeff_mul_C,coeff_map]
  intro hn
  have hg : i*d ≤ E := by
    by_contra! hu
    have ha (Y : Polynomial (Polynomial A)) (hy : Fit Y E d) : Y.coeff i = 0 := by
      by_contra hh
      have := hy _ hh
      omega
    rw [ha _ hP,ha _ hQ,ha _ hR,map_zero,zero_mul,zero_mul,add_zero,add_zero] at hn
    exact hn rfl
  refine ⟨E-i*d,?_,by omega⟩
  apply δ.lift.add
  · apply δ.lift.add
    · exact δ.c_ok (hP.slice i)
    · exact δ.lift.mul (δ.c_ok (hQ.slice i)) (δ.x_ok 0)
  · exact δ.lift.mul (δ.c_ok (hR.slice i)) (δ.xp_ok 2)
theorem seed_graded (hP : Fit P E d) (hl : l.natDegree ≤ n) (hu : U.natDegree ≤ n)
    (hh : m*(n+E)+m*E ≤ e+m*m*d) :
    ∀ i, ((seed m l U P).coeff i).natDegree ≤ e := by
  apply (Size.deg A).lift.graded_res hP.packed _ hh
  have hs := hP.dy.tall (Nat.sub_le E d)
  apply cubic_graded _ (hP.base.times_const hl) (hs.times_const hl)
  rw [sub_mul]
  exact (hP.radial.tall (Nat.le_add_left _ _)).difference (hs.times_const hu)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
structure UnitJet (R : Type) [CommRing R] where
  t : R
  u : R
  v : R
  w : R
namespace UnitJet
variable (J : UnitJet R)
def raw (h a b c : ℕ) : R := J.t^h * J.u^a * J.v^b * J.w^c
def one : R := J.u-J.t*J.v
def two : R := J.one+J.t^2*J.w
def cross : R := J.u*J.v-J.t*J.v^2+J.t*J.u*J.w
def block (i j k h a b c : ℕ) : R :=
  J.two^i*J.cross^j*J.one^k*J.raw h a b c
theorem plain : J.block 0 0 0 h a b c = J.raw h a b c := by simp [block]
theorem break_one :
    J.block i j (k+1) h a b c =
      J.block i j k h (a+1) b c - J.block i j k (h+1) a (b+1) c := by
  simp only [block,pow_succ,raw,one];ring
theorem break_two :
    J.block (i+1) j k h a b c =
      J.block i j k h (a+1) b c - J.block i j k (h+1) a (b+1) c +
        J.block i j k (h+2) a b (c+1) := by
  simp only [block,pow_succ,raw,two,one];ring
theorem break_cross :
    J.block i (j+1) k h a b c =
      J.block i j k h (a+1) (b+1) c - J.block i j k (h+1) a (b+2) c +
        J.block i j k (h+1) (a+1) b (c+1) := by
  simp only [block,pow_succ,raw,cross];ring
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
namespace UnitJet
variable (J : UnitJet R) (S : Submodule F R)
theorem plus_mem {x y : R} (h : x-y ∈ S) (hy : y ∈ S) : x ∈ S := by
  simpa using S.add_mem h hy
theorem exchange (L : ℕ) (hn : i+j+k ≤ n) (hc : b+j+2*c ≥ L)
    (hb : a+b+c+i+2*j+k ≤ B) (hw : b+2*c+2*i+2*j+k ≤ W)
    (hf : ∀ h a b c, a+b+c ≤ B → L < b+2*c → b+2*c ≤ W → J.raw h a b c ∈ S) :
    J.block i j k h a b c - J.raw h (a+i+j+k) (b+j) c ∈ S := by
  induction n generalizing i j k h a b c with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ : i=0 ∧ j=0 ∧ k=0 := by omega
    simp [plain]
  | succ n ih =>
    have tail (i j k h a b c : ℕ) (hn : i+j+k ≤ n) (hc : L < b+j+2*c)
        (hb : a+b+c+i+2*j+k ≤ B) (hw : b+2*c+2*i+2*j+k ≤ W) :
        J.block i j k h a b c ∈ S := by
      exact plus_mem S (ih hn hc.le hb hw) (hf _ _ _ _ (by omega) (by omega) (by omega))
    cases k with
    | succ k =>
      rw [break_one,sub_right_comm,show a+i+j+(k+1) = a+1+i+j+k by omega]
      exact S.sub_mem (ih (by omega) (by omega) (by omega) (by omega))
        (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    | zero =>
      cases j with
      | succ j =>
        rw [break_cross,add_sub_right_comm,sub_right_comm,
          show a+i+(j+1)+0 = a+1+i+j+0 by omega,show b+(j+1) = b+1+j by omega]
        exact S.add_mem (S.sub_mem (ih (by omega) (by omega) (by omega) (by omega))
          (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)))
          (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      | zero =>
        cases i with
        | zero => simp [plain]
        | succ i =>
          rw [break_two,add_sub_right_comm,sub_right_comm,
            show a+(i+1)+0+0 = a+1+i+0+0 by omega]
          exact S.add_mem (S.sub_mem (ih (by omega) (by omega) (by omega) (by omega))
            (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)))
            (tail _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
def gap (W b c : ℕ) := min (2*(W-(b+2*c))) (W-2*c)
def count (W m a b c : ℕ) := m-(a+min (2*a) (gap W b c))
theorem pack (hw : b+2*c ≤ W) (hh : count W m a b c ≤ h) :
    ∃ i j k r s : ℕ, a=r+i+j+k ∧ b=s+j ∧
      s+2*c+2*i+2*j+k ≤ W ∧ m ≤ h+r+3*i+3*j+2*k := by
  unfold count gap at hh
  let d := min (2*a) (min (2*(W-(b+2*c))) (W-2*c))
  let u := d/2
  let j := min b u
  exact ⟨u-j,j,d%2,a-u-d%2,b-j,by omega⟩
namespace UnitJet
variable (J : UnitJet R) (S : Submodule F R)
structure Hit (J : UnitJet R) (m : ℕ) : Prop where
  gone : J.t^m = 0
  first : J.t ∣ J.u
  next : J.t^2 ∣ J.one
  last : J.t^3 ∣ J.two
  cross_ok : J.t^3 ∣ J.cross
theorem zero_block (hp : J.Hit m) (hh : m ≤ h+a+3*i+3*j+2*k) :
    J.block i j k h a b c = 0 := by
  have he : J.t^(h+a+3*i+3*j+2*k) = 0 := by
    have := pow_dvd_pow J.t hh
    rwa [hp.gone,zero_dvd_iff] at this
  have hd : J.t^(h+a+3*i+3*j+2*k) ∣ J.block i j k h a b c := by
    rw [show h+a+3*i+3*j+2*k=3*i+3*j+2*k+(h+a) by omega,block,raw,
      pow_add,pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hp.last i)
      (pow_dvd_pow_of_dvd hp.cross_ok j)) (pow_dvd_pow_of_dvd hp.next k))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl
        (pow_dvd_pow_of_dvd hp.first a)) _) _)
  rwa [he,zero_dvd_iff] at hd
theorem reduce (hp : J.Hit m)
    (hs : ∀ h a b c, a+b+c ≤ B → b+2*c ≤ W → h < count W m a b c → J.raw h a b c ∈ S)
    (hb : a+b+c ≤ B) (hw : b+2*c ≤ W) : J.raw h a b c ∈ S := by
  suffices ∀ n h a b c, a+b+c ≤ B → b+2*c ≤ W → W-(b+2*c) < n → J.raw h a b c ∈ S from
    this (W+1) _ _ _ _ hb hw (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro h a b c h₁ h₂ h₃
    by_cases hh : h < count W m a b c
    · exact hs _ _ _ _ h₁ h₂ hh
    obtain ⟨i,j,k,r,s,rfl,rfl,h₄,h₅⟩ := pack h₂ (le_of_not_gt hh)
    have he := J.exchange S (h:=h) (a:=r) (s+j+2*c) (B:=B) (i:=i) (j:=j) (k:=k)
      le_rfl le_rfl (by omega) h₄ (fun _ _ _ _ h₁ h₂ h₃ => ih _ _ _ _ h₁ h₃ (by omega))
    rwa [J.zero_block hp h₅,zero_sub,Submodule.neg_mem_iff] at he
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
abbrev localIdeal (x : F) (m : ℕ) := Ideal.span {(Polynomial.X - C x)^m}
abbrev Here (x : F) (m : ℕ) := F[X] ⧸ localIdeal x m
abbrev inc (x : F) (m : ℕ) := Ideal.Quotient.mkₐ F (localIdeal x m)
abbrev At (x y : F) := {g : F[X] // g.eval x = y}
abbrev Place (x y : F) (m : ℕ) := At x y → Here x m
def adjust (x y : F) (m : ℕ) : UnitJet (Place x y m) where
  t := fun _ => inc x m (Polynomial.X - C x)
  u := fun g => inc x m (g.val - C y)
  v := fun g => inc x m (hasseDeriv 1 g.val)
  w := fun g => inc x m (hasseDeriv 2 g.val)
theorem inc_eq {x : F} {f : F[X]} :
    inc x m f = 0 ↔ (Polynomial.X-C x)^m ∣ f := by
  rw [inc,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
theorem expand {x y : F} (g : At x y) :
    ∃ f : F[X], g.val-C y=(Polynomial.X-C x)*f ∧
      hasseDeriv 1 g.val = (Polynomial.X-C x)*derivative f+f ∧
      hasseDeriv 2 g.val = (Polynomial.X-C x)*hasseDeriv 2 f+derivative f := by
  have hd : Polynomial.X-C x ∣ g.val-C y := dvd_iff_isRoot.mpr (by
    rw [IsRoot.def,eval_sub,eval_C,g.property,sub_self])
  obtain ⟨f,hf⟩ := hd
  refine ⟨f,hf,?_,?_⟩
  · rw [hasseDeriv_one,← sub_add_cancel g.val (C y),hf,derivative_add,derivative_C,add_zero,
      derivative_mul,derivative_sub,derivative_C,derivative_X]
    ring
  rw [← sub_add_cancel g.val (C y),hf,map_add,hasseDeriv_C _ _ (by decide),add_zero,hasseDeriv_mul,
    show 2=1+1 from rfl,Nat.sum_antidiagonal_succ,Nat.sum_antidiagonal_succ]
  simp [hasseDeriv_zero,hasseDeriv_one,hasseDeriv_X _ (by decide : 1 < 2),
    hasseDeriv_C _ _ (by decide : 0 < 2)]
theorem hit (x y : F) (m : ℕ) : (adjust x y m).Hit m := by
  choose f h₀ h₁ h₂ using fun g : At x y => expand g
  have hu : (adjust x y m).t ∣ (adjust x y m).u := by
    refine ⟨fun g => inc x m (f g),?_⟩
    funext g
    simp only [Pi.mul_apply,adjust,h₀ g,map_mul]
  have hv : (adjust x y m).t^2 ∣ (adjust x y m).one := by
    refine ⟨fun g => -inc x m (derivative (f g)),?_⟩
    funext g
    simp only [UnitJet.one,adjust,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,h₀ g,h₁ g,map_mul,map_add]
    ring
  have hw : (adjust x y m).t^3 ∣ (adjust x y m).two := by
    refine ⟨fun g => inc x m (hasseDeriv 2 (f g)),?_⟩
    funext g
    simp only [UnitJet.two,UnitJet.one,adjust,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
      h₀ g,h₁ g,h₂ g,map_mul,map_add]
    ring
  refine ⟨?_,hu,hv,hw,?_⟩
  · funext g
    simp only [adjust,Pi.pow_apply,Pi.zero_apply,← map_pow]
    exact inc_eq.mpr dvd_rfl
  · let J := adjust x y m
    rw [show J.cross = J.two*J.v + J.t*J.one*J.w by unfold UnitJet.cross UnitJet.two UnitJet.one;ring]
    refine dvd_add (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_left ?_ _)
    rw [show 3=2+1 from rfl,pow_succ']
    exact mul_dvd_mul dvd_rfl hv
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
variable {N : ℕ → ℕ → ℕ → ℕ}
abbrev Box (W B : ℕ) (N : ℕ → ℕ → ℕ → ℕ) :=
  Σ c : Fin (W/2+1), Σ b : Fin (W-2*c.val+1), Σ a : Fin (B-b.val-c.val+1), Fin (N a b c)
namespace Box
variable (i : Box W B N)
abbrev z := i.1.val
abbrev y := i.2.1.val
abbrev x := i.2.2.1.val
abbrev t := i.2.2.2.val
theorem time : i.t < N i.x i.y i.z := i.2.2.2.isLt
theorem cw : i.y+2*i.z ≤ W := by
  have := i.2.1.isLt
  have := i.1.isLt
  unfold y z
  omega
theorem cb (hw : W ≤ B) : i.x+i.y+i.z ≤ B := by
  have := i.cw
  have := i.2.2.1.isLt
  unfold x y z at *
  omega
theorem pick (hb : a+b+c ≤ B) (hw : b+2*c ≤ W)
    (ht : h < N a b c) :
    ∃ i : Box W B N, i.t = h ∧ i.x = a ∧ i.y = b ∧ i.z = c :=
  ⟨⟨⟨c,by omega⟩,⟨b,by change b < W-2*c+1;omega⟩,⟨a,by change a < B-b-c+1;omega⟩,⟨h,ht⟩⟩,rfl,rfl,rfl,rfl⟩
theorem together {j : Box W B N} (ht : i.t=j.t) (hx : i.x=j.x) (hy : i.y=j.y)
    (hz : i.z=j.z) : i=j := by
  rcases i with ⟨c,b,a,h⟩
  rcases j with ⟨c',b',a',h'⟩
  obtain rfl := Fin.ext (show c.val=c'.val from hz)
  obtain rfl := Fin.ext (show b.val=b'.val from hy)
  obtain rfl := Fin.ext (show a.val=a'.val from hx)
  obtain rfl := Fin.ext (show h.val=h'.val from ht)
  rfl
end Box
def width (W B : ℕ) (N : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ c ∈ range (W/2+1), ∑ b ∈ range (W-2*c+1), ∑ a ∈ range (B-b-c+1), N a b c
theorem card_width : Fintype.card (Box W B N) = width W B N := by
  simp only [Box,Fintype.card_sigma,Fintype.card_fin]
  unfold width
  simp_rw [← Fin.sum_univ_eq_sum_range]
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
variable {N : ℕ → ℕ → ℕ → ℕ}
def expon (i : Box W B N) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i.x,i.y,i.z]
def assemble (p : Box W B N → F) : MvPolynomial (Fin 3) F[X] :=
  ∑ i, MvPolynomial.monomial (expon i) (C (p i)*Polynomial.X^i.t)
theorem recover (p : Box W B N → F) (i : Box W B N) :
    ((assemble p).coeff (expon i)).coeff i.t = p i := by
  rw [assemble,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,sum_eq_single i]
  · rw [MvPolynomial.coeff_monomial,if_pos rfl,coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one]
  · intro j _ hji
    rw [MvPolynomial.coeff_monomial]
    split
    · rename_i h
      have ht : i.t ≠ j.t := fun ht => hji (j.together ht.symm
        (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2))
      rw [coeff_C_mul,coeff_X_pow,if_neg ht,mul_zero]
    · rw [Polynomial.coeff_zero]
  · simp
theorem assemble_ne {p : Box W B N → F} (hp : ∃ i, p i ≠ 0) : assemble p ≠ 0 := by
  obtain ⟨i,hi⟩ := hp
  intro hz
  apply hi
  rw [← recover p i,hz]
  simp
def jets (g : F[X]) (j : Fin 3) := hasseDeriv j.val g
theorem mon_eval (g : F[X]) (i : Box W B N) (v : F) :
    MvPolynomial.eval (jets g) (MvPolynomial.monomial (expon i) (C v*Polynomial.X^i.t)) =
    C v*(Polynomial.X^i.t*g^i.x*(hasseDeriv 1 g)^i.y*(hasseDeriv 2 g)^i.z) := by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  change C v*Polynomial.X^i.t*((hasseDeriv 0 g)^i.x * ((hasseDeriv 1 g)^i.y *
    ((hasseDeriv 2 g)^i.z*1))) = _
  simp only [hasseDeriv_zero,LinearMap.id_apply,mul_one,mul_assoc]
end Koala73.Trim
end
end
end GroupLegacyPart103
