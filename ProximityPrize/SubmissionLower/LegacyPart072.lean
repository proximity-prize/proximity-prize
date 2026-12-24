-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart071
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option Elab.async false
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
