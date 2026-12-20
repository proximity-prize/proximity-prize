import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Valuation.Basic

set_option Elab.async false
set_option autoImplicit false

/-!
# Word-Adapted 2×2 Shifted Basis & Four-Cap Submodule Equality (`ShiftedBasis7014.lean`)

This module formalizes the Mode 1 word-adapted shifted basis (`contact_bound.py` L40–99) over any
field `L`:

1. **Vanishing polynomials & Lagrange interpolation (`vanishPoly`, `subVanishPoly`,
   `exists_lagrange_interpolant`)**: for `n` distinct nodes `nodeL : Fin n → L` and any word
   `wordL : Fin n → L`, constructs `J = ∏ i, (X - C (nodeL i))` and `W : L[X]` with
   `W.eval (nodeL i) = wordL i`.
2. **2×2 Hermite/Popov reduced basis (`PopovBasis`, `exists_popov_reduced_basis`)**:
   by well-founded induction on `rowWt k a + rowWt k b` starting from `(1, -W)` and `(0, J)`,
   constructs `a = (a₀, a₁), b = (b₀, b₁) ∈ L[X] × L[X]` satisfying:
   - `J ∣ (a₀ * W + a₁)` and `J ∣ (b₀ * W + b₁)`,
   - `a₀ * b₁ - a₁ * b₀ = C c * J` with `c ≠ 0` (so `det(a, b) ≠ 0` in `L[X]`),
   - `rowWt k a ≤ rowWt k b` and `rowWt k a + rowWt k b = n + k`.
3. **Dichotomy (`shifted_basis_dichotomy`)**:
   - **Branch A (`rowWt k a < T`):** every degree-`≤ k` polynomial `f` matching `wordL` on `≥ T`
     nodes satisfies `a₀ * f + a₁ = 0` with `a₀ ≠ 0`, so at most one such `f` exists.
   - **Branch B (`T ≤ rowWt k a`):** `rowWt k a ≤ n + k - T` and `rowWt k b ≤ n + k - T`, so for
     every degree-`≤ k` polynomial `f` matching `wordL` on a set `S` of `≥ T` nodes, putting
     `D_f = ∏_{i ∈ S} (X - C (nodeL i))`, every shifted jet term
     `(a₀ f + a₁)^i * (b₀ f + b₁)^(d - t - i) * f^r * (f')^j * (hasseDeriv 2 f)^l`
     (`i ≤ d - t`, `r + j + l ≤ t`, `j + 2l ≤ w`, `l ≤ u`) factors as `D_f^(d - t) * q` with
     `q.natDegree ≤ (n + k - 2 * T) * (d - t) + k * t`.
4. **Four-Cap `BaseField`-Submodule & Pole-Divisor Invariance (`Support4Cap`, `shiftedGen`,
   `shiftedGen_support_subset`, `shiftedGen_span_eq_support4Cap_span`,
   `shiftedGen_sup_val_eq_support4Cap`)**:
   over `BaseField L = FractionRing L[X]` in `Poly4 L = MvPolynomial (Fin 4) (BaseField L)`, the
   shifted generators `(a₀ Y + a₁)^i * (b₀ Y + b₁)^(d - t - i) * Y^r * Z^j * E^l` have support
   contained in `Support4Cap d t u w 0`, generate the exact same `BaseField L`-submodule of
   `Poly4 L`, and induce the exact same pole-valuation supremum at every valuation trivial on
   `BaseField L`.
-/

namespace Koala7014.ShiftedBasis

open Polynomial MvPolynomial
open scoped BigOperators Classical Polynomial

noncomputable section

/-! ## Section 1: Vanishing Polynomials, Divisibility & Lagrange Interpolation -/

section Lagrange

variable {L : Type*} [Field L]

/-- Vanishing polynomial `∏ i ∈ S, (X - C (nodeL i))` on a subset `S ⊆ Fin n`. -/
def subVanishPoly {n : ℕ} (nodeL : Fin n → L) (S : Finset (Fin n)) : L[X] :=
  ∏ i ∈ S, (Polynomial.X - Polynomial.C (nodeL i))

/-- Full vanishing polynomial `J = ∏ i : Fin n, (X - C (nodeL i))`. -/
def vanishPoly {n : ℕ} (nodeL : Fin n → L) : L[X] :=
  subVanishPoly nodeL Finset.univ

lemma subVanishPoly_monic {n : ℕ} (nodeL : Fin n → L) (S : Finset (Fin n)) :
    (subVanishPoly nodeL S).Monic :=
  Polynomial.monic_prod_of_monic S _ fun i _ => Polynomial.monic_X_sub_C (nodeL i)

lemma subVanishPoly_ne_zero {n : ℕ} (nodeL : Fin n → L) (S : Finset (Fin n)) :
    subVanishPoly nodeL S ≠ 0 :=
  (subVanishPoly_monic nodeL S).ne_zero

lemma subVanishPoly_natDegree {n : ℕ} (nodeL : Fin n → L) (S : Finset (Fin n)) :
    (subVanishPoly nodeL S).natDegree = S.card := by
  unfold subVanishPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (nodeL i))]
  simp

lemma vanishPoly_monic {n : ℕ} (nodeL : Fin n → L) : (vanishPoly nodeL).Monic :=
  subVanishPoly_monic nodeL Finset.univ

lemma vanishPoly_ne_zero {n : ℕ} (nodeL : Fin n → L) : vanishPoly nodeL ≠ 0 :=
  (vanishPoly_monic nodeL).ne_zero

lemma vanishPoly_natDegree {n : ℕ} (nodeL : Fin n → L) : (vanishPoly nodeL).natDegree = n := by
  rw [vanishPoly, subVanishPoly_natDegree, Finset.card_univ, Fintype.card_fin]

lemma vanishPoly_eval_eq_zero {n : ℕ} (nodeL : Fin n → L) (i : Fin n) :
    (vanishPoly nodeL).eval (nodeL i) = 0 := by
  unfold vanishPoly subVanishPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- If `nodeL` is injective and `p : L[X]` vanishes at `nodeL i` for all `i ∈ S`, then
`subVanishPoly nodeL S ∣ p`. -/
lemma subVanishPoly_dvd_of_eval_eq_zero {n : ℕ} {nodeL : Fin n → L}
    (h_inj : Function.Injective nodeL) {S : Finset (Fin n)} {p : L[X]}
    (hroot : ∀ i ∈ S, p.eval (nodeL i) = 0) :
    subVanishPoly nodeL S ∣ p := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    unfold subVanishPoly; rw [Finset.prod_empty]; exact one_dvd p
  | @insert a S ha ih =>
    have hdvdS : subVanishPoly nodeL S ∣ p :=
      ih fun i hi => hroot i (Finset.mem_insert_of_mem hi)
    obtain ⟨q, rfl⟩ := hdvdS
    have heval : (subVanishPoly nodeL S).eval (nodeL a) * q.eval (nodeL a) = 0 := by
      rw [← Polynomial.eval_mul]; exact hroot a (Finset.mem_insert_self a S)
    have hprod_ne : (subVanishPoly nodeL S).eval (nodeL a) ≠ 0 := by
      unfold subVanishPoly
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro j hj
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun hEq => ha (h_inj hEq ▸ hj)
    have hq_root : q.IsRoot (nodeL a) := (mul_eq_zero.mp heval).resolve_left hprod_ne
    obtain ⟨q', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
    refine ⟨q', ?_⟩
    unfold subVanishPoly
    rw [Finset.prod_insert ha]; ring

/-- Elementary Lagrange interpolation over any field `L`: for injective `nodeL : Fin n → L` and
any `wordL : Fin n → L`, there exists `W : L[X]` with `W.eval (nodeL i) = wordL i` for all `i`. -/
theorem exists_lagrange_interpolant {n : ℕ} {nodeL : Fin n → L}
    (h_inj : Function.Injective nodeL) (wordL : Fin n → L) :
    ∃ W : L[X], ∀ i : Fin n, W.eval (nodeL i) = wordL i := by
  let denom : Fin n → L := fun i => ∏ j ∈ Finset.univ.erase i, (nodeL i - nodeL j)
  have hdenom_ne : ∀ i : Fin n, denom i ≠ 0 := fun i => by
    dsimp only [denom]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr fun hEq => (Finset.mem_erase.mp hj).1 (h_inj hEq.symm)
  let W : L[X] := ∑ i : Fin n,
    Polynomial.C (wordL i * (denom i)⁻¹) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (nodeL j))
  refine ⟨W, fun i₀ => ?_⟩
  dsimp only [W]
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single i₀]
  · simp only [Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod : (∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (nodeL j)).eval (nodeL i₀)) =
        denom i₀ := by
      dsimp only [denom]
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hprod, mul_assoc, inv_mul_cancel₀ (hdenom_ne i₀), mul_one]
  · intro i _ hne
    simp only [Polynomial.coe_evalRingHom]
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩) (by simp),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

end Lagrange

/-! ## Section 2: 2×2 Hermite / Popov Reduced Basis -/

section PopovReduction

variable {L : Type*} [Field L]

/-- Shifted row weight `wt_k(p, q) = max (if p = 0 then 0 else k + p.natDegree) q.natDegree`. -/
def rowWt (k : ℕ) (r : L[X] × L[X]) : ℕ :=
  max (if r.1 = 0 then 0 else k + r.1.natDegree) r.2.natDegree

/-- Leading first-component coefficient of `(X^k * r.1, r.2)` at degree `rowWt k r`. -/
def lead0 (k : ℕ) (r : L[X] × L[X]) : L :=
  if k ≤ rowWt k r then r.1.coeff (rowWt k r - k) else 0

/-- Leading second-component coefficient of `(X^k * r.1, r.2)` at degree `rowWt k r`. -/
def lead1 (k : ℕ) (r : L[X] × L[X]) : L :=
  r.2.coeff (rowWt k r)

private lemma coeff_X_pow_mul_eq (k : ℕ) (p : L[X]) (j : ℕ) :
    (Polynomial.X ^ k * p).coeff j = if k ≤ j then p.coeff (j - k) else 0 := by
  rw [mul_comm, Polynomial.coeff_mul_X_pow']

private lemma coeff_X_pow_mul_rowWt (k : ℕ) (r : L[X] × L[X]) :
    (Polynomial.X ^ k * r.1).coeff (rowWt k r) = lead0 k r := by
  rw [coeff_X_pow_mul_eq]; rfl

private lemma coeff_snd_rowWt (k : ℕ) (r : L[X] × L[X]) :
    r.2.coeff (rowWt k r) = lead1 k r := rfl

private lemma coeff_X_pow_mul_eq_zero_of_gt (k : ℕ) (r : L[X] × L[X]) {j : ℕ}
    (hj : rowWt k r < j) : (Polynomial.X ^ k * r.1).coeff j = 0 := by
  rw [coeff_X_pow_mul_eq]
  split_ifs with hkj
  · by_cases hr1 : r.1 = 0
    · rw [hr1, Polynomial.coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hle : k + r.1.natDegree ≤ rowWt k r := by
        unfold rowWt; rw [ite_eq_right hr1]; exact le_max_left _ _
      omega
  · rfl

private lemma coeff_snd_eq_zero_of_gt (k : ℕ) (r : L[X] × L[X]) {j : ℕ}
    (hj : rowWt k r < j) : r.2.coeff j = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hle : r.2.natDegree ≤ rowWt k r := le_max_right _ _
  omega

private lemma lead_ne_zero_of_ne_zero (k : ℕ) {r : L[X] × L[X]} (hr : r ≠ (0, 0)) :
    lead0 k r ≠ 0 ∨ lead1 k r ≠ 0 := by
  by_cases hr1 : r.1 = 0
  · have hr2 : r.2 ≠ 0 := fun h2 => hr (Prod.ext hr1 h2)
    right
    unfold lead1 rowWt
    rw [ite_eq_left hr1, max_eq_right (Nat.zero_le _)]
    exact Polynomial.leadingCoeff_ne_zero.mpr hr2
  · have hwt_eq : rowWt k r = max (k + r.1.natDegree) r.2.natDegree := by
      unfold rowWt; rw [ite_eq_right hr1]
    by_cases hcmp : r.2.natDegree ≤ k + r.1.natDegree
    · left
      have hwt : rowWt k r = k + r.1.natDegree := by rw [hwt_eq, max_eq_left hcmp]
      unfold lead0
      rw [hwt, ite_eq_left (Nat.le_add_right k _), Nat.add_sub_cancel_left]
      exact Polynomial.leadingCoeff_ne_zero.mpr hr1
    · push Not at hcmp
      right
      have hwt : rowWt k r = r.2.natDegree := by rw [hwt_eq, max_eq_right (le_of_lt hcmp)]
      have hr2 : r.2 ≠ 0 := fun h2 => by rw [h2, Polynomial.natDegree_zero] at hcmp; omega
      unfold lead1
      rw [hwt]
      exact Polynomial.leadingCoeff_ne_zero.mpr hr2

private lemma coeff_mul_eq_zero_of_gt {p q : L[X]} {wp wq N : ℕ}
    (hp : ∀ j, wp < j → p.coeff j = 0) (hq : ∀ j, wq < j → q.coeff j = 0)
    (hN : wp + wq < N) : (p * q).coeff N = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = N := Finset.mem_antidiagonal.mp hx
  by_cases h1 : wp < x.1
  · rw [hp x.1 h1, zero_mul]
  · have h2 : wq < x.2 := by omega
    rw [hq x.2 h2, mul_zero]

private lemma coeff_mul_eq_lead_mul {p q : L[X]} {wp wq : ℕ}
    (hp : ∀ j, wp < j → p.coeff j = 0) (hq : ∀ j, wq < j → q.coeff j = 0) :
    (p * q).coeff (wp + wq) = p.coeff wp * q.coeff wq := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (wp, wq)]
  · intro x hx hne
    have hsum : x.1 + x.2 = wp + wq := Finset.mem_antidiagonal.mp hx
    by_cases h1 : wp < x.1
    · rw [hp x.1 h1, zero_mul]
    · have h2 : wq < x.2 := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [hq x.2 h2, mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal (a := (wp, wq)).mpr rfl) hnot

private lemma coeff_X_pow_mul_det_gt (k : ℕ) (a b : L[X] × L[X]) {j : ℕ}
    (hj : rowWt k a + rowWt k b < j) :
    (Polynomial.X ^ k * (a.1 * b.2 - a.2 * b.1)).coeff j = 0 := by
  have heq : Polynomial.X ^ k * (a.1 * b.2 - a.2 * b.1) =
      (Polynomial.X ^ k * a.1) * b.2 - a.2 * (Polynomial.X ^ k * b.1) := by ring
  rw [heq, Polynomial.coeff_sub,
    coeff_mul_eq_zero_of_gt (fun _ h => coeff_X_pow_mul_eq_zero_of_gt k a h)
      (fun _ h => coeff_snd_eq_zero_of_gt k b h) hj,
    coeff_mul_eq_zero_of_gt (fun _ h => coeff_snd_eq_zero_of_gt k a h)
      (fun _ h => coeff_X_pow_mul_eq_zero_of_gt k b h) hj,
    sub_self]

private lemma coeff_X_pow_mul_det_sum (k : ℕ) (a b : L[X] × L[X]) :
    (Polynomial.X ^ k * (a.1 * b.2 - a.2 * b.1)).coeff (rowWt k a + rowWt k b) =
      lead0 k a * lead1 k b - lead1 k a * lead0 k b := by
  have heq : Polynomial.X ^ k * (a.1 * b.2 - a.2 * b.1) =
      (Polynomial.X ^ k * a.1) * b.2 - a.2 * (Polynomial.X ^ k * b.1) := by ring
  rw [heq, Polynomial.coeff_sub,
    coeff_mul_eq_lead_mul (fun _ h => coeff_X_pow_mul_eq_zero_of_gt k a h)
      (fun _ h => coeff_snd_eq_zero_of_gt k b h),
    coeff_mul_eq_lead_mul (fun _ h => coeff_snd_eq_zero_of_gt k a h)
      (fun _ h => coeff_X_pow_mul_eq_zero_of_gt k b h),
    coeff_X_pow_mul_rowWt, coeff_snd_rowWt, coeff_snd_rowWt, coeff_X_pow_mul_rowWt]

/-- Word-adapted 2×2 Hermite/Popov reduced basis for `(nodeL, wordL)` at degree shift `k`. -/
structure PopovBasis {n : ℕ} (k : ℕ) (nodeL wordL : Fin n → L) where
  W : L[X]
  a : L[X] × L[X]
  b : L[X] × L[X]
  detCoeff : L
  W_eval : ∀ i : Fin n, W.eval (nodeL i) = wordL i
  dvd_a : vanishPoly nodeL ∣ (a.1 * W + a.2)
  dvd_b : vanishPoly nodeL ∣ (b.1 * W + b.2)
  detCoeff_ne_zero : detCoeff ≠ 0
  det_eq : a.1 * b.2 - a.2 * b.1 = Polynomial.C detCoeff * vanishPoly nodeL
  wt_le : rowWt k a ≤ rowWt k b
  wt_sum : rowWt k a + rowWt k b = n + k

lemma PopovBasis.det_ne_zero {n k : ℕ} {nodeL wordL : Fin n → L}
    (B : PopovBasis k nodeL wordL) : B.a.1 * B.b.2 - B.a.2 * B.b.1 ≠ 0 := by
  rw [B.det_eq]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr B.detCoeff_ne_zero) (vanishPoly_ne_zero nodeL)

/-- Existence of a 2×2 Hermite/Popov reduced basis via well-founded induction on
`rowWt k a + rowWt k b`. -/
theorem exists_popov_reduced_basis {n : ℕ} (k : ℕ) {nodeL : Fin n → L}
    (h_inj : Function.Injective nodeL) (wordL : Fin n → L) :
    Nonempty (PopovBasis k nodeL wordL) := by
  obtain ⟨W, hW_eval⟩ := exists_lagrange_interpolant h_inj wordL
  let J := vanishPoly nodeL
  have hJ_monic : J.Monic := vanishPoly_monic nodeL
  have hJ_ne0 : J ≠ 0 := hJ_monic.ne_zero
  have hJ_deg : J.natDegree = n := vanishPoly_natDegree nodeL
  have hred : ∀ (M : ℕ) (a b : L[X] × L[X]) (c : L),
      rowWt k a + rowWt k b ≤ M →
      J ∣ (a.1 * W + a.2) →
      J ∣ (b.1 * W + b.2) →
      c ≠ 0 →
      a.1 * b.2 - a.2 * b.1 = Polynomial.C c * J →
      Nonempty (PopovBasis k nodeL wordL) := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro a b c hM hdvd_a hdvd_b hc hdet
      -- Ensure `rowWt k a ≤ rowWt k b` by swapping if necessary:
      suffices hordered : ∀ (a' b' : L[X] × L[X]) (c' : L),
          rowWt k a' + rowWt k b' ≤ M →
          rowWt k a' ≤ rowWt k b' →
          J ∣ (a'.1 * W + a'.2) →
          J ∣ (b'.1 * W + b'.2) →
          c' ≠ 0 →
          a'.1 * b'.2 - a'.2 * b'.1 = Polynomial.C c' * J →
          Nonempty (PopovBasis k nodeL wordL) by
        by_cases hle : rowWt k a ≤ rowWt k b
        · exact hordered a b c hM hle hdvd_a hdvd_b hc hdet
        · refine hordered b a (-c) (by omega) (by omega) hdvd_b hdvd_a (neg_ne_zero.mpr hc) ?_
          rw [map_neg, neg_mul, ← hdet]; ring
      intro a b c hM hle hdvd_a hdvd_b hc hdet
      have hdet_ne0 : a.1 * b.2 - a.2 * b.1 ≠ 0 := by
        rw [hdet]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hJ_ne0
      have ha_ne0 : a ≠ (0, 0) := fun h0 => by
        rw [h0] at hdet_ne0; simp at hdet_ne0
      by_cases hld : lead0 k a * lead1 k b - lead1 k a * lead0 k b ≠ 0
      · -- Leading vectors are linearly independent: Popov reduced!
        have hXdet_deg : (Polynomial.X ^ k * (a.1 * b.2 - a.2 * b.1)).natDegree =
            rowWt k a + rowWt k b := by
          apply le_antisymm
          · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
              coeff_X_pow_mul_det_gt k a b hj
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [coeff_X_pow_mul_det_sum]; exact hld
        have hXdet_deg2 : (Polynomial.X ^ k * (a.1 * b.2 - a.2 * b.1)).natDegree = n + k := by
          rw [hdet, Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero)
            (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hJ_ne0),
            Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul hc, hJ_deg]
          omega
        exact ⟨{
          W := W
          a := a
          b := b
          detCoeff := c
          W_eval := hW_eval
          dvd_a := hdvd_a
          dvd_b := hdvd_b
          detCoeff_ne_zero := hc
          det_eq := hdet
          wt_le := hle
          wt_sum := by omega
        }⟩
      · -- Leading vectors are linearly dependent: reduce `b` by a monomial multiple of `a`!
        push Not at hld
        have hscale : ∃ α : L, lead0 k b = α * lead0 k a ∧ lead1 k b = α * lead1 k a := by
          rcases lead_ne_zero_of_ne_zero k ha_ne0 with h0 | h1
          · refine ⟨lead0 k b / lead0 k a, by field_simp [h0], ?_⟩
            have heq : lead0 k a * lead1 k b = lead1 k a * lead0 k b := sub_eq_zero.mp hld
            rw [div_mul_eq_mul_div, eq_div_iff h0]
            calc lead1 k b * lead0 k a = lead0 k a * lead1 k b := mul_comm _ _
              _ = lead1 k a * lead0 k b := heq
              _ = lead0 k b * lead1 k a := mul_comm _ _
          · refine ⟨lead1 k b / lead1 k a, ?_, by field_simp [h1]⟩
            have heq : lead0 k a * lead1 k b = lead1 k a * lead0 k b := sub_eq_zero.mp hld
            rw [div_mul_eq_mul_div, eq_div_iff h1]
            calc lead0 k b * lead1 k a = lead1 k a * lead0 k b := mul_comm _ _
              _ = lead0 k a * lead1 k b := heq.symm
              _ = lead1 k b * lead0 k a := mul_comm _ _
        obtain ⟨α, hα0, hα1⟩ := hscale
        let s : ℕ := rowWt k b - rowWt k a
        let fac : L[X] := Polynomial.C α * Polynomial.X ^ s
        let b' : L[X] × L[X] := (b.1 - fac * a.1, b.2 - fac * a.2)
        have hdet' : a.1 * b'.2 - a.2 * b'.1 = Polynomial.C c * J := by
          dsimp only [b']; rw [← hdet]; ring
        have hdvd_b' : J ∣ (b'.1 * W + b'.2) := by
          dsimp only [b']
          have heq : (b.1 - fac * a.1) * W + (b.2 - fac * a.2) =
              (b.1 * W + b.2) - fac * (a.1 * W + a.2) := by ring
          rw [heq]; exact dvd_sub hdvd_b (dvd_mul_of_dvd_right hdvd_a fac)
        have hb'_ne0 : b' ≠ (0, 0) := fun h0 => by
          rw [h0] at hdet'
          have hzero : (0 : L[X]) = Polynomial.C c * J := by simpa using hdet'
          exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hJ_ne0 hzero.symm
        -- Every coefficient of `(X^k * b'.1, b'.2)` at index `j ≥ rowWt k b` vanishes!
        have hshift_coeff : ∀ (p : L[X]) (j : ℕ),
            (fac * p).coeff j = if s ≤ j then α * p.coeff (j - s) else 0 := fun p j => by
          dsimp only [fac]
          rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ s), Polynomial.coeff_mul_X_pow']
          split_ifs <;> simp
        have hb'1_ge : ∀ j, rowWt k b ≤ j → (Polynomial.X ^ k * b'.1).coeff j = 0 := fun j hj => by
          dsimp only [b']
          have heq : Polynomial.X ^ k * (b.1 - fac * a.1) =
              Polynomial.X ^ k * b.1 - fac * (Polynomial.X ^ k * a.1) := by ring
          rw [heq, Polynomial.coeff_sub, hshift_coeff (Polynomial.X ^ k * a.1) j,
            ite_eq_left (by dsimp only [s]; omega)]
          by_cases heqj : j = rowWt k b
          · subst heqj
            have hsub : rowWt k b - s = rowWt k a := by dsimp only [s]; omega
            rw [hsub, coeff_X_pow_mul_rowWt, coeff_X_pow_mul_rowWt, hα0, sub_self]
          · have hgt_b : rowWt k b < j := by omega
            have hgt_a : rowWt k a < j - s := by dsimp only [s]; omega
            rw [coeff_X_pow_mul_eq_zero_of_gt k b hgt_b, coeff_X_pow_mul_eq_zero_of_gt k a hgt_a,
              mul_zero, sub_self]
        have hb'2_ge : ∀ j, rowWt k b ≤ j → b'.2.coeff j = 0 := fun j hj => by
          dsimp only [b']
          rw [Polynomial.coeff_sub, hshift_coeff a.2 j, ite_eq_left (by dsimp only [s]; omega)]
          by_cases heqj : j = rowWt k b
          · subst heqj
            have hsub : rowWt k b - s = rowWt k a := by dsimp only [s]; omega
            rw [hsub, coeff_snd_rowWt, coeff_snd_rowWt, hα1, sub_self]
          · have hgt_b : rowWt k b < j := by omega
            have hgt_a : rowWt k a < j - s := by dsimp only [s]; omega
            rw [coeff_snd_eq_zero_of_gt k b hgt_b, coeff_snd_eq_zero_of_gt k a hgt_a,
              mul_zero, sub_self]
        have hwt_b_pos : 0 < rowWt k b := by
          by_contra h0
          have hwt0 : rowWt k b = 0 := by omega
          have h1 : Polynomial.X ^ k * b'.1 = 0 := by
            ext j; exact hb'1_ge j (by omega)
          have hb1 : b'.1 = 0 :=
            (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k Polynomial.X_ne_zero)
          have hb2 : b'.2 = 0 := by
            ext j; exact hb'2_ge j (by omega)
          exact hb'_ne0 (Prod.ext hb1 hb2)
        have hwt_b'_lt : rowWt k b' < rowWt k b := by
          change max (if b'.1 = 0 then 0 else k + b'.1.natDegree) b'.2.natDegree < rowWt k b
          refine max_lt ?_ ?_
          · split_ifs with h1
            · exact hwt_b_pos
            · have hne : Polynomial.X ^ k * b'.1 ≠ 0 :=
                mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) h1
              have hdeg : (Polynomial.X ^ k * b'.1).natDegree = k + b'.1.natDegree := by
                rw [Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) h1,
                  Polynomial.natDegree_X_pow]
              rw [← hdeg]
              by_contra hge; push Not at hge
              exact Polynomial.leadingCoeff_ne_zero.mpr hne (hb'1_ge _ hge)
          · by_cases h2 : b'.2 = 0
            · rw [h2, Polynomial.natDegree_zero]; exact hwt_b_pos
            · by_contra hge; push Not at hge
              exact Polynomial.leadingCoeff_ne_zero.mpr h2 (hb'2_ge _ hge)
        exact ih (rowWt k a + rowWt k b') (by omega) a b' c le_rfl hdvd_a hdvd_b' hc hdet'
  exact hred (rowWt k (1, -W) + rowWt k (0, J)) (1, -W) (0, J) 1 le_rfl
    (by simp) (by simp) one_ne_zero (by simp)

end PopovReduction

/-! ## Section 3: Dichotomy (Branch A Unique Decoder vs Branch B Cancellation & Degree Bound) -/

section Dichotomy

variable {L : Type*} [Field L]

lemma hasseDeriv2_natDegree_le {R : Type*} [CommSemiring R] (f : R[X]) :
    (Polynomial.hasseDeriv 2 f).natDegree ≤ f.natDegree - 2 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [Polynomial.hasseDeriv_coeff]
  have hgt : f.natDegree < n + 2 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

lemma evalPair_natDegree_le {k : ℕ} (r : L[X] × L[X]) {f : L[X]} (hf : f.natDegree ≤ k) :
    (r.1 * f + r.2).natDegree ≤ rowWt k r := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (le_max_right _ _))
  by_cases hr1 : r.1 = 0
  · rw [hr1, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · calc (r.1 * f).natDegree ≤ r.1.natDegree + f.natDegree := Polynomial.natDegree_mul_le
      _ ≤ k + r.1.natDegree := by omega
      _ ≤ rowWt k r := by unfold rowWt; rw [ite_eq_right hr1]; exact le_max_left _ _

lemma subVanishPoly_dvd_evalPair {n : ℕ} {nodeL wordL : Fin n → L}
    (h_inj : Function.Injective nodeL) {W : L[X]} (hW : ∀ i : Fin n, W.eval (nodeL i) = wordL i)
    {r : L[X] × L[X]} (hdvd : vanishPoly nodeL ∣ (r.1 * W + r.2))
    {S : Finset (Fin n)} {f : L[X]} (hmatch : ∀ i ∈ S, f.eval (nodeL i) = wordL i) :
    subVanishPoly nodeL S ∣ (r.1 * f + r.2) := by
  refine subVanishPoly_dvd_of_eval_eq_zero h_inj fun i hi => ?_
  obtain ⟨q, hq⟩ := hdvd
  have hJ0 : (r.1 * W + r.2).eval (nodeL i) = 0 := by
    rw [hq, Polynomial.eval_mul, vanishPoly_eval_eq_zero, zero_mul]
  rw [Polynomial.eval_add, Polynomial.eval_mul, hW i] at hJ0
  rw [Polynomial.eval_add, Polynomial.eval_mul, hmatch i hi]
  exact hJ0

/-- **Branch A (`rowWt k B.a < T`, `T ≤ n`)**: `B.a.1 ≠ 0` unconditionally. -/
lemma PopovBasis.a_fst_ne_zero_of_wt_lt {n k T : ℕ} {nodeL wordL : Fin n → L}
    (B : PopovBasis k nodeL wordL) (hTn : T ≤ n) (hlt : rowWt k B.a < T) :
    B.a.1 ≠ 0 := by
  intro ha0
  have ha2_ne0 : B.a.2 ≠ 0 := fun h2 => by
    have h := B.det_ne_zero
    rw [ha0, h2] at h; simp at h
  have hdvd : vanishPoly nodeL ∣ B.a.2 := by
    have h := B.dvd_a
    rwa [ha0, zero_mul, zero_add] at h
  have hdeg_J : (vanishPoly nodeL).natDegree = n := vanishPoly_natDegree nodeL
  have hdeg_le : (vanishPoly nodeL).natDegree ≤ B.a.2.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd ha2_ne0
  have hwt : B.a.2.natDegree ≤ rowWt k B.a := le_max_right _ _
  omega

/-- **Branch A (`rowWt k B.a < T`)**: every degree-`≤ k` polynomial agreeing with `wordL` on
`≥ T` nodes satisfies `B.a.1 * f + B.a.2 = 0`. -/
lemma PopovBasis.branchA_eval_eq_zero {n k T : ℕ} {nodeL wordL : Fin n → L}
    (h_inj : Function.Injective nodeL) (B : PopovBasis k nodeL wordL)
    (hlt : rowWt k B.a < T)
    {S : Finset (Fin n)} (hS : T ≤ S.card) {f : L[X]} (hf : f.natDegree ≤ k)
    (hmatch : ∀ i ∈ S, f.eval (nodeL i) = wordL i) :
    B.a.1 * f + B.a.2 = 0 := by
  have hdvd : subVanishPoly nodeL S ∣ (B.a.1 * f + B.a.2) :=
    subVanishPoly_dvd_evalPair h_inj B.W_eval B.dvd_a hmatch
  by_contra hne0
  have hdeg_le : S.card ≤ (B.a.1 * f + B.a.2).natDegree := by
    rw [← subVanishPoly_natDegree nodeL S]
    exact Polynomial.natDegree_le_of_dvd hdvd hne0
  have hdeg_ub := evalPair_natDegree_le B.a hf
  omega

/-- **Branch A (`rowWt k B.a < T`, `T ≤ n`)**: at most ONE degree-`≤ k` polynomial matches `wordL`
on `≥ T` nodes! -/
theorem PopovBasis.branchA_unique_decoder {n k T : ℕ} {nodeL wordL : Fin n → L}
    (h_inj : Function.Injective nodeL) (B : PopovBasis k nodeL wordL)
    (hTn : T ≤ n) (hlt : rowWt k B.a < T)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : T ≤ S₁.card) (hS₂ : T ≤ S₂.card)
    {f₁ f₂ : L[X]} (hf₁ : f₁.natDegree ≤ k) (hf₂ : f₂.natDegree ≤ k)
    (hm₁ : ∀ i ∈ S₁, f₁.eval (nodeL i) = wordL i)
    (hm₂ : ∀ i ∈ S₂, f₂.eval (nodeL i) = wordL i) :
    f₁ = f₂ := by
  have h1 := B.branchA_eval_eq_zero h_inj hlt hS₁ hf₁ hm₁
  have h2 := B.branchA_eval_eq_zero h_inj hlt hS₂ hf₂ hm₂
  have hmul : B.a.1 * (f₁ - f₂) = 0 := by
    calc B.a.1 * (f₁ - f₂) = (B.a.1 * f₁ + B.a.2) - (B.a.1 * f₂ + B.a.2) := by ring
      _ = 0 := by rw [h1, h2, sub_self]
  have ha0 : B.a.1 ≠ 0 := B.a_fst_ne_zero_of_wt_lt hTn hlt
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0)

/-- **Branch B (`T ≤ rowWt k B.a`)**: both basis vectors have shifted weight `≤ n + k - T`. -/
lemma PopovBasis.branchB_wt_bounds {n k T : ℕ} {nodeL wordL : Fin n → L}
    (B : PopovBasis k nodeL wordL) (hge : T ≤ rowWt k B.a) :
    rowWt k B.a ≤ n + k - T ∧ rowWt k B.b ≤ n + k - T := by
  have hle := B.wt_le
  have hsum := B.wt_sum
  omega

/-- **Branch B (`T ≤ rowWt k B.a`)**: exact `D_f`-factorization and quotient degree bound
`≤ n + k - 2 * T` for both `a₀ f + a₁` and `b₀ f + b₁`. -/
lemma PopovBasis.branchB_linear_factors {n k T : ℕ} {nodeL wordL : Fin n → L}
    (h_inj : Function.Injective nodeL) (B : PopovBasis k nodeL wordL)
    (hge : T ≤ rowWt k B.a)
    {S : Finset (Fin n)} (hS : T ≤ S.card) {f : L[X]} (hf : f.natDegree ≤ k)
    (hmatch : ∀ i ∈ S, f.eval (nodeL i) = wordL i) :
    (∃ qU : L[X], B.a.1 * f + B.a.2 = subVanishPoly nodeL S * qU ∧ qU.natDegree ≤ n + k - 2 * T) ∧
    (∃ qV : L[X], B.b.1 * f + B.b.2 = subVanishPoly nodeL S * qV ∧ qV.natDegree ≤ n + k - 2 * T) := by
  obtain ⟨hwa, hwb⟩ := B.branchB_wt_bounds hge
  have hDf_ne0 : subVanishPoly nodeL S ≠ 0 := subVanishPoly_ne_zero nodeL S
  have hDf_deg : (subVanishPoly nodeL S).natDegree = S.card := subVanishPoly_natDegree nodeL S
  have hfactor : ∀ (r : L[X] × L[X]), vanishPoly nodeL ∣ (r.1 * B.W + r.2) →
      rowWt k r ≤ n + k - T →
      ∃ q : L[X], r.1 * f + r.2 = subVanishPoly nodeL S * q ∧ q.natDegree ≤ n + k - 2 * T := by
    intro r hdvd hwr
    obtain ⟨q, hq⟩ := subVanishPoly_dvd_evalPair h_inj B.W_eval hdvd hmatch
    refine ⟨q, hq, ?_⟩
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hmul_deg : (subVanishPoly nodeL S).natDegree + q.natDegree = (r.1 * f + r.2).natDegree := by
        rw [hq, Polynomial.natDegree_mul hDf_ne0 hq0]
      have hub := evalPair_natDegree_le r hf
      omega
  exact ⟨hfactor B.a B.dvd_a hwa, hfactor B.b B.dvd_b hwb⟩

/-- **Branch B Shifted Jet Factorization**:
for every `d t : ℕ` with `t ≤ d`, every `(i, r, j, l)` with `i ≤ d - t` and `r + j + l ≤ t`,
and every degree-`≤ k` decoder `f` matching `wordL` on `S` (`T ≤ S.card`), the shifted jet
polynomial `(a₀ f + a₁)^i * (b₀ f + b₁)^(d - t - i) * f^r * (f')^j * (hasseDeriv 2 f)^l`
equals `(subVanishPoly nodeL S)^(d - t) * q` for some `q : L[X]` with
`q.natDegree ≤ (n + k - 2 * T) * (d - t) + k * t`! -/
theorem PopovBasis.branchB_shifted_term_factor {n k T : ℕ} {nodeL wordL : Fin n → L}
    (h_inj : Function.Injective nodeL) (B : PopovBasis k nodeL wordL)
    (hge : T ≤ rowWt k B.a)
    {S : Finset (Fin n)} (hS : T ≤ S.card) {f : L[X]} (hf : f.natDegree ≤ k)
    (hmatch : ∀ i ∈ S, f.eval (nodeL i) = wordL i)
    {d t i r j l : ℕ} (hi : i ≤ d - t) (hrjl : r + j + l ≤ t) :
    ∃ q : L[X],
      (B.a.1 * f + B.a.2) ^ i * (B.b.1 * f + B.b.2) ^ (d - t - i) *
        f ^ r * (f.derivative) ^ j * (Polynomial.hasseDeriv 2 f) ^ l =
        (subVanishPoly nodeL S) ^ (d - t) * q ∧
      q.natDegree ≤ (n + k - 2 * T) * (d - t) + k * t := by
  obtain ⟨⟨qU, hqU_eq, hqU_deg⟩, ⟨qV, hqV_eq, hqV_deg⟩⟩ :=
    B.branchB_linear_factors h_inj hge hS hf hmatch
  let D_f := subVanishPoly nodeL S
  let q : L[X] := qU ^ i * qV ^ (d - t - i) * f ^ r * (f.derivative) ^ j * (Polynomial.hasseDeriv 2 f) ^ l
  refine ⟨q, ?_, ?_⟩
  · dsimp only [q, D_f]
    rw [hqU_eq, hqV_eq, mul_pow, mul_pow]
    have hexp : i + (d - t - i) = d - t := Nat.add_sub_of_le hi
    calc (subVanishPoly nodeL S ^ i * qU ^ i) *
          (subVanishPoly nodeL S ^ (d - t - i) * qV ^ (d - t - i)) *
          f ^ r * f.derivative ^ j * (Polynomial.hasseDeriv 2 f) ^ l
        = (subVanishPoly nodeL S ^ i * subVanishPoly nodeL S ^ (d - t - i)) *
          (qU ^ i * qV ^ (d - t - i) * f ^ r * f.derivative ^ j * (Polynomial.hasseDeriv 2 f) ^ l) := by ring
      _ = subVanishPoly nodeL S ^ (d - t) *
          (qU ^ i * qV ^ (d - t - i) * f ^ r * f.derivative ^ j * (Polynomial.hasseDeriv 2 f) ^ l) := by
            rw [← pow_add, hexp]
  · have hder_deg : f.derivative.natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans hf)
    have hh2_deg : (Polynomial.hasseDeriv 2 f).natDegree ≤ k :=
      (hasseDeriv2_natDegree_le f).trans ((Nat.sub_le _ _).trans hf)
    have hp1 : (qU ^ i).natDegree ≤ i * (n + k - 2 * T) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left i hqU_deg)
    have hp2 : (qV ^ (d - t - i)).natDegree ≤ (d - t - i) * (n + k - 2 * T) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hqV_deg)
    have hp3 : (f ^ r).natDegree ≤ r * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left r hf)
    have hp4 : (f.derivative ^ j).natDegree ≤ j * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hder_deg)
    have hp5 : ((Polynomial.hasseDeriv 2 f) ^ l).natDegree ≤ l * k :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left l hh2_deg)
    have hmul1 : q.natDegree ≤ (qU ^ i).natDegree + (qV ^ (d - t - i)).natDegree +
        (f ^ r).natDegree + (f.derivative ^ j).natDegree + ((Polynomial.hasseDeriv 2 f) ^ l).natDegree := by
      dsimp only [q]
      calc (qU ^ i * qV ^ (d - t - i) * f ^ r * f.derivative ^ j * (Polynomial.hasseDeriv 2 f) ^ l).natDegree
          ≤ (qU ^ i * qV ^ (d - t - i) * f ^ r * f.derivative ^ j).natDegree +
              ((Polynomial.hasseDeriv 2 f) ^ l).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((qU ^ i * qV ^ (d - t - i) * f ^ r).natDegree + (f.derivative ^ j).natDegree) +
              ((Polynomial.hasseDeriv 2 f) ^ l).natDegree := by
              have := Polynomial.natDegree_mul_le (p := qU ^ i * qV ^ (d - t - i) * f ^ r) (q := f.derivative ^ j)
              omega
        _ ≤ (((qU ^ i * qV ^ (d - t - i)).natDegree + (f ^ r).natDegree) + (f.derivative ^ j).natDegree) +
              ((Polynomial.hasseDeriv 2 f) ^ l).natDegree := by
              have := Polynomial.natDegree_mul_le (p := qU ^ i * qV ^ (d - t - i)) (q := f ^ r)
              omega
        _ ≤ _ := by
              have := Polynomial.natDegree_mul_le (p := qU ^ i) (q := qV ^ (d - t - i))
              omega
    have hexp : i + (d - t - i) = d - t := Nat.add_sub_of_le hi
    calc q.natDegree
        ≤ i * (n + k - 2 * T) + (d - t - i) * (n + k - 2 * T) + r * k + j * k + l * k := by omega
      _ = (i + (d - t - i)) * (n + k - 2 * T) + (r + j + l) * k := by ring
      _ = (d - t) * (n + k - 2 * T) + (r + j + l) * k := by rw [hexp]
      _ ≤ (d - t) * (n + k - 2 * T) + t * k := Nat.add_le_add_left (Nat.mul_le_mul_right k hrjl) _
      _ = (n + k - 2 * T) * (d - t) + k * t := by ring

/-- **Master Shifted-Basis Dichotomy**:
for `n` distinct nodes `nodeL`, word `wordL`, and `k < T`, `0 < n + k - 2 * T`, constructs a
Popov reduced basis `B` such that EITHER:
- **Branch A (`rowWt k B.a < T`):** at most ONE degree-`≤ k` polynomial matches `wordL` on `≥ T`
  nodes, OR
- **Branch B (`T ≤ rowWt k B.a`):** `rowWt k B.a ≤ n + k - T`, `rowWt k B.b ≤ n + k - T`, and
  every degree-`≤ k` polynomial `f` matching `wordL` on `S` (`T ≤ S.card`) satisfies the exact
  `(subVanishPoly nodeL S)^(d - t)` factorization with quotient degree
  `≤ (n + k - 2 * T) * (d - t) + k * t` for all `i ≤ d - t`, `r + j + l ≤ t`. -/
theorem shifted_basis_dichotomy {n k T : ℕ} {nodeL : Fin n → L}
    (h_inj : Function.Injective nodeL) (wordL : Fin n → L)
    (hkT : k < T) (hpos : 0 < n + k - 2 * T) :
    ∃ B : PopovBasis k nodeL wordL,
      (rowWt k B.a < T ∧
        ∀ {S₁ S₂ : Finset (Fin n)}, T ≤ S₁.card → T ≤ S₂.card →
        ∀ {f₁ f₂ : L[X]}, f₁.natDegree ≤ k → f₂.natDegree ≤ k →
        (∀ i ∈ S₁, f₁.eval (nodeL i) = wordL i) →
        (∀ i ∈ S₂, f₂.eval (nodeL i) = wordL i) → f₁ = f₂) ∨
      (T ≤ rowWt k B.a ∧ rowWt k B.a ≤ n + k - T ∧ rowWt k B.b ≤ n + k - T ∧
        ∀ {S : Finset (Fin n)}, T ≤ S.card →
        ∀ {f : L[X]}, f.natDegree ≤ k →
        (∀ i ∈ S, f.eval (nodeL i) = wordL i) →
        ∀ {d t i r j l : ℕ}, i ≤ d - t → r + j + l ≤ t →
          ∃ q : L[X],
            (B.a.1 * f + B.a.2) ^ i * (B.b.1 * f + B.b.2) ^ (d - t - i) *
              f ^ r * (f.derivative) ^ j * (Polynomial.hasseDeriv 2 f) ^ l =
              (subVanishPoly nodeL S) ^ (d - t) * q ∧
            q.natDegree ≤ (n + k - 2 * T) * (d - t) + k * t) := by
  obtain ⟨B⟩ := exists_popov_reduced_basis k h_inj wordL
  have hTn : T ≤ n := by omega
  refine ⟨B, ?_⟩
  by_cases hlt : rowWt k B.a < T
  · left
    refine ⟨hlt, fun {_ _} hS₁ hS₂ {_ _} hf₁ hf₂ hm₁ hm₂ =>
      B.branchA_unique_decoder h_inj hTn hlt hS₁ hS₂ hf₁ hf₂ hm₁ hm₂⟩
  · right
    have hge : T ≤ rowWt k B.a := by omega
    obtain ⟨hwa, hwb⟩ := B.branchB_wt_bounds hge
    refine ⟨hge, hwa, hwb, fun {_} hS {_} hf hm {_ _ _ _ _ _} hi hrjl =>
      B.branchB_shifted_term_factor h_inj hge hS hf hm hi hrjl⟩

end Dichotomy

/-! ## Section 4: `Support4Cap`, Shifted Generators in `Poly4` & Pole-Divisor Invariance -/

section FourCapSubmodule

/-- Base function field `K_X = FractionRing L[X]`. -/
abbrev BaseField (L : Type*) [Field L] := FractionRing L[X]

/-- Four-variable jet-and-parameter polynomial ring `K_X[Y, Z, E, z]` (`0=Y, 1=Z, 2=E, 3=z`). -/
abbrev Poly4 (L : Type*) [Field L] := MvPolynomial (Fin 4) (BaseField L)

/-- Four-cap clipped monomial support in `Fin 4` (`0 = Y, 1 = Z, 2 = E, 3 = z`):
`y + z + e ≤ d`, `z + e ≤ t`, `e ≤ u`, `z + 2e ≤ w`, `deg_z ≤ a`. -/
def Support4Cap (d t u w a : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 ≤ d ∧ m 1 + m 2 ≤ t ∧ m 2 ≤ u ∧ m 1 + 2 * m 2 ≤ w ∧ m 3 ≤ a}

theorem support4Cap_finite (d t u w a : ℕ) : (Support4Cap d t u w a).Finite := by
  let box : Finset (Fin 4 →₀ ℕ) :=
    ((Finset.range (d + 1) ×ˢ Finset.range (t + 1) ×ˢ
      Finset.range (u + 1) ×ˢ Finset.range (a + 1))).image fun x =>
        Finsupp.single (0 : Fin 4) x.1 + Finsupp.single (1 : Fin 4) x.2.1 +
        Finsupp.single (2 : Fin 4) x.2.2.1 + Finsupp.single (3 : Fin 4) x.2.2.2
  refine box.finite_toSet.subset fun m hm => ?_
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m 0, m 1, m 2, m 3), ?_, ?_⟩)
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by have := hm.1; omega, by have := hm.2.1; omega,
      by have := hm.2.2.1; omega, by have := hm.2.2.2.2; omega⟩
  · ext k; fin_cases k <;> simp

instance instFiniteSupport4Cap (d t u w a : ℕ) : Finite (Support4Cap d t u w a) :=
  (support4Cap_finite d t u w a).to_subtype

/-- Explicit finite index set of `(i, r, j, l)` tuples for the shifted 4-cap basis:
`i ≤ d - t`, `r + j + l ≤ t`, `j + 2 * l ≤ w`, `l ≤ u`. -/
def shiftedIndex (d t u w : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (d - t + 1) ×ˢ Finset.range (t + 1) ×ˢ
    Finset.range (t + 1) ×ˢ Finset.range (u + 1))).filter fun idx =>
      idx.2.1 + idx.2.2.1 + idx.2.2.2 ≤ t ∧ idx.2.2.1 + 2 * idx.2.2.2 ≤ w

lemma mem_shiftedIndex {d t u w : ℕ} {idx : ℕ × ℕ × ℕ × ℕ} :
    idx ∈ shiftedIndex d t u w ↔
      idx.1 ≤ d - t ∧ idx.2.1 + idx.2.2.1 + idx.2.2.2 ≤ t ∧
      idx.2.2.1 + 2 * idx.2.2.2 ≤ w ∧ idx.2.2.2 ≤ u := by
  unfold shiftedIndex
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

variable {L : Type*} [Field L]

/-- Linear form `r₀(X) * Y + r₁(X)` in `Poly4 L`. -/
def linFormY (r : L[X] × L[X]) : Poly4 L :=
  MvPolynomial.C (algebraMap L[X] (BaseField L) r.1) * MvPolynomial.X 0 +
  MvPolynomial.C (algebraMap L[X] (BaseField L) r.2)

/-- Shifted 4-cap generator `(a₀ Y + a₁)^i * (b₀ Y + b₁)^(d - t - i) * Y^r * Z^j * E^l` in `Poly4 L`. -/
def shiftedGen (a b : L[X] × L[X]) (d t : ℕ) (idx : ℕ × ℕ × ℕ × ℕ) : Poly4 L :=
  linFormY a ^ idx.1 * linFormY b ^ (d - t - idx.1) *
    (MvPolynomial.X 0) ^ idx.2.1 * (MvPolynomial.X 1) ^ idx.2.2.1 * (MvPolynomial.X 2) ^ idx.2.2.2

/-- Jet evaluation compatibility: evaluating `shiftedGen a b d t (i, r, j, l)` at the jet point
`(f, f', hasseDeriv 2 f, z)` equals the image of the shifted univariate polynomial. -/
lemma shiftedGen_aeval_jet (a b : L[X] × L[X]) (d t : ℕ) (idx : ℕ × ℕ × ℕ × ℕ)
    (f : L[X]) (z : BaseField L) :
    let ι := algebraMap L[X] (BaseField L)
    MvPolynomial.aeval ![ι f, ι f.derivative, ι (Polynomial.hasseDeriv 2 f), z]
      (shiftedGen a b d t idx) =
      ι ((a.1 * f + a.2) ^ idx.1 * (b.1 * f + b.2) ^ (d - t - idx.1) *
        f ^ idx.2.1 * f.derivative ^ idx.2.2.1 * (Polynomial.hasseDeriv 2 f) ^ idx.2.2.2) := by
  dsimp only [shiftedGen, linFormY]
  simp only [map_mul, map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private lemma linFormY_support_subset (r : L[X] × L[X]) :
    ∀ m ∈ (linFormY r).support, m 0 ≤ 1 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
  intro m hm
  unfold linFormY at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · rw [MvPolynomial.C_mul_X_eq_monomial] at h1
    have hm_eq : m = Finsupp.single (0 : Fin 4) 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
    subst hm_eq; simp
  · have hm_eq : m = 0 := by
      rw [show MvPolynomial.C (algebraMap L[X] (BaseField L) r.2) =
            MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (algebraMap L[X] (BaseField L) r.2) from
          (congr_fun (MvPolynomial.monomial_zero' (R := BaseField L) (σ := Fin 4)) _).symm] at h2
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
    subst hm_eq; simp

private lemma linFormY_pow_support_subset (r : L[X] × L[X]) (n : ℕ) :
    ∀ m ∈ (linFormY r ^ n).support, m 0 ≤ n ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero, show (1 : Poly4 L) = MvPolynomial.monomial (0 : Fin 4 →₀ ℕ) (1 : BaseField L) from
      ((congr_fun (MvPolynomial.monomial_zero' (R := BaseField L) (σ := Fin 4)) 1).trans
        (map_one MvPolynomial.C)).symm] at hm
    have hm_eq : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq; simp
  | succ n ih =>
    intro m hm
    rw [pow_succ] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    obtain ⟨h10, h11, h12, h13⟩ := ih m₁ hm₁
    obtain ⟨h20, h21, h22, h23⟩ := linFormY_support_subset r m₂ hm₂
    simp only [Finsupp.add_apply]; omega

/-- Every shifted generator `shiftedGen a b d t idx` (`idx ∈ shiftedIndex d t u w`, `t ≤ d`) has
monomial support contained in `Support4Cap d t u w 0`! -/
theorem shiftedGen_support_subset (a b : L[X] × L[X]) {d t u w : ℕ} (htd : t ≤ d)
    {idx : ℕ × ℕ × ℕ × ℕ} (hidx : idx ∈ shiftedIndex d t u w) :
    ∀ m ∈ (shiftedGen a b d t idx).support, m ∈ Support4Cap d t u w 0 := by
  obtain ⟨hi, hrjl, hjw, hlu⟩ := mem_shiftedIndex.mp hidx
  intro m hm
  have hYZE : (MvPolynomial.X (0 : Fin 4) : Poly4 L) ^ idx.2.1 *
      (MvPolynomial.X 1) ^ idx.2.2.1 * (MvPolynomial.X 2) ^ idx.2.2.2 =
      MvPolynomial.monomial
        (Finsupp.single 0 idx.2.1 + Finsupp.single 1 idx.2.2.1 + Finsupp.single 2 idx.2.2.2)
        (1 : BaseField L) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  have hrew : shiftedGen a b d t idx =
      (linFormY a ^ idx.1 * linFormY b ^ (d - t - idx.1)) *
        MvPolynomial.monomial
          (Finsupp.single 0 idx.2.1 + Finsupp.single 1 idx.2.2.1 + Finsupp.single 2 idx.2.2.2)
          (1 : BaseField L) := by
    unfold shiftedGen
    rw [← hYZE]; ring
  rw [hrew] at hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  obtain ⟨ma, hma, mb, hmb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm₁)
  obtain ⟨ha0, ha1, ha2, ha3⟩ := linFormY_pow_support_subset a idx.1 ma hma
  obtain ⟨hb0, hb1, hb2, hb3⟩ := linFormY_pow_support_subset b (d - t - idx.1) mb hmb
  have hm₂_eq : m₂ = Finsupp.single (0 : Fin 4) idx.2.1 + Finsupp.single (1 : Fin 4) idx.2.2.1 +
      Finsupp.single (2 : Fin 4) idx.2.2.2 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
  subst hm₂_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Finsupp.add_apply] <;> omega

/-- Key 2×2 inversion lemma over `BaseField L`: when `a.1 * b.2 - a.2 * b.1 ≠ 0`, every power
`Y^y₁` (`y₁ ≤ M`) lies in the `BaseField L`-span of `{ (a₀ Y + a₁)^i * (b₀ Y + b₁)^(M - i) | i ≤ M }`! -/
private lemma X0_pow_mem_span_linFormY {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {M y₁ : ℕ} (hy : y₁ ≤ M) :
    (MvPolynomial.X (0 : Fin 4) : Poly4 L) ^ y₁ ∈
      Submodule.span (BaseField L)
        ((Finset.range (M + 1)).image (fun i => linFormY a ^ i * linFormY b ^ (M - i)) : Set (Poly4 L)) := by
  let ι := algebraMap L[X] (BaseField L)
  let α₀ : BaseField L := ι a.1
  let α₁ : BaseField L := ι a.2
  let β₀ : BaseField L := ι b.1
  let β₁ : BaseField L := ι b.2
  let Δ : BaseField L := α₀ * β₁ - α₁ * β₀
  have hΔ : Δ ≠ 0 := by
    have hEq : Δ = ι (a.1 * b.2 - a.2 * b.1) := by dsimp only [Δ, α₀, α₁, β₀, β₁]; simp
    rw [hEq]
    exact (map_ne_zero_iff ι (IsFractionRing.injective L[X] (BaseField L))).mpr hdet
  have hY : (MvPolynomial.X (0 : Fin 4) : Poly4 L) =
      (β₁ / Δ) • linFormY a + (-α₁ / Δ) • linFormY b := by
    unfold linFormY
    simp only [MvPolynomial.smul_eq_C_mul]
    have hc1 : (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₀ +
        MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₀ : Poly4 L) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h1 : β₁ / Δ * α₀ + -α₁ / Δ * β₀ = 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
        dsimp only [Δ]; ring
      rw [h1, map_one]
    have hc0 : (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₁ +
        MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₁ : Poly4 L) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h0 : β₁ / Δ * α₁ + -α₁ / Δ * β₁ = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show β₁ * α₁ + -α₁ * β₁ = 0 by ring, zero_div]
      rw [h0, map_zero]
    calc (MvPolynomial.X (0 : Fin 4) : Poly4 L)
        = (1 : Poly4 L) * MvPolynomial.X 0 + 0 := by ring
      _ = (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₀ +
            MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₀) * MvPolynomial.X 0 +
          (MvPolynomial.C (β₁ / Δ) * MvPolynomial.C α₁ +
            MvPolynomial.C (-α₁ / Δ) * MvPolynomial.C β₁) := by rw [hc1, hc0]
      _ = _ := by dsimp only [α₀, α₁, β₀, β₁]; ring
  have h1 : (1 : Poly4 L) = (-β₀ / Δ) • linFormY a + (α₀ / Δ) • linFormY b := by
    unfold linFormY
    simp only [MvPolynomial.smul_eq_C_mul]
    have hc1 : (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₀ +
        MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₀ : Poly4 L) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h0 : -β₀ / Δ * α₀ + α₀ / Δ * β₀ = 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show -β₀ * α₀ + α₀ * β₀ = 0 by ring, zero_div]
      rw [h0, map_zero]
    have hc0 : (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₁ +
        MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₁ : Poly4 L) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h1' : -β₀ / Δ * α₁ + α₀ / Δ * β₁ = 1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
        dsimp only [Δ]; ring
      rw [h1', map_one]
    calc (1 : Poly4 L)
        = (0 : Poly4 L) * MvPolynomial.X 0 + 1 := by ring
      _ = (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₀ +
            MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₀) * MvPolynomial.X 0 +
          (MvPolynomial.C (-β₀ / Δ) * MvPolynomial.C α₁ +
            MvPolynomial.C (α₀ / Δ) * MvPolynomial.C β₁) := by rw [hc1, hc0]
      _ = _ := by dsimp only [α₀, α₁, β₀, β₁]; ring
  have hprod : (MvPolynomial.X (0 : Fin 4) : Poly4 L) ^ y₁ =
      ((β₁ / Δ) • linFormY a + (-α₁ / Δ) • linFormY b) ^ y₁ *
      ((-β₀ / Δ) • linFormY a + (α₀ / Δ) • linFormY b) ^ (M - y₁) := by
    rw [← hY, ← h1, one_pow, mul_one]
  rw [hprod, add_pow, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hp_le : p ≤ y₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq_le : q ≤ M - y₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hpq_le : p + q ≤ M := by omega
  have hrem : (y₁ - p) + (M - y₁ - q) = M - (p + q) := by omega
  let coeff : BaseField L :=
    (β₁ / Δ) ^ p * (-α₁ / Δ) ^ (y₁ - p) * (Nat.choose y₁ p : BaseField L) *
    ((-β₀ / Δ) ^ q * (α₀ / Δ) ^ (M - y₁ - q) * (Nat.choose (M - y₁) q : BaseField L))
  have hterm : ((β₁ / Δ) • linFormY a) ^ p * ((-α₁ / Δ) • linFormY b) ^ (y₁ - p) *
        (Nat.choose y₁ p : Poly4 L) *
      (((-β₀ / Δ) • linFormY a) ^ q * ((α₀ / Δ) • linFormY b) ^ (M - y₁ - q) *
        (Nat.choose (M - y₁) q : Poly4 L)) =
      coeff • (linFormY a ^ (p + q) * linFormY b ^ (M - (p + q))) := by
    dsimp only [coeff]
    rw [show (Nat.choose y₁ p : Poly4 L) = MvPolynomial.C (Nat.choose y₁ p : BaseField L) from
          (map_natCast (MvPolynomial.C : BaseField L →+* Poly4 L) _).symm,
      show (Nat.choose (M - y₁) q : Poly4 L) = MvPolynomial.C (Nat.choose (M - y₁) q : BaseField L) from
          (map_natCast (MvPolynomial.C : BaseField L →+* Poly4 L) _).symm]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    rw [← hrem, pow_add, pow_add]
    ring
  rw [hterm]
  refine Submodule.smul_mem _ coeff (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p + q, Finset.mem_range.mpr (by omega), rfl⟩)

/-- **Exact Four-Cap `BaseField L`-Submodule Equality**:
whenever `a.1 * b.2 - a.2 * b.1 ≠ 0` and `t ≤ d`, the shifted generators
`{ shiftedGen a b d t idx | idx ∈ shiftedIndex d t u w }` generate the **exact same**
`BaseField L`-submodule of `Poly4 L` as `{ monomial m 1 | m ∈ Support4Cap d t u w 0 }`! -/
theorem shiftedGen_span_eq_support4Cap_span {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {d t u w : ℕ} (htd : t ≤ d) :
    Submodule.span (BaseField L)
      (((shiftedIndex d t u w).image (shiftedGen a b d t) : Finset (Poly4 L)) : Set (Poly4 L)) =
    Submodule.span (BaseField L)
      ((fun m => MvPolynomial.monomial m (1 : BaseField L)) '' Support4Cap d t u w 0) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro p hp
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    rw [MvPolynomial.as_sum (p := shiftedGen a b d t idx)]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmem : m ∈ Support4Cap d t u w 0 := shiftedGen_support_subset a b htd hidx m hm
    have hsmul : MvPolynomial.monomial m ((shiftedGen a b d t idx).coeff m) =
        ((shiftedGen a b d t idx).coeff m) • MvPolynomial.monomial m (1 : BaseField L) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmem, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hm012 : m 0 + m 1 + m 2 ≤ d := hm.1
    have hm12 : m 1 + m 2 ≤ t := hm.2.1
    have hm2 : m 2 ≤ u := hm.2.2.1
    have hm12w : m 1 + 2 * m 2 ≤ w := hm.2.2.2.1
    have hm3 : m 3 = 0 := Nat.eq_zero_of_le_zero hm.2.2.2.2
    let y₁ : ℕ := min (m 0) (d - t)
    let r : ℕ := m 0 - y₁
    have hy₁_le : y₁ ≤ d - t := min_le_right _ _
    have hy₁_add_r : y₁ + r = m 0 := Nat.add_sub_of_le (min_le_left _ _)
    have hrjl : r + m 1 + m 2 ≤ t := by
      dsimp only [r, y₁]
      by_cases hcmp : m 0 ≤ d - t
      · rw [min_eq_left hcmp]; omega
      · rw [min_eq_right (le_of_not_ge hcmp)]; omega
    let tail : Poly4 L :=
      (MvPolynomial.X 0) ^ r * (MvPolynomial.X 1) ^ (m 1) * (MvPolynomial.X 2) ^ (m 2)
    have hmon_eq : MvPolynomial.monomial m (1 : BaseField L) =
        (MvPolynomial.X (0 : Fin 4) : Poly4 L) ^ y₁ * tail := by
      have hm_decomp : m = Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single (1 : Fin 4) (m 1) +
          Finsupp.single (2 : Fin 4) (m 2) := by
        ext k; fin_cases k <;> simp [hm3]
      dsimp only [tail]
      conv_lhs => rw [hm_decomp, ← hy₁_add_r]
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        Finsupp.single_add, add_assoc]
    dsimp only
    rw [hmon_eq]
    have hmem_y₁ := X0_pow_mem_span_linFormY hdet hy₁_le
    refine Submodule.span_induction
      (p := fun q _ => q * tail ∈ Submodule.span (BaseField L)
        (((shiftedIndex d t u w).image (shiftedGen a b d t) : Finset (Poly4 L)) : Set (Poly4 L)))
      ?_ ?_ ?_ ?_ hmem_y₁
    · intro q hq
      obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      have hi_le : i ≤ d - t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
      have hidx_mem : (i, r, m 1, m 2) ∈ shiftedIndex d t u w :=
        mem_shiftedIndex.mpr ⟨hi_le, hrjl, hm12w, hm2⟩
      have hgen_eq : linFormY a ^ i * linFormY b ^ (d - t - i) * tail =
          shiftedGen a b d t (i, r, m 1, m 2) := by
        dsimp only [tail, shiftedGen]; ring
      rw [hgen_eq]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hidx_mem))
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- `1` lies in the `BaseField L`-span of the shifted generators whenever `det(a, b) ≠ 0` and
`t ≤ d`. -/
theorem one_mem_shiftedGen_span {a b : L[X] × L[X]}
    (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {d t u w : ℕ} (htd : t ≤ d) :
    (1 : Poly4 L) ∈ Submodule.span (BaseField L)
      (((shiftedIndex d t u w).image (shiftedGen a b d t) : Finset (Poly4 L)) : Set (Poly4 L)) := by
  rw [shiftedGen_span_eq_support4Cap_span hdet htd]
  refine Submodule.subset_span ⟨0, ?_, ?_⟩
  · simp [Support4Cap]
  · exact (congr_fun (MvPolynomial.monomial_zero' (R := BaseField L) (σ := Fin 4)) 1).trans
      (map_one MvPolynomial.C)

/-- **Ultrametric Pole-Valuation Invariance**:
for ANY `BaseField L`-algebra `E` with a valuation `v` trivial on `BaseField L` and ANY
`BaseField L`-algebra homomorphism `φ : Poly4 L →ₐ[BaseField L] E`, two finite sets of
polynomials with equal `BaseField L`-span have the EXACT SAME supremum valuation under `v ∘ φ`! -/
theorem sup_val_eq_of_span_eq {E Γ₀ : Type*} [Field E] [Algebra (BaseField L) E]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (hv_const : ∀ c : BaseField L, c ≠ 0 → v (algebraMap (BaseField L) E c) = 1)
    (φ : Poly4 L →ₐ[BaseField L] E)
    {A B : Finset (Poly4 L)}
    (hspan : Submodule.span (BaseField L) (A : Set (Poly4 L)) =
      Submodule.span (BaseField L) (B : Set (Poly4 L))) :
    A.sup (fun p => v (φ p)) = B.sup (fun p => v (φ p)) := by
  have hle : ∀ (X Y : Finset (Poly4 L)),
      Submodule.span (BaseField L) (X : Set (Poly4 L)) ≤
        Submodule.span (BaseField L) (Y : Set (Poly4 L)) →
      X.sup (fun p => v (φ p)) ≤ Y.sup (fun p => v (φ p)) := by
    intro X Y hXY
    refine Finset.sup_le fun p hp => ?_
    have hpY : p ∈ Submodule.span (BaseField L) (Y : Set (Poly4 L)) :=
      hXY (Submodule.subset_span (Finset.mem_coe.mpr hp))
    refine Submodule.span_induction
      (p := fun q _ => v (φ q) ≤ Y.sup (fun r => v (φ r))) ?_ ?_ ?_ ?_ hpY
    · intro q hq; exact Finset.le_sup (f := fun r => v (φ r)) (Finset.mem_coe.mp hq)
    · rw [map_zero, map_zero]; exact zero_le
    · intro x y _ _ hx hy
      rw [map_add]
      exact (v.map_add (φ x) (φ y)).trans (max_le hx hy)
    · intro c x _ hx
      rw [Algebra.smul_def, map_mul, map_mul]
      by_cases hc : c = 0
      · rw [hc, map_zero, map_zero, map_zero, zero_mul]; exact zero_le
      · have hcomm : φ (algebraMap (BaseField L) (Poly4 L) c) = algebraMap (BaseField L) E c :=
          φ.commutes c
        rw [hcomm, hv_const c hc, one_mul]; exact hx
  exact le_antisymm (hle A B hspan.le) (hle B A hspan.ge)

/-- **Shifted-Basis Pole-Divisor Invariance on Any Curve Over `BaseField L`**:
for any `BaseField L`-algebra `E`, `φ : Poly4 L →ₐ[BaseField L] E`, and valuation `v` trivial on
`BaseField L`, the supremum valuation over `{ shiftedGen a b d t idx | idx ∈ shiftedIndex d t u w }`
equals the supremum valuation over `{ monomial m 1 | m ∈ Support4Cap d t u w 0 }`! -/
theorem shiftedGen_sup_val_eq_support4Cap {E Γ₀ : Type*} [Field E] [Algebra (BaseField L) E]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (hv_const : ∀ c : BaseField L, c ≠ 0 → v (algebraMap (BaseField L) E c) = 1)
    (φ : Poly4 L →ₐ[BaseField L] E)
    {a b : L[X] × L[X]} (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0) {d t u w : ℕ} (htd : t ≤ d) :
    ((shiftedIndex d t u w).image (shiftedGen a b d t)).sup (fun p => v (φ p)) =
      ((support4Cap_finite d t u w 0).toFinset.image
        (fun m => MvPolynomial.monomial m (1 : BaseField L))).sup (fun p => v (φ p)) := by
  refine sup_val_eq_of_span_eq v hv_const φ ?_
  rw [shiftedGen_span_eq_support4Cap_span hdet htd]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_image]

end FourCapSubmodule

end

end Koala7014.ShiftedBasis
