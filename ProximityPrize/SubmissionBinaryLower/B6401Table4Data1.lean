import ProximityPrize.SubmissionBinaryLower.B6401Table4Base
import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.B6401ResultantOrd
import ProximityPrize.SubmissionBinaryLower.B6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.B6401IntFarkas
import ProximityPrize.SubmissionBinaryLower.B6401T4Grid
import ProximityPrize.SubmissionBinaryLower.P64Incidence
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024

/-!
# Table 4 Common `ker(D)` `(d₁ = 4, d₀ ≤ 5)` Algebra, Resultant Bounds, `det`, and `p0_zero`

Provides the shared algebraic foundation for all 120 Table 4 branches (`B6401Table4NonK` and
`B6401Table4K`), plus complete proofs for `T4ABranch.det` and `T4ABranch.p0Zero`:
1. `SparseRow` / `baseT4Rows` satisfaction bridge matching `B6401IntFarkas.checkT4Bucket_sound`
   and `B6401T4Rows.buildT4ARows` / `buildT4BRows` definitionally.
2. Exact char-2 polynomial helpers (`sqrtPoly`, `evenPart`, `oddPart`, `sum_ord_le_natDegree`).
3. Extraction of `P_j, C_j, B_j, g_j` (`j : Fin 3`) from `f_coord : KerDIdx wY W_F 1 → Fld`
   (`W_F < 6 * wY - 1`), exact degree bounds, and shifted `(A0_j, A1_j, B^{sh}_j)` local orders.
4. Universal formal `(5, 4)` Sylvester resultant theorems:
   - `f1_eval_P_ne_zero`,
   - `natDegree_resultant_5_4_le_sylvester` (`deg_X(Res_Y) ≤ 8 W_F - 20 wY + 4 + deg_X(g_4)`),
   - `pow_dvd_resultant_5_4_U0` (`1, 11, 29 + 18(k - 3)`) and `_U1` (`4, 16, 34 + 18(k - 3)`).
5. `T4ABranch.det` (`det M ≠ 0`) and `T4ABranch.p0Zero` (`det M = 0, p = 0`) satisfaction proofs.
6. `KerD45Syzygy` (`det M = 0, p ≠ 0, U(X, P) ≠ 0`): exact coprime `(p, c, b)`, reduced minors
   `M21, M20, M10`, `Res_Y = H1 * Q2(X^2)^2`, squarefree `D2 = gcd(p, q)` & `D1 = sqrtPoly D2`,
   `D1 ∣ g_j, R, U_P`, `D1^5 ∣ H1`, all shifted local order bounds, and all degree bounds.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Table4Common

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401Params hiding D
open B6401KerDOrders B6401IntFarkas B6401T4Rows
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


/-- Bundled Table 4 input data for a single specialized `z`:
`F ∈ K_{W_F}(1)` with `W_F < 6 * wY - 1`, `deg_Y(f_1) = 4`, `Res_Y^{(5, 4)}(f_0, f_1) ≠ 0`,
and an agreement polynomial `P` (`deg P ≤ wY`) with `evalContact F P = 0` and `|A_z| ≥ A`. -/
structure KerD45Data where
  W_F : ℕ
  hWF_lo : 5 * wY ≤ W_F + 1
  hWF_hi : W_F + 1 < 6 * wY
  f_coord : KerDIdx wY W_F 1 → Fld
  y : Idx → Fld
  k : Idx → ℕ
  hvan : ∀ i : Idx,
    twOrdGE (∑ e : KerDIdx wY W_F 1, locC (f_coord e) * kerDLocalPoly (BinaryIRSProfile.domain i) (y i) e.1) (k i)
  P : Fld[X]
  hPdeg : P.natDegree ≤ wY
  Az : Finset Idx
  hAz_card : A ≤ Az.card
  hagree : ∀ i ∈ Az, P.eval (BinaryIRSProfile.domain i) = y i
  hFvan : evalContact (∑ e : KerDIdx wY W_F 1, cC (f_coord e) * kerDBasisPoly e.1) P = 0
  hf1_deg : ((∑ e : KerDIdx wY W_F 1, cC (f_coord e) * kerDBasisPoly e.1).coeff 1).natDegree = 4
  hRes_ne : Polynomial.resultant
      ((∑ e : KerDIdx wY W_F 1, cC (f_coord e) * kerDBasisPoly e.1).coeff 0)
      ((∑ e : KerDIdx wY W_F 1, cC (f_coord e) * kerDBasisPoly e.1).coeff 1) 5 4 ≠ 0

namespace KerD45Data

variable (D : KerD45Data)

noncomputable def F : ContactPoly Fld :=
  ∑ e : KerDIdx wY D.W_F 1, cC (D.f_coord e) * kerDBasisPoly e.1

noncomputable def f0 : BiPoly Fld := D.F.coeff 0
noncomputable def f1 : BiPoly Fld := D.F.coeff 1
noncomputable def ResY : Fld[X] := Polynomial.resultant D.f0 D.f1 5 4

lemma hwY_pos (_ : KerD45Data) : 0 < wY := by norm_num [wY]

/-- Extracted `P_j(T)` (`j ∈ {0, 1, 2}`): coefficient of `Y^(2j)` in `f0(X, Y)` as a polynomial in `T = X^2`. -/
noncomputable def Pj (j : Fin 3) : Fld[X] :=
  ∑ e : KerDIdx wY D.W_F 1,
    if e.1.1 = 0 ∧ e.1.2.1 = 0 ∧ e.1.2.2.1 = j.val then monomial e.1.2.2.2 (D.f_coord e) else 0

/-- Extracted `C_j(T)` (`j ∈ {0, 1, 2}`): even-`X` part of `Y^(2j)` in `f1(X, Y)`. -/
noncomputable def Cj (j : Fin 3) : Fld[X] :=
  ∑ e : KerDIdx wY D.W_F 1,
    if e.1.1 = 1 ∧ e.1.2.1 = 0 ∧ e.1.2.2.1 = j.val then monomial e.1.2.2.2 (D.f_coord e) else 0

/-- Extracted `B_j(T)` (`j ∈ {0, 1, 2}`): coefficient of `Y^(2j+1)` in `f0` (and odd-`X` part of `Y^(2j)` in `f1`). -/
noncomputable def Bj (j : Fin 3) : Fld[X] :=
  ∑ e : KerDIdx wY D.W_F 1,
    if e.1.1 = 0 ∧ e.1.2.1 = 1 ∧ e.1.2.2.1 = j.val then monomial e.1.2.2.2 (D.f_coord e) else 0

/-- `g_j(X) = C_j(X^2) + X B_j(X^2)` (`j = 0, 1, 2` correspond to `g_0, g_2, g_4`). -/
noncomputable def gj (j : Fin 3) : Fld[X] :=
  (D.Cj j).comp (X ^ 2) + X * (D.Bj j).comp (X ^ 2)

lemma e_b_lt_three (e : KerDIdx wY D.W_F 1) : e.1.2.2.1 < 3 := by
  have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  have hhi := D.hWF_hi
  have hw : 1 ≤ wY := by norm_num [wY]
  have : 2 * e.1.2.2.1 * wY ≤ D.W_F := by omega
  nlinarith


lemma coeff_Pj (j : Fin 3) (a : ℕ) :
    (D.Pj j).coeff a = ∑ e : KerDIdx wY D.W_F 1,
      if e.1.1 = 0 ∧ e.1.2.1 = 0 ∧ e.1.2.2.1 = j.val ∧ e.1.2.2.2 = a then D.f_coord e else 0 := by
  unfold Pj; rw [finset_sum_coeff]; apply Finset.sum_congr rfl; intro e _
  split_ifs with h1 h2 <;> simp_all [coeff_monomial]

lemma coeff_Cj (j : Fin 3) (a : ℕ) :
    (D.Cj j).coeff a = ∑ e : KerDIdx wY D.W_F 1,
      if e.1.1 = 1 ∧ e.1.2.1 = 0 ∧ e.1.2.2.1 = j.val ∧ e.1.2.2.2 = a then D.f_coord e else 0 := by
  unfold Cj; rw [finset_sum_coeff]; apply Finset.sum_congr rfl; intro e _
  split_ifs with h1 h2 <;> simp_all [coeff_monomial]

lemma coeff_Bj (j : Fin 3) (a : ℕ) :
    (D.Bj j).coeff a = ∑ e : KerDIdx wY D.W_F 1,
      if e.1.1 = 0 ∧ e.1.2.1 = 1 ∧ e.1.2.2.1 = j.val ∧ e.1.2.2.2 = a then D.f_coord e else 0 := by
  unfold Bj; rw [finset_sum_coeff]; apply Finset.sum_congr rfl; intro e _
  split_ifs with h1 h2 <;> simp_all [coeff_monomial]

attribute [irreducible] Pj Cj Bj

lemma two_mul_natDegree_Pj_le (j : Fin 3) : 2 * (D.Pj j).natDegree ≤ D.W_F - 2 * j.val * wY := by
  by_cases h0 : D.Pj j = 0
  · simp [h0]
  · have hnz : (D.Pj j).coeff (D.Pj j).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
    rw [coeff_Pj] at hnz
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at he with hc
    · have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      rcases hc with ⟨h1, h2, h3, h4⟩
      rw [h1, h2, h3, h4] at hm
      simp only [zero_mul, zero_add] at hm
      omega
    · exact absurd rfl he

lemma two_mul_natDegree_Cj_le (j : Fin 3) :
    2 * (D.Cj j).natDegree ≤ D.W_F + 1 - (2 * j.val + 1) * wY := by
  by_cases h0 : D.Cj j = 0
  · simp [h0]
  · have hnz : (D.Cj j).coeff (D.Cj j).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
    rw [coeff_Cj] at hnz
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at he with hc
    · have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      rcases hc with ⟨h1, h2, h3, h4⟩
      rw [h1, h2, h3, h4] at hm
      have hw : 1 ≤ wY := by norm_num [wY]
      have h1w : 1 ≤ (2 * j.val + 1) * wY := by nlinarith
      have hcost : 1 * (wY - 1) + 0 * wY + 2 * j.val * wY = (2 * j.val + 1) * wY - 1 := by
        zify [hw, h1w]; ring
      omega
    · exact absurd rfl he

lemma two_mul_natDegree_Bj_le (j : Fin 3) :
    2 * (D.Bj j).natDegree ≤ D.W_F - (2 * j.val + 1) * wY := by
  by_cases h0 : D.Bj j = 0
  · simp [h0]
  · have hnz : (D.Bj j).coeff (D.Bj j).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
    rw [coeff_Bj] at hnz
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at he with hc
    · have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      rcases hc with ⟨h1, h2, h3, h4⟩
      rw [h1, h2, h3, h4] at hm
      simp only [zero_mul, zero_add] at hm
      have : 1 * wY + 2 * j.val * wY = (2 * j.val + 1) * wY := by ring
      omega
    · exact absurd rfl he

lemma five_wY_le_of_Bj2_ne_zero (hB2 : D.Bj 2 ≠ 0) : 5 * wY ≤ D.W_F := by
  have hnz : (D.Bj 2).coeff (D.Bj 2).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB2
  rw [coeff_Bj] at hnz
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  · have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4] at hm
    simp only [Fin.val_two, zero_mul, zero_add] at hm
    omega
  · exact absurd rfl he

lemma natDegree_gj_le (j : Fin 3) :
    (D.gj j).natDegree ≤ D.W_F + 1 - (2 * j.val + 1) * wY := by
  have h1 := D.two_mul_natDegree_Cj_le j
  have h2 := D.two_mul_natDegree_Bj_le j
  have h3 := natDegree_even_odd_le (D.Cj j) (D.Bj j)
  change (D.gj j).natDegree ≤ _ at h3
  have hle : (2 * j.val + 1) * wY ≤ D.W_F + 1 := by
    have := D.hWF_lo; have := j.isLt; nlinarith
  by_cases hB : D.Bj j = 0
  · simp only [hB, ↓reduceIte] at h3; omega
  · simp only [hB, ↓reduceIte] at h3
    have hleB : (2 * j.val + 1) * wY ≤ D.W_F := by
      have hnz : (D.Bj j).coeff (D.Bj j).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB
      rw [coeff_Bj] at hnz
      obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      split_ifs at he with hc
      · have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
        rcases hc with ⟨h1, h2, h3, h4⟩
        rw [h1, h2, h3, h4] at hm
        simp only [zero_mul, zero_add] at hm
        have : 1 * wY + 2 * j.val * wY = (2 * j.val + 1) * wY := by ring
        omega
      · exact absurd rfl he
    omega

lemma f0_eq_sum :
    D.f0 = ∑ j : Fin 3, (C ((D.Pj j).comp (X ^ 2)) * X ^ (2 * j.val) +
      C ((D.Bj j).comp (X ^ 2)) * X ^ (2 * j.val + 1)) := by
  apply Polynomial.ext; intro m
  apply Polynomial.ext; intro i
  have hL : (D.f0.coeff m).coeff i = ((D.F.coeff 0).coeff m).coeff i := rfl
  rw [hL, show D.F = ∑ e : KerDIdx wY D.W_F 1, cC (D.f_coord e) * kerDBasisPoly e.1 from rfl,
    coeff_sum_kerDBasisPoly D.hwY_pos]
  rw [finset_sum_coeff, finset_sum_coeff]
  simp_rw [coeff_add, coeff_C_mul_X_pow]
  by_cases h00 : m % 2 = 0 ∧ i % 2 = 0
  · simp only [h00, and_self, ↓reduceIte]
    have hRHS : (∑ j : Fin 3, ((if m = 2 * j.val then (D.Pj j).comp (X ^ 2) else 0).coeff i +
        (if m = 2 * j.val + 1 then (D.Bj j).comp (X ^ 2) else 0).coeff i)) =
        if hm3 : m / 2 < 3 then (D.Pj ⟨m / 2, hm3⟩).coeff (i / 2) else 0 := by
      by_cases hm3 : m / 2 < 3
      · rw [dif_pos hm3, Finset.sum_eq_single ⟨m / 2, hm3⟩]
        · have hm2 : m = 2 * (⟨m / 2, hm3⟩ : Fin 3).val := by dsimp; omega
          have hmne : m ≠ 2 * (⟨m / 2, hm3⟩ : Fin 3).val + 1 := by dsimp; omega
          rw [if_pos hm2, if_neg hmne, coeff_zero, add_zero]
          have hi2 : i = 2 * (i / 2) := by omega
          conv_lhs => rw [hi2]
          rw [comp_X_sq_coeff_even]
        · intro j _ hne
          have h1 : m ≠ 2 * j.val := by intro h; apply hne; ext; dsimp; have := h00.1; omega
          have h2 : m ≠ 2 * j.val + 1 := by have := h00.1; omega
          rw [if_neg h1, if_neg h2, coeff_zero, add_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hm3]; apply Finset.sum_eq_zero; intro j _
        have h1 : m ≠ 2 * j.val := by have := j.isLt; omega
        have h2 : m ≠ 2 * j.val + 1 := by have := h00.1; omega
        rw [if_neg h1, if_neg h2, coeff_zero, add_zero]
    rw [hRHS]
    split_ifs with hmem hm3
    · rw [coeff_Pj, Finset.sum_eq_single ⟨(0, 0, m / 2, i / 2), hmem⟩]
      · simp
      · intro e _ hne
        split_ifs with hc
        · exfalso; apply hne; apply Subtype.ext
          rcases e with ⟨⟨k1, r1, b1, a1⟩, _⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · exfalso; exact hm3 (D.e_b_lt_three ⟨(0, 0, m / 2, i / 2), hmem⟩)
    · rw [coeff_Pj]; symm; apply Finset.sum_eq_zero; intro e _
      split_ifs with hc
      · exfalso; apply hmem
        rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; exact he
      · rfl
    · rfl
  · simp only [h00, ↓reduceIte]
    by_cases h10 : m % 2 = 1 ∧ i % 2 = 0
    · simp only [h10, and_self, ↓reduceIte]
      have hRHS : (∑ j : Fin 3, ((if m = 2 * j.val then (D.Pj j).comp (X ^ 2) else 0).coeff i +
          (if m = 2 * j.val + 1 then (D.Bj j).comp (X ^ 2) else 0).coeff i)) =
          if hm3 : m / 2 < 3 then (D.Bj ⟨m / 2, hm3⟩).coeff (i / 2) else 0 := by
        by_cases hm3 : m / 2 < 3
        · rw [dif_pos hm3, Finset.sum_eq_single ⟨m / 2, hm3⟩]
          · have hm2 : m = 2 * (⟨m / 2, hm3⟩ : Fin 3).val + 1 := by dsimp; omega
            have hmne : m ≠ 2 * (⟨m / 2, hm3⟩ : Fin 3).val := by dsimp; omega
            rw [if_neg hmne, if_pos hm2, coeff_zero, zero_add]
            have hi2 : i = 2 * (i / 2) := by omega
            conv_lhs => rw [hi2]
            rw [comp_X_sq_coeff_even]
          · intro j _ hne
            have h1 : m ≠ 2 * j.val := by have := h10.1; omega
            have h2 : m ≠ 2 * j.val + 1 := by intro h; apply hne; ext; dsimp; have := h10.1; omega
            rw [if_neg h1, if_neg h2, coeff_zero, add_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dif_neg hm3]; apply Finset.sum_eq_zero; intro j _
          have h1 : m ≠ 2 * j.val := by have := h10.1; omega
          have h2 : m ≠ 2 * j.val + 1 := by have := j.isLt; omega
          rw [if_neg h1, if_neg h2, coeff_zero, add_zero]
      rw [hRHS]
      split_ifs with hmem hm3
      · rw [coeff_Bj, Finset.sum_eq_single ⟨(0, 1, m / 2, i / 2), hmem⟩]
        · simp
        · intro e _ hne
          split_ifs with hc
          · exfalso; apply hne; apply Subtype.ext
            rcases e with ⟨⟨k1, r1, b1, a1⟩, _⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · exfalso; exact hm3 (D.e_b_lt_three ⟨(0, 1, m / 2, i / 2), hmem⟩)
      · rw [coeff_Bj]; symm; apply Finset.sum_eq_zero; intro e _
        split_ifs with hc
        · exfalso; apply hmem
          rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; exact he
        · rfl
      · rfl
    · simp only [h10, ↓reduceIte]
      have hi_odd : i % 2 = 1 := by omega
      have h0_lt : ¬ (0 < (0 : ℕ)) := by omega
      simp only [h0_lt, and_false, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro j _
      have hA : (if m = 2 * j.val then (D.Pj j).comp (X ^ 2) else 0).coeff i = 0 := by
        split_ifs
        · rw [show i = 2 * (i / 2) + 1 by omega, comp_X_sq_coeff_odd]
        · simp
      have hB : (if m = 2 * j.val + 1 then (D.Bj j).comp (X ^ 2) else 0).coeff i = 0 := by
        split_ifs
        · rw [show i = 2 * (i / 2) + 1 by omega, comp_X_sq_coeff_odd]
        · simp
      rw [hA, hB, add_zero]

lemma f1_eq_sum : D.f1 = ∑ j : Fin 3, C (D.gj j) * X ^ (2 * j.val) := by
  apply Polynomial.ext; intro m
  apply Polynomial.ext; intro i
  have hL : (D.f1.coeff m).coeff i = ((D.F.coeff 1).coeff m).coeff i := rfl
  rw [hL, show D.F = ∑ e : KerDIdx wY D.W_F 1, cC (D.f_coord e) * kerDBasisPoly e.1 from rfl,
    coeff_sum_kerDBasisPoly D.hwY_pos]
  rw [finset_sum_coeff, finset_sum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  have hRHS : (∑ j : Fin 3, (if m = 2 * j.val then D.gj j else 0).coeff i) =
      if hm : m % 2 = 0 ∧ m / 2 < 3 then
        (if i % 2 = 0 then (D.Cj ⟨m / 2, hm.2⟩).coeff (i / 2) else (D.Bj ⟨m / 2, hm.2⟩).coeff (i / 2))
      else 0 := by
    by_cases hm : m % 2 = 0 ∧ m / 2 < 3
    · rw [dif_pos hm, Finset.sum_eq_single ⟨m / 2, hm.2⟩]
      · have hm2 : m = 2 * (⟨m / 2, hm.2⟩ : Fin 3).val := by dsimp; omega
        rw [if_pos hm2]
        exact coeff_even_odd_pair (D.Cj ⟨m / 2, hm.2⟩) (D.Bj ⟨m / 2, hm.2⟩) i
      · intro j _ hne
        have h1 : m ≠ 2 * j.val := by intro h; apply hne; ext; dsimp; have := hm.1; omega
        rw [if_neg h1, coeff_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hm]; apply Finset.sum_eq_zero; intro j _
      have h1 : m ≠ 2 * j.val := by have := j.isLt; omega
      rw [if_neg h1, coeff_zero]
  rw [hRHS]
  by_cases h00 : m % 2 = 0 ∧ i % 2 = 0
  · simp only [h00, and_self, ↓reduceIte]
    split_ifs with hmem hm
    · rw [coeff_Cj, Finset.sum_eq_single ⟨(1, 0, m / 2, i / 2), hmem⟩]
      · simp
      · intro e _ hne
        split_ifs with hc
        · exfalso; apply hne; apply Subtype.ext
          rcases e with ⟨⟨k1, r1, b1, a1⟩, _⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · exfalso; exact hm ⟨trivial, D.e_b_lt_three ⟨(1, 0, m / 2, i / 2), hmem⟩⟩
    · rw [coeff_Cj]; symm; apply Finset.sum_eq_zero; intro e _
      split_ifs with hc
      · exfalso; apply hmem
        rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; exact he
      · rfl
    · rfl
  · simp only [h00, ↓reduceIte]
    by_cases h10 : m % 2 = 1 ∧ i % 2 = 0
    · have hnotm : ¬ (m % 2 = 0 ∧ m / 2 < 3) := by omega
      rw [dif_neg hnotm]
      simp only [h10, and_self, ↓reduceIte]
      split_ifs with hmem
      · exfalso
        have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos 1 1 (m / 2) (i / 2)).mp hmem
        omega
      · rfl
    · simp only [h10, ↓reduceIte]
      by_cases h01 : m % 2 = 0 ∧ i % 2 = 1 ∧ 0 < (1 : ℕ)
      · have hi0 : i % 2 ≠ 0 := by omega
        have hif_rhs : (if hm : m % 2 = 0 ∧ m / 2 < 3 then
            (if i % 2 = 0 then (D.Cj ⟨m / 2, hm.2⟩).coeff (i / 2) else (D.Bj ⟨m / 2, hm.2⟩).coeff (i / 2))
            else 0) = if hm : m % 2 = 0 ∧ m / 2 < 3 then (D.Bj ⟨m / 2, hm.2⟩).coeff (i / 2) else 0 := by
          split_ifs <;> first | exact absurd ‹_› hi0 | rfl
        rw [hif_rhs]
        simp only [h01, and_self, ↓reduceIte, Nat.sub_self]
        split_ifs with hmem hm
        · rw [coeff_Bj, Finset.sum_eq_single ⟨(0, 1, m / 2, i / 2), hmem⟩]
          · simp
          · intro e _ hne
            split_ifs with hc
            · exfalso; apply hne; apply Subtype.ext
              rcases e with ⟨⟨k1, r1, b1, a1⟩, _⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · exfalso; exact hm ⟨trivial, D.e_b_lt_three ⟨(0, 1, m / 2, i / 2), hmem⟩⟩
        · rw [coeff_Bj]; symm; apply Finset.sum_eq_zero; intro e _
          split_ifs with hc
          · exfalso; apply hmem
            rcases e with ⟨⟨k1, r1, b1, a1⟩, he⟩; simp at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; exact he
          · rfl
        · rfl
      · have hnotm : ¬ (m % 2 = 0 ∧ m / 2 < 3) := by omega
        rw [dif_neg hnotm]
        simp only [h01, ↓reduceIte]

lemma f0_coeff_even (j : Fin 3) : D.f0.coeff (2 * j.val) = (D.Pj j).comp (X ^ 2) := by
  rw [D.f0_eq_sum, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_pos rfl, if_neg (by omega), add_zero]
  · intro m _ hne
    have h1 : 2 * j.val ≠ 2 * m.val := by intro h; apply hne; ext; omega
    have h2 : 2 * j.val ≠ 2 * m.val + 1 := by omega
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_neg h1, if_neg h2, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma f0_coeff_odd (j : Fin 3) : D.f0.coeff (2 * j.val + 1) = (D.Bj j).comp (X ^ 2) := by
  rw [D.f0_eq_sum, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_neg (by omega), if_pos rfl, zero_add]
  · intro m _ hne
    have h1 : 2 * j.val + 1 ≠ 2 * m.val := by omega
    have h2 : 2 * j.val + 1 ≠ 2 * m.val + 1 := by intro h; apply hne; ext; omega
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_neg h1, if_neg h2, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma f1_coeff_even (j : Fin 3) : D.f1.coeff (2 * j.val) = D.gj j := by
  rw [D.f1_eq_sum, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro m _ hne
    have h1 : 2 * j.val ≠ 2 * m.val := by intro h; apply hne; ext; omega
    rw [coeff_C_mul_X_pow, if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma f1_coeff_odd (m : ℕ) (hm : m % 2 = 1) : D.f1.coeff m = 0 := by
  rw [D.f1_eq_sum, finset_sum_coeff]
  apply Finset.sum_eq_zero; intro j _
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma f0_natDegree_le : D.f0.natDegree ≤ 5 := by
  rw [D.f0_eq_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  dsimp only [Function.comp_apply]
  have hj := j.isLt
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))

lemma f1_natDegree_eq : D.f1.natDegree = 4 := D.hf1_deg

lemma g2_ne_zero : D.gj 2 ≠ 0 := by
  have h4 := D.f1_coeff_even 2
  change D.f1.coeff 4 = D.gj 2 at h4
  rw [← h4, ← D.f1_natDegree_eq]
  exact leadingCoeff_ne_zero.mpr (by intro h0; have hd := D.f1_natDegree_eq; rw [h0, natDegree_zero] at hd; omega)

lemma f1_eval_P_ne_zero : D.f1.eval D.P ≠ 0 := by
  intro hf10
  have hF0 : D.f0.eval D.P + D.P.derivative * D.f1.eval D.P = 0 := by
    have hFdeg : D.F.natDegree ≤ 1 := by
      unfold F
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
      dsimp only [Function.comp_apply]
      have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      refine natDegree_mul_le.trans ?_
      have h1 : (cC (D.f_coord e)).natDegree = 0 := by unfold cC; simp
      have h2 : (kerDBasisPoly (A := Fld) e.1).natDegree ≤ e.1.1 + e.1.2.1 := by
        unfold kerDBasisPoly cR cY cX
        refine natDegree_mul_le.trans ?_
        have hb : ((C X ^ 2 : ContactPoly Fld) ^ e.1.2.2.1).natDegree = 0 := by
          rw [← map_pow, ← map_pow, natDegree_C]
        rw [hb, add_zero]
        refine natDegree_mul_le.trans ?_
        have ha : ((C (C X) ^ 2 : ContactPoly Fld) ^ e.1.2.2.2).natDegree = 0 := by
          rw [← map_pow, ← map_pow, natDegree_C]
        rw [ha, add_zero]
        refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
        refine natDegree_pow_le.trans ?_
        have hlin : (C X + C (C X) * X : ContactPoly Fld).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
        nlinarith
      omega
    have hFexp : D.F = C D.f0 + C D.f1 * X := by
      apply Polynomial.ext; intro m; cases m with
      | zero => simp [f0, f1]
      | succ m' => cases m' with
        | zero => simp [f0, f1]
        | succ m'' =>
            rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFdeg (by omega))]
            simp [coeff_C, coeff_mul_X]
    have hv := D.hFvan
    change evalContact D.F D.P = 0 at hv
    rw [hFexp] at hv
    simp only [evalContact, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, Polynomial.coe_evalRingHom] at hv
    simpa [mul_comm] using hv
  rw [hf10, mul_zero, add_zero] at hF0
  let ι : Fld[X] →+* RatFunc Fld := algebraMap Fld[X] (RatFunc Fld)
  have hRes0' : ι D.ResY = 0 := by
    unfold ResY; rw [← Polynomial.resultant_map_map]
    exact P64Resultant.fixed_resultant_eq_zero_of_common_root
      (natDegree_map_le.trans D.f0_natDegree_le)
      (natDegree_map_le.trans (le_of_eq D.f1_natDegree_eq))
      (by omega)
      (by rw [Polynomial.eval_map_apply, hF0, map_zero])
      (by rw [Polynomial.eval_map_apply, hf10, map_zero])
  exact D.hRes_ne (IsFractionRing.injective Fld[X] (RatFunc Fld) (by change ι D.ResY = ι 0; rw [hRes0', map_zero]))

lemma ResY_ne_zero : D.ResY ≠ 0 := D.hRes_ne

lemma local_biMult_f0_f1 (i : Idx) :
    biMultGE (BinaryIRSProfile.domain i) (D.y i) D.f0 (2 * D.k i - 1) ∧
    biMultGE (BinaryIRSProfile.domain i) (D.y i) D.f1 (2 * D.k i - 1) :=
  kerD1_local_ords D.hwY_pos (BinaryIRSProfile.domain i) (D.y i) D.f_coord (D.hvan i)

attribute [irreducible] F f0 f1

lemma natDegree_f1_eval_P_le : (D.f1.eval D.P).natDegree ≤ D.W_F - wY + 1 := by
  have hev_sum : D.f1.eval D.P = ∑ j : Fin 3, (C (D.gj j) * X ^ (2 * j.val)).eval D.P := by
    rw [D.f1_eq_sum]; exact map_sum (Polynomial.evalRingHom D.P) _ _
  rw [hev_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  dsimp only [Function.comp_apply]
  rw [eval_mul, eval_C, eval_pow, eval_X]
  have hmul : (D.gj j * D.P ^ (2 * j.val)).natDegree ≤ (D.gj j).natDegree + (D.P ^ (2 * j.val)).natDegree :=
    natDegree_mul_le
  have hpow : (D.P ^ (2 * j.val)).natDegree ≤ (2 * j.val) * D.P.natDegree := natDegree_pow_le
  have hgj := D.natDegree_gj_le j
  have := D.hPdeg; have := D.hWF_lo; have := j.isLt
  have : (2 * j.val + 1) * wY = 2 * j.val * wY + wY := by ring
  have h1 : 2 * j.val * D.P.natDegree ≤ 2 * j.val * wY := Nat.mul_le_mul_left _ D.hPdeg
  have h5 : (2 * j.val + 1) * wY ≤ 5 * wY := Nat.mul_le_mul_right wY (by omega)
  have hw1 : 1 ≤ wY := by norm_num [wY]
  omega

/-- **Universal Sylvester Col-1 Degree Bound (`Res_Y^{(5, 4)}`):**
`deg_X(Res_Y) ≤ 8 W_F - 20 wY + 4 + deg_X(g_4)`. -/
theorem natDegree_ResY_le_col1 :
    D.ResY.natDegree ≤ 8 * D.W_F - 20 * wY + 4 + (D.gj 2).natDegree := by
  classical
  have hWF5 : 5 * wY ≤ D.W_F + 1 := D.hWF_lo
  -- Degree bound for every nonzero entry of f0 and f1!
  have hf0_deg : ∀ m, D.f0.coeff m ≠ 0 → (D.f0.coeff m).natDegree + m * wY ≤ D.W_F := by
    intro m hm
    have hm6 : m < 6 := by
      by_contra h; exact hm (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt D.f0_natDegree_le (by omega)))
    have hcase : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · have := D.f0_coeff_even 0; simp at this; rw [this, natDegree_comp_X_sq]
      have := D.two_mul_natDegree_Pj_le 0; simp at this; omega
    · have := D.f0_coeff_odd 0; simp at this; rw [this, natDegree_comp_X_sq]
      have := D.two_mul_natDegree_Bj_le 0; simp at this
      have : wY ≤ D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
      omega
    · have := D.f0_coeff_even 1; simp at this; rw [this, natDegree_comp_X_sq]
      have := D.two_mul_natDegree_Pj_le 1; simp at this
      have : 2 * wY ≤ D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
      omega
    · have := D.f0_coeff_odd 1; simp at this; rw [this, natDegree_comp_X_sq]
      have := D.two_mul_natDegree_Bj_le 1; simp at this
      have : 3 * wY ≤ D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
      omega
    · have := D.f0_coeff_even 2; simp at this; rw [this, natDegree_comp_X_sq]
      have := D.two_mul_natDegree_Pj_le 2; simp at this
      have : 4 * wY ≤ D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
      omega
    · have := D.f0_coeff_odd 2; simp at this; rw [this, natDegree_comp_X_sq]
      have hB2 : D.Bj 2 ≠ 0 := by rw [this] at hm; exact mt (comp_X_sq_eq_zero_iff _).mpr hm
      have hnz : (D.Bj 2).coeff (D.Bj 2).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB2
      rw [coeff_Bj] at hnz
      obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      split_ifs at he with hc
      · have hmem := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
        rcases hc with ⟨h1, h2, h3, h4⟩
        rw [h1, h2, h3, h4] at hmem
        simp only [Fin.val_two, zero_mul, zero_add, one_mul] at hmem
        omega
      · exact absurd rfl he
  have hf1_deg : ∀ m, D.f1.coeff m ≠ 0 → (D.f1.coeff m).natDegree + (m + 1) * wY ≤ D.W_F + 1 := by
    intro m hm
    have hm5 : m < 5 := by
      by_contra h; exact hm (coeff_eq_zero_of_natDegree_lt (by rw [D.f1_natDegree_eq]; omega))
    have hcase : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · have := D.f1_coeff_even 0; simp at this; rw [this]; have := D.natDegree_gj_le 0; simp at this; omega
    · exact absurd (D.f1_coeff_odd 1 rfl) hm
    · have := D.f1_coeff_even 1; simp at this; rw [this]; have := D.natDegree_gj_le 1; simp at this; omega
    · exact absurd (D.f1_coeff_odd 3 rfl) hm
    · have := D.f1_coeff_even 2; simp at this; rw [this]; have := D.natDegree_gj_le 2; simp at this; omega
  -- Key row-8 bound: f1.coeff 4 = g2 (deg = g2.natDegree), f0.coeff 5 = B2(X^2) (deg + 1 ≤ g2.natDegree if ≠ 0)!
  have hB2_le_g2 : D.f0.coeff 5 ≠ 0 → (D.f0.coeff 5).natDegree + 1 ≤ (D.gj 2).natDegree := by
    intro h5
    have h5eq : D.f0.coeff 5 = (D.Bj 2).comp (X ^ 2) := D.f0_coeff_odd 2
    rw [h5eq] at h5 ⊢
    have hBne : D.Bj 2 ≠ 0 := mt (comp_X_sq_eq_zero_iff _).mpr h5
    rw [natDegree_comp_X_sq]
    exact two_mul_natDegree_add_one_le_even_odd (D.Cj 2) (D.Bj 2) hBne
  unfold ResY; rw [Polynomial.resultant, Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
  dsimp only [Function.comp_apply]
  have hzsmul : ∀ (u : ℤˣ) (p : Fld[X]), (u • p).natDegree ≤ p.natDegree := fun u p => by
    rw [Units.smul_def]; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine (hzsmul _ _).trans ?_
  by_cases hzero : ∃ j : Fin 9, Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [Finset.prod_eq_zero (f := fun i => Polynomial.sylvester D.f0 D.f1 5 4 (σ i) i) (Finset.mem_univ j) hj,
      natDegree_zero]; exact Nat.zero_le _
  · push Not at hzero
    let jr : Fin 5 → ℕ := fun r' => (σ (Fin.castAdd 4 r')).val - r'.val
    let ir : Fin 4 → ℕ := fun r => (σ (Fin.natAdd 5 r)).val - r.val
    have hbounds :
      (∀ r' : Fin 5, r'.val ≤ (σ (Fin.castAdd 4 r')).val ∧
        (σ (Fin.castAdd 4 r')).val ≤ r'.val + 4 ∧
        Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.castAdd 4 r')) (Fin.castAdd 4 r') = D.f1.coeff (jr r')) ∧
      (∀ r : Fin 4, r.val ≤ (σ (Fin.natAdd 5 r)).val ∧
        (σ (Fin.natAdd 5 r)).val ≤ r.val + 5 ∧
        Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.natAdd 5 r)) (Fin.natAdd 5 r) = D.f0.coeff (ir r)) := by
      constructor
      · intro r'; have hne := hzero (Fin.castAdd 4 r')
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact ⟨hc.1, hc.2, rfl⟩
        · exact absurd rfl hne
      · intro r; have hne := hzero (Fin.natAdd 5 r)
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
        split_ifs at hne ⊢ with hc
        · exact ⟨hc.1, hc.2, rfl⟩
        · exact absurd rfl hne
    have hsum : (∑ r : Fin 4, ir r) + (∑ r' : Fin 5, jr r') = 20 := by
      have hperm := Equiv.sum_comp σ (fun k : Fin 9 => k.val)
      have hsp1 : ∑ k : Fin (5 + 4), (σ k).val =
          (∑ r' : Fin 5, (σ (Fin.castAdd 4 r')).val) + (∑ r : Fin 4, (σ (Fin.natAdd 5 r)).val) :=
        Fin.sum_univ_add (fun k : Fin (5 + 4) => (σ k).val)
      have hsp2 : ∑ k : Fin (5 + 4), k.val =
          (∑ r' : Fin 5, r'.val) + (∑ r : Fin 4, (5 + r.val)) := by
        rw [Fin.sum_univ_add (fun k : Fin (5 + 4) => k.val)]; rfl
      have hG : (∑ r' : Fin 5, jr r') + (∑ r' : Fin 5, r'.val) = ∑ r' : Fin 5, (σ (Fin.castAdd 4 r')).val := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r' _
        have := (hbounds.1 r').1; dsimp [jr]; omega
      have hF : (∑ r : Fin 4, ir r) + (∑ r : Fin 4, r.val) = ∑ r : Fin 4, (σ (Fin.natAdd 5 r)).val := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
        have := (hbounds.2 r).1; dsimp [ir]; omega
      have h5 : ∑ r : Fin 4, (5 + r.val) = 20 + ∑ r : Fin 4, r.val := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
      omega
    have hprod_deg : (∏ j : Fin (5 + 4), Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j).natDegree ≤
        (∑ r' : Fin 5, (D.f1.coeff (jr r')).natDegree) + (∑ r : Fin 4, (D.f0.coeff (ir r)).natDegree) := by
      rw [Fin.prod_univ_add (f := fun j : Fin (5 + 4) => Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j)]
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro r' _; rw [(hbounds.1 r').2.2]
      · refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro r _; rw [(hbounds.2 r).2.2]
    -- Find j8 = σ⁻¹(8): MUST be either castAdd 4 4 (jr 4 = 4) or natAdd 5 3 (ir 3 = 5)!
    let j8 : Fin (5 + 4) := σ.symm ⟨8, by omega⟩
    have hj8_val : (σ j8).val = 8 := by simp [j8]
    have h8_cases : j8 = Fin.castAdd 4 ⟨4, by omega⟩ ∨ j8 = Fin.natAdd 5 ⟨3, by omega⟩ := by
      generalize hj8_def : j8 = k at hj8_val
      induction k using Fin.addCases with
      | left r' =>
          left; congr 1; ext; dsimp only
          have h2 := (hbounds.1 r').2.1; rw [hj8_val] at h2; have := r'.isLt; omega
      | right r =>
          right; congr 1; ext; dsimp only
          have h2 := (hbounds.2 r).2.1; rw [hj8_val] at h2; have := r.isLt; omega
    have hne_f1 : ∀ r' : Fin 5, D.f1.coeff (jr r') ≠ 0 := fun r' => by
      rw [← (hbounds.1 r').2.2]; exact hzero (Fin.castAdd 4 r')
    have hne_f0 : ∀ r : Fin 4, D.f0.coeff (ir r) ≠ 0 := fun r => by
      rw [← (hbounds.2 r).2.2]; exact hzero (Fin.natAdd 5 r)
    rcases h8_cases with hj8L | hj8R
    · -- Case 1: jr 4 = 4 (entry is g2)!
      have hjr4 : jr ⟨4, by omega⟩ = 4 := by
        show (σ (Fin.castAdd 4 ⟨4, by omega⟩)).val - 4 = 4
        rw [← hj8L, hj8_val]
      have hg2_entry : (D.f1.coeff (jr ⟨4, by omega⟩)).natDegree = (D.gj 2).natDegree := by
        have h4 : D.f1.coeff 4 = D.gj 2 := D.f1_coeff_even 2
        rw [hjr4, h4]
      have hS1 : (∑ r' ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5), ((D.f1.coeff (jr r')).natDegree + (jr r' + 1) * wY)) ≤
          4 * (D.W_F + 1) := by
        calc _ ≤ ∑ _r' ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5), (D.W_F + 1) :=
              Finset.sum_le_sum fun r' _ => hf1_deg (jr r') (hne_f1 r')
          _ = 4 * (D.W_F + 1) := by simp
      have hS0 : (∑ r : Fin 4, ((D.f0.coeff (ir r)).natDegree + ir r * wY)) ≤ 4 * D.W_F := by
        calc _ ≤ ∑ _r : Fin 4, D.W_F := Finset.sum_le_sum fun r _ => hf0_deg (ir r) (hne_f0 r)
          _ = 4 * D.W_F := by simp
      rw [Finset.sum_add_distrib] at hS1 hS0
      have hsum_er1 : ∑ r' : Fin 5, (D.f1.coeff (jr r')).natDegree =
          (D.gj 2).natDegree + ∑ r' ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5), (D.f1.coeff (jr r')).natDegree := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4, by omega⟩ : Fin 5)), hg2_entry]
      have hsum_jr_er : ∑ r' ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5), (jr r' + 1) * wY =
          ((∑ r' : Fin 5, jr r') - 4 + 4) * wY := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have htot : ∑ r' : Fin 5, jr r' = 4 + ∑ r' ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5), jr r' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4, by omega⟩ : Fin 5)), hjr4]
        congr 1; omega
      rw [← Finset.sum_mul] at hS0
      have htot_w : ((∑ r' : Fin 5, jr r') - 4 + 4) * wY + (∑ r : Fin 4, ir r) * wY = 20 * wY := by
        have h4le : 4 ≤ ∑ r' : Fin 5, jr r' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4, by omega⟩ : Fin 5)), hjr4]; omega
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · -- Case 2: ir 3 = 5 (entry is f0.coeff 5 = B2(X^2), deg + 1 ≤ g2.natDegree)!
      have hir3 : ir ⟨3, by omega⟩ = 5 := by
        show (σ (Fin.natAdd 5 ⟨3, by omega⟩)).val - 3 = 5
        rw [← hj8R, hj8_val]
      have hB2_entry : (D.f0.coeff (ir ⟨3, by omega⟩)).natDegree + 1 ≤ (D.gj 2).natDegree := by
        rw [hir3]; exact hB2_le_g2 (by rw [← hir3]; exact hne_f0 ⟨3, by omega⟩)
      have hS1 : (∑ r' : Fin 5, ((D.f1.coeff (jr r')).natDegree + (jr r' + 1) * wY)) ≤ 5 * (D.W_F + 1) := by
        calc _ ≤ ∑ _r' : Fin 5, (D.W_F + 1) := Finset.sum_le_sum fun r' _ => hf1_deg (jr r') (hne_f1 r')
          _ = 5 * (D.W_F + 1) := by simp
      have hS0 : (∑ r ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4), ((D.f0.coeff (ir r)).natDegree + ir r * wY)) ≤
          3 * D.W_F := by
        calc _ ≤ ∑ _r ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4), D.W_F :=
              Finset.sum_le_sum fun r _ => hf0_deg (ir r) (hne_f0 r)
          _ = 3 * D.W_F := by simp
      rw [Finset.sum_add_distrib] at hS1 hS0
      have hsum_er0 : ∑ r : Fin 4, (D.f0.coeff (ir r)).natDegree =
          (D.f0.coeff (ir ⟨3, by omega⟩)).natDegree +
            ∑ r ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4), (D.f0.coeff (ir r)).natDegree := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3, by omega⟩ : Fin 4))]
      have hsum_jr : ∑ r' : Fin 5, (jr r' + 1) * wY = ((∑ r' : Fin 5, jr r') + 5) * wY := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp
      have hsum_ir_er : ∑ r ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4), ir r * wY =
          ((∑ r : Fin 4, ir r) - 5) * wY := by
        rw [← Finset.sum_mul]
        have htot : ∑ r : Fin 4, ir r = 5 + ∑ r ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4), ir r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3, by omega⟩ : Fin 4)), hir3]
        congr 1; omega
      have htot_w : ((∑ r' : Fin 5, jr r') + 5) * wY + ((∑ r : Fin 4, ir r) - 5) * wY = 20 * wY := by
        have h5le : 5 ≤ ∑ r : Fin 4, ir r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3, by omega⟩ : Fin 4)), hir3]; omega
        rw [← Nat.add_mul]; congr 1; omega
      omega

theorem natDegree_ResY_le : D.ResY.natDegree ≤ 9 * D.W_F - 25 * wY + 5 := by
  have h1 := D.natDegree_ResY_le_col1
  have h2 := D.natDegree_gj_le 2
  have h5 := D.hWF_lo
  omega


end KerD45Data

end B6401Table4Common
end ProximityPrize.SubmissionBinaryLower
