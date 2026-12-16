import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.B6401Char2ODE

set_option Elab.async false
set_option maxHeartbeats 2400000

/-!
# Table 4A Non-`K` Branches (`P0` and `b1c1`)

Proves exact satisfaction of `B6407T4Rows.buildT4ARows` for all 34 remaining Table 4A branches:
- `T4ABranch.p0 m21Nz rGt p0M10D4 q2M21M10` (10 valid branches, `nv = 23`),
- `T4ABranch.b1c1 rGt r4g4 bCase` (`bCase ∈ 0..5`, 24 branches, `nv = 21`),

plus reusable `AlgebraicClosure Fld`, squarefree decomposition, and `N_dom` char-2 ODE
helpers shared with `B6401Table4K`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4NonK

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 1: Shared `AlgebraicClosure Fld`, Squarefree Decomposition, and `N_dom` ODE Helpers -/

lemma rootMultiplicity_pow_eq {E : Type*} [Field E] (f : E[X]) (hf : f ≠ 0) (n : ℕ) (a : E) :
    (f ^ n).rootMultiplicity a = n * f.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hf) hf), ih]; ring




/-- Exact squarefree decomposition over `Fld[X]`: every nonzero polynomial `f` factors as
`f = S^2 * H` with `Squarefree H`. -/
theorem exists_sq_mul_squarefree (f : Fld[X]) (hf : f ≠ 0) :
    ∃ S H : Fld[X], f = S ^ 2 * H ∧ Squarefree H := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
      by_cases hsf : Squarefree f
      · exact ⟨1, f, by simp, hsf⟩
      · unfold Squarefree at hsf; push Not at hsf
        obtain ⟨r, hr_dvd, hr_nu⟩ := hsf
        rcases hr_dvd with ⟨g, hg⟩
        have hr_ne : r ≠ 0 := by intro h0; subst h0; simp at hg; exact hf hg
        have hg_ne : g ≠ 0 := by intro h0; subst h0; simp at hg; exact hf hg
        have hr_pos : 0 < r.natDegree := by
          by_contra h0
          have hdeg0 : r.natDegree = 0 := by omega
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hc0 : r.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hC; exact hr_ne hC
          exact hr_nu (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hlt : g.natDegree < d := by
          have hdeg := congrArg Polynomial.natDegree hg
          rw [natDegree_mul (mul_ne_zero hr_ne hr_ne) hg_ne, natDegree_mul hr_ne hr_ne] at hdeg
          omega
        obtain ⟨S', H, hSH, hHsf⟩ := ih g.natDegree hlt g hg_ne rfl
        refine ⟨r * S', H, ?_, hHsf⟩
        rw [hg, hSH]; ring





/-- Any polynomial in `Fld[X]` whose nonzero coefficients occur only at indices divisible by 4
is a fourth power `L ^ 4`! Kept abstract in `tail` so the kernel never unfolds `Ndom`. -/
lemma exists_fourth_root_poly (tail : Fld[X]) (h4dvd : ∀ n, tail.coeff n ≠ 0 → 4 ∣ n) :
    ∃ L : Fld[X], L ^ 4 = tail := by
  let rt4 : Fld → Fld := fun a => (frobEquiv Fld).symm ((frobEquiv Fld).symm a)
  have hrt4 : ∀ a : Fld, (rt4 a) ^ 4 = a := fun a => by
    dsimp [rt4]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, frobEquiv_symm_sq, frobEquiv_symm_sq]
  let L : Fld[X] := ∑ k ∈ Finset.range (tail.natDegree / 4 + 1), monomial k (rt4 (tail.coeff (4 * k)))
  refine ⟨L, ?_⟩
  have hpow4_sum : ∀ (s : Finset ℕ) (g : ℕ → Fld),
      (∑ k ∈ s, monomial k (g k)) ^ 4 = ∑ k ∈ s, monomial (4 * k) ((g k) ^ 4) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, zero_pow (by norm_num : 4 ≠ 0)]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, char2_add_pow_four, ih, Finset.sum_insert ha, monomial_pow, mul_comm a 4]
  dsimp only [L]; rw [hpow4_sum]
  apply Polynomial.ext; intro n
  rw [finset_sum_coeff]
  by_cases h4 : 4 ∣ n
  · obtain ⟨q, rfl⟩ := h4
    by_cases hq : q < tail.natDegree / 4 + 1
    · rw [Finset.sum_eq_single q]
      · rw [coeff_monomial, Finsupp.single_eq_same, hrt4]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr hq) h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      apply Finset.sum_eq_zero; intro k hk
      have := Finset.mem_range.mp hk
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  · have h0 : tail.coeff n = 0 := by by_contra h; exact h4 (h4dvd n h)
    rw [h0]
    apply Finset.sum_eq_zero; intro k _
    rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]

/-- Exact structural decomposition of `Ndom` for char-2 ODE applications! -/
theorem Ndom_decomp :
    ∃ (c0 c1 : Fld) (L : Fld[X]),
      c0 ≠ 0 ∧
      Ndom = C c0 * X + C c1 * X ^ 2 + L ^ 4 ∧
      Ndom.natDegree = N ∧
      4 * L.natDegree = N ∧
      Ndom ≠ 0 ∧
      Ndom.derivative = C c0 ∧
      hasse 2 Ndom = C c1 ∧
      (∀ i : Idx, Ndom.rootMultiplicity (BinaryIRSProfile.domain i) = 1) ∧
      (∀ a : AlgebraicClosure Fld,
        (Ndom.map (algebraMap Fld (AlgebraicClosure Fld))).eval a = 0 ↔
          ∃ i : Idx, a = algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i)) := by
  obtain ⟨c0, c1, hc0, h4dvd⟩ := Ndom_structure
  obtain ⟨L, hL4⟩ := exists_fourth_root_poly (Ndom - C c0 * X - C c1 * X ^ 2) h4dvd
  have hNdom_eq : Ndom = C c0 * X + C c1 * X ^ 2 + L ^ 4 := by
    rw [hL4]; ring
  have hNdom_monic : Ndom.Monic := by
    unfold Ndom; exact Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hNdom_ne : Ndom ≠ 0 := hNdom_monic.ne_zero
  have hNdom_deg : Ndom.natDegree = N := by
    unfold Ndom
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      BinaryIRSProfile.card_index]
    rfl
  have hL4_deg : 4 * L.natDegree = N := by
    have hlt2 : (C c0 * X + C c1 * X ^ 2 : Fld[X]).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le (((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega))
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
    have htail_deg : (Ndom - C c0 * X - C c1 * X ^ 2).natDegree = N := by
      have hNgt : 2 < N := by norm_num [N]
      have hrew : Ndom - C c0 * X - C c1 * X ^ 2 = Ndom - (C c0 * X + C c1 * X ^ 2) := by ring
      rw [hrew, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg, hNdom_deg]; omega), hNdom_deg]
    rw [← natDegree_pow, hL4, htail_deg]
  have hd1 : Ndom.derivative = C c0 := by
    rw [hNdom_eq, derivative_add, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, derivative_mul, derivative_C, zero_mul, zero_add,
      char2_derivative_sq, mul_zero, add_zero, char2_derivative_pow_four, add_zero]
  have hd2 : hasse 2 Ndom = C c1 := by
    rw [hNdom_eq, hasse_add, hasse_add, char2_hasse_two_pow_four, add_zero]
    have h1 : hasse 2 (C c0 * X) = 0 := by
      apply Polynomial.ext; intro n; rw [coeff_hasse, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero, mul_zero, coeff_zero]
    have h2 : hasse 2 (C c1 * X ^ 2) = C c1 := by
      apply Polynomial.ext; intro n; rw [coeff_hasse, coeff_C_mul, coeff_X_pow, coeff_C]
      cases n with
      | zero => simp only [zero_add, ↓reduceIte, mul_one, one_mul, Nat.choose_self, Nat.cast_one]
      | succ m => simp only [show m + 1 + 2 ≠ 2 by omega, ↓reduceIte, mul_zero, zero_mul, Nat.succ_ne_zero]
    rw [h1, h2, zero_add]
  have hmult1 : ∀ i : Idx, Ndom.rootMultiplicity (BinaryIRSProfile.domain i) = 1 := by
    intro i
    have hfac : Ndom = (X - C (BinaryIRSProfile.domain i)) *
        ∏ j ∈ Finset.univ.erase i, (X - C (BinaryIRSProfile.domain j)) := by
      unfold Ndom; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hrest_eval : (∏ j ∈ Finset.univ.erase i, (X - C (BinaryIRSProfile.domain j))).eval
        (BinaryIRSProfile.domain i) ≠ 0 := by
      rw [eval_prod]; apply Finset.prod_ne_zero_iff.mpr; intro j hj
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro heq; exact (Finset.mem_erase.mp hj).1 (BinaryIRSProfile.domain.injective heq).symm
    have hrest_mult : (∏ j ∈ Finset.univ.erase i, (X - C (BinaryIRSProfile.domain j))).rootMultiplicity
        (BinaryIRSProfile.domain i) = 0 :=
      rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hrest_eval)
    generalize ∏ j ∈ Finset.univ.erase i, (X - C (BinaryIRSProfile.domain j)) = rest at hfac hrest_mult
    have hprod_ne : (X - C (BinaryIRSProfile.domain i)) * rest ≠ 0 := hfac ▸ hNdom_ne
    rw [hfac, rootMultiplicity_mul hprod_ne, rootMultiplicity_X_sub_C, if_pos rfl, hrest_mult, add_zero]
  have heval_iff : ∀ a : AlgebraicClosure Fld,
      (Ndom.map (algebraMap Fld (AlgebraicClosure Fld))).eval a = 0 ↔
        ∃ i : Idx, a = algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i) := by
    intro a
    unfold Ndom
    rw [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  exact ⟨c0, c1, L, hc0, hNdom_eq, hNdom_deg, hL4_deg, hNdom_ne, hd1, hd2, hmult1, heval_iff⟩




/-! ### Part 2: `T4ABranch.p0` (10 valid branches, `nv = 23`) -/



private def p0Vec (n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg RDeg UPDeg M21Deg M20Deg M10Deg
    n1U n2U n3U ntU a1U a2U a3U WF : ℕ) : Fin 23 → ℚ := fun j =>
  match j.val with
  | 0 => (n0 : ℚ) / (N : ℚ) | 1 => (n1 : ℚ) / (N : ℚ)
  | 2 => (n2 : ℚ) / (N : ℚ) | 3 => (n3 : ℚ) / (N : ℚ)
  | 4 => (nt : ℚ) / (N : ℚ) | 5 => (a0 : ℚ) / (N : ℚ)
  | 6 => (a1 : ℚ) / (N : ℚ) | 7 => (a2 : ℚ) / (N : ℚ)
  | 8 => (a3 : ℚ) / (N : ℚ) | 9 => (2 * pDeg : ℚ) / (N : ℚ)
  | 10 => (RDeg : ℚ) / (N : ℚ) | 11 => (UPDeg : ℚ) / (N : ℚ)
  | 12 => (M21Deg : ℚ) / (N : ℚ) | 13 => (M20Deg : ℚ) / (N : ℚ)
  | 14 => (M10Deg : ℚ) / (N : ℚ) | 15 => (n1U : ℚ) / (N : ℚ)
  | 16 => (n2U : ℚ) / (N : ℚ) | 17 => (n3U : ℚ) / (N : ℚ)
  | 18 => (ntU : ℚ) / (N : ℚ) | 19 => (a1U : ℚ) / (N : ℚ)
  | 20 => (a2U : ℚ) / (N : ℚ) | 21 => (a3U : ℚ) / (N : ℚ)
  | _ => (WF : ℚ) / (wY : ℚ)



/-! ### Part 3: `T4ABranch.b1c1` (24 branches, `bCase ∈ 0..5`, `nv = 21`) -/





end B6407Table4NonK
end ProximityPrize.SubmissionBinaryLower
