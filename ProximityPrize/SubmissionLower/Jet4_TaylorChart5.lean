import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import Mathlib.Algebra.Polynomial.Taylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-!
# Order-4 Taylor Chart Value Cut (`Fin 5`) and 5D Curve Counting Bound

Lifts the `Fin 4` Taylor chart value-cut construction (`PortLow6.exists_value_cut`) cleanly to
`Row5 = K1_13.Row 5` (`GeoJets5 = MvPolynomial (Fin 5) GenericField`) and proves the sharp
1D-curve counting bound on `{f = 0} ⊂ 𝔸⁵` at the Operation Mog-6978 parameters
(`A = 179,652`, `D = 133,458`, `L = 133,459`, `N = 262,144`, `err = 82,492`, `gap = 46,194`):
- `separant5`, `RegularAt5`, `partialFlow5`, `flowNumerator5`, `clearedStep5`, `jetNumerator5`.
- `exists_value_cut_5`: produces `D : GeoJets5` with `D.totalDegree ≤ 2 * L * f.totalDegree`
  and `evalGeneric5 (extend S) D = 0 ↔ S.eval x = a` for all `S` of degree `< L ≤ K1.p`
  satisfying `atJet f (extend S) = 0` and `RegularAt5 f (extend S)`.
- `section_capacity_6978`: sharp Johnson + first-moment incidence bound
  `46194 * Γ.card ≤ 82492 * d + 46194`.
- `curve_taylor_chart_bound_5D`: combines `exists_value_cut_5`, `principalCut_sum_affineDegree_minimalPrimes_le`,
  `finite_zeroLocus_and_ncard_le_affineDegree`, and `section_capacity_6978`.
-/

namespace Koala6978.Jet4.AlgGeo

noncomputable section

open Polynomial MvPolynomial Finset
open Koala6978.Jet4
open scoped BigOperators

/-! ### Order-4 Differential Flow and Cleared Jet Numerators (`Fin 5`) -/

/-- Separant `∂f / ∂y₄` of a `Row5` equation. -/
def separant5 (f : Row5) : Row5 :=
  MvPolynomial.pderiv (4 : Fin 5) f

/-- Regularity along `{f = 0}`: non-vanishing of the separant `∂f / ∂y₄` at the 5-jet of `S`. -/
def RegularAt5 (f : Row5) (S : Polynomial K1_13.Geom) : Prop :=
  K1_13.atJet (separant5 f) S ≠ 0

/-- Partial total derivative along `x, y₀, y₁, y₂, y₃` (omitting `y₄`):
`partialFlow5 U = ∂_x U + ∑_{i : Fin 4} (i + 1) * (∂_{y_i} U) * y_{i+1}`. -/
def partialFlow5 (U : Row5) : Row5 :=
  coeffDerivRow U +
    ∑ i : Fin 4,
      MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
        MvPolynomial.pderiv i.castSucc U * MvPolynomial.X i.succ

/-- Cleared derivative numerator along `{f = 0}`:
`flowNumerator5 f U = (∂f/∂y₄) * partialFlow5 U - (∂U/∂y₄) * partialFlow5 f`. -/
def flowNumerator5 (f U : Row5) : Row5 :=
  separant5 f * partialFlow5 U - MvPolynomial.pderiv (4 : Fin 5) U * partialFlow5 f

/-- One cleared differentiation step maintaining denominator `(separant5 f)^(2k)`. -/
def clearedStep5 (f : Row5) (k : ℕ) (U : Row5) : Row5 :=
  separant5 f * flowNumerator5 f U -
    MvPolynomial.C ((2 * k : ℕ) : Polynomial K1_13.Geom) *
      flowNumerator5 f (separant5 f) * U

/-- Recursive numerator for `s^(2k) * S^{(k)}` along `{f = 0}`. -/
def jetNumerator5 (f : Row5) : ℕ → Row5
  | 0 => MvPolynomial.X (0 : Fin 5)
  | k + 1 => clearedStep5 f k (jetNumerator5 f k)

theorem partialFlow5_add (U V : Row5) :
    partialFlow5 (U + V) = partialFlow5 U + partialFlow5 V := by
  unfold partialFlow5
  rw [coeffDerivRow_add]
  have hsum :
      (∑ i : Fin 4,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.pderiv i.castSucc (U + V) * MvPolynomial.X i.succ) =
      (∑ i : Fin 4,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.pderiv i.castSucc U * MvPolynomial.X i.succ) +
      (∑ i : Fin 4,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.pderiv i.castSucc V * MvPolynomial.X i.succ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add]
    ring
  rw [hsum]
  ring

theorem partialFlow5_mul (U V : Row5) :
    partialFlow5 (U * V) = partialFlow5 U * V + U * partialFlow5 V := by
  unfold partialFlow5
  rw [coeffDerivRow_mul]
  have hsum :
      (∑ i : Fin 4,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.pderiv i.castSucc (U * V) * MvPolynomial.X i.succ) =
      (∑ i : Fin 4,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.pderiv i.castSucc U * MvPolynomial.X i.succ) * V +
      U * (∑ i : Fin 4,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.pderiv i.castSucc V * MvPolynomial.X i.succ) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsum]
  ring

theorem partialFlow5_C (c : Polynomial K1_13.Geom) :
    partialFlow5 (MvPolynomial.C c) = MvPolynomial.C c.derivative := by
  unfold partialFlow5
  rw [coeffDerivRow_C]
  simp

theorem partialFlow5_X (j : Fin 5) :
    partialFlow5 (MvPolynomial.X j) =
      if h : j.val < 4 then
        MvPolynomial.C ((j.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.X ⟨j.val + 1, by omega⟩
      else 0 := by
  classical
  unfold partialFlow5
  rw [coeffDerivRow_X, zero_add]
  by_cases hj : j.val < 4
  · rw [dite_eq_left hj]
    let i₀ : Fin 4 := ⟨j.val, hj⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : i₀.castSucc = j := Fin.ext rfl
      have hsucc : i₀.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
      rw [heq, hsucc]
      simp [i₀]
    · intro i _ hi
      have hne : i.castSucc ≠ j := fun h => hi (Fin.ext (by simpa [i₀] using congrArg Fin.val h))
      simp [MvPolynomial.pderiv_X, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.castSucc ≠ j := fun h => by
      have hv := congrArg Fin.val h
      have hilt : i.val < 4 := i.isLt
      simp only [Fin.val_castSucc] at hv
      omega
    simp [MvPolynomial.pderiv_X, hne]

/-- Chain rule for `atJet U S`: `(atJet U S)' = atJet (partialFlow5 U) S + atJet (∂U/∂y₄) S * (S^{[4]})'`. -/
theorem derivative_atJet5 (U : Row5) (S : Polynomial K1_13.Geom) :
    (K1_13.atJet U S).derivative =
      K1_13.atJet (partialFlow5 U) S +
        K1_13.atJet (MvPolynomial.pderiv (4 : Fin 5) U) S * (K1_13.jet S (4 : Fin 5)).derivative := by
  induction U using MvPolynomial.induction_on with
  | C c =>
    rw [partialFlow5_C]
    simp [K1_13.atJet]
  | add U V ihU ihV =>
    rw [partialFlow5_add]
    simp only [K1_13.atJet, map_add] at ihU ihV ⊢
    rw [ihU, ihV]
    ring
  | mul_X U j ih =>
    rw [partialFlow5_mul, partialFlow5_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [K1_13.atJet, map_add, map_mul, Polynomial.derivative_mul] at ih ⊢
    rw [ih]
    by_cases hj : j.val < 4
    · rw [dite_eq_left hj]
      have hne4 : j ≠ (4 : Fin 5) := fun h => by subst h; simp at hj
      have hp4 : MvPolynomial.pderiv (4 : Fin 5) (MvPolynomial.X j : Row5) = 0 := by
        simp [MvPolynomial.pderiv_X, hne4.symm]
      rw [hp4, map_zero, mul_zero, zero_add]
      have hj5 : j.val + 1 < 5 := by omega
      have hderiv : (K1_13.jet S j).derivative =
          ((j.val + 1 : ℕ) : Polynomial K1_13.Geom) * K1_13.jet S ⟨j.val + 1, hj5⟩ :=
        derivative_hasseDeriv_poly j.val S
      simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hderiv]
      ring
    · rw [dite_eq_right hj]
      have hj4 : j = (4 : Fin 5) := Fin.ext (by omega)
      subst hj4
      have hp4 : MvPolynomial.pderiv (4 : Fin 5) (MvPolynomial.X (4 : Fin 5) : Row5) = 1 := by
        simp
      rw [hp4, map_one, map_zero, mul_zero, add_zero, mul_one]
      simp only [MvPolynomial.eval_X]
      ring

theorem atJet_flowNumerator5 (f U : Row5) (S : Polynomial K1_13.Geom)
    (hf : K1_13.atJet f S = 0) :
    K1_13.atJet (flowNumerator5 f U) S =
      K1_13.atJet (separant5 f) S * (K1_13.atJet U S).derivative := by
  have h1 := derivative_atJet5 U S
  have h2 := derivative_atJet5 f S
  rw [hf, Polynomial.derivative_zero] at h2
  have hsub :
      K1_13.atJet (separant5 f) S * (K1_13.jet S (4 : Fin 5)).derivative =
      - K1_13.atJet (partialFlow5 f) S := by
    change K1_13.atJet (MvPolynomial.pderiv (4 : Fin 5) f) S * _ = _
    linear_combination -h2
  unfold flowNumerator5
  unfold K1_13.atJet at h1 hsub ⊢
  simp only [map_sub, map_mul]
  linear_combination
    - MvPolynomial.eval (K1_13.jet S) (separant5 f) * h1 -
      MvPolynomial.eval (K1_13.jet S) (MvPolynomial.pderiv (4 : Fin 5) U) * hsub

theorem eval_jetNumerator5 (f : Row5) (S : Polynomial K1_13.Geom)
    (hf : K1_13.atJet f S = 0) (k : ℕ) :
    K1_13.atJet (jetNumerator5 f k) S =
      K1_13.atJet (separant5 f) S ^ (2 * k) * Polynomial.derivative^[k] S := by
  induction k with
  | zero =>
    simp [jetNumerator5, K1_13.atJet, K1_13.jet, Polynomial.hasseDeriv_zero]
  | succ k ih =>
    unfold jetNumerator5 clearedStep5
    simp only [K1_13.atJet, map_sub, map_mul, MvPolynomial.eval_C]
    change K1_13.atJet (separant5 f) S * K1_13.atJet (flowNumerator5 f (jetNumerator5 f k)) S -
      ((2 * k : ℕ) : Polynomial K1_13.Geom) * K1_13.atJet (flowNumerator5 f (separant5 f)) S *
        K1_13.atJet (jetNumerator5 f k) S = _
    rw [atJet_flowNumerator5 f (jetNumerator5 f k) S hf,
      atJet_flowNumerator5 f (separant5 f) S hf, ih,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Function.iterate_succ_apply']
    have hpow : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hpow, pow_add, pow_two]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul,
        Function.iterate_zero_apply, mul_zero, Polynomial.C_0, zero_add]
      change K1_13.atJet (separant5 f) S * (K1_13.atJet (separant5 f) S * S.derivative) =
        K1_13.atJet (separant5 f) S * K1_13.atJet (separant5 f) S * S.derivative
      ring
    | succ k =>
      have hsub : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
      have hpow' : K1_13.atJet (separant5 f) S ^ (2 * (k + 1) - 1) *
          K1_13.atJet (separant5 f) S = K1_13.atJet (separant5 f) S ^ (2 * (k + 1)) := by
        rw [← pow_succ, hsub]
      calc
        K1_13.atJet (separant5 f) S *
            (K1_13.atJet (separant5 f) S *
              (↑(2 * (k + 1)) * K1_13.atJet (separant5 f) S ^ (2 * (k + 1) - 1) *
                  (K1_13.atJet (separant5 f) S).derivative *
                  Polynomial.derivative^[k + 1] S +
                K1_13.atJet (separant5 f) S ^ (2 * (k + 1)) *
                  (Polynomial.derivative^[k + 1] S).derivative)) -
          ↑(2 * (k + 1)) * (K1_13.atJet (separant5 f) S * (K1_13.atJet (separant5 f) S).derivative) *
            (K1_13.atJet (separant5 f) S ^ (2 * (k + 1)) * Polynomial.derivative^[k + 1] S)
          = ↑(2 * (k + 1)) * K1_13.atJet (separant5 f) S *
              (K1_13.atJet (separant5 f) S ^ (2 * (k + 1) - 1) * K1_13.atJet (separant5 f) S) *
              (K1_13.atJet (separant5 f) S).derivative * Polynomial.derivative^[k + 1] S +
            K1_13.atJet (separant5 f) S ^ (2 * (k + 1)) *
              (K1_13.atJet (separant5 f) S * K1_13.atJet (separant5 f) S) *
              (Polynomial.derivative^[k + 1] S).derivative -
            ↑(2 * (k + 1)) * K1_13.atJet (separant5 f) S *
              K1_13.atJet (separant5 f) S ^ (2 * (k + 1)) *
              (K1_13.atJet (separant5 f) S).derivative * Polynomial.derivative^[k + 1] S := by ring
        _ = K1_13.atJet (separant5 f) S ^ (2 * (k + 1)) *
              (K1_13.atJet (separant5 f) S * K1_13.atJet (separant5 f) S) *
              (Polynomial.derivative^[k + 1] S).derivative := by rw [hpow']; ring

/-! ### Degree Bounds for Cleared Taylor Chart Numerators (`Fin 5`) -/

private theorem totalDegree_pderiv_le_sub {n : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin n) (P : MvPolynomial (Fin n) R) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_pderiv] at hm
    intro hc
    exact hm (by rw [hc, zero_mul])
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s => s.sum fun _ e => e) hm'
  have hadd : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    change multiOrder (m + Finsupp.single i 1) = multiOrder m + 1
    rw [multiOrder_add]
    simp [multiOrder]
  omega

theorem totalDegree_separant5_le (f : Row5) :
    (separant5 f).totalDegree ≤ f.totalDegree - 1 :=
  totalDegree_pderiv_le_sub (4 : Fin 5) f

theorem totalDegree_partialFlow5_le (U : Row5) :
    (partialFlow5 U).totalDegree ≤ U.totalDegree := by
  unfold partialFlow5
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_coeffDerivRow_le U) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  by_cases hp : MvPolynomial.pderiv i.castSucc U = 0
  · simp [hp]
  · have hpos : 1 ≤ U.totalDegree := by
      have hne : (MvPolynomial.pderiv i.castSucc U).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hp
      obtain ⟨m, hm⟩ := hne
      have hm' : m + Finsupp.single i.castSucc 1 ∈ U.support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_pderiv] at hm
        intro hc
        exact hm (by rw [hc, zero_mul])
      have hle : (m + Finsupp.single i.castSucc 1).sum (fun _ e => e) ≤ U.totalDegree :=
        Finset.le_sup (f := fun s => s.sum fun _ e => e) hm'
      have hadd : (m + Finsupp.single i.castSucc 1).sum (fun _ e => e) =
          m.sum (fun _ e => e) + 1 := by
        change multiOrder (m + Finsupp.single i.castSucc 1) = multiOrder m + 1
        rw [multiOrder_add]; simp [multiOrder]
      omega
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
        MvPolynomial.pderiv i.castSucc U)
      (MvPolynomial.X i.succ)
    have h2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom))
      (MvPolynomial.pderiv i.castSucc U)
    have h3 := totalDegree_pderiv_le_sub i.castSucc U
    rw [MvPolynomial.totalDegree_X] at h1
    rw [MvPolynomial.totalDegree_C, zero_add] at h2
    omega

theorem totalDegree_flowNumerator5_le (f U : Row5) (hU : 1 ≤ U.totalDegree ∨ 1 ≤ f.totalDegree) :
    (flowNumerator5 f U).totalDegree ≤ U.totalDegree + (f.totalDegree - 1) := by
  unfold flowNumerator5
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · have h1 := MvPolynomial.totalDegree_mul (separant5 f) (partialFlow5 U)
    have h2 := totalDegree_separant5_le f
    have h3 := totalDegree_partialFlow5_le U
    omega
  · by_cases hp : MvPolynomial.pderiv (4 : Fin 5) U = 0
    · simp [hp]
    · have hU1 : 1 ≤ U.totalDegree := by
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
        have hm' : m + Finsupp.single (4 : Fin 5) 1 ∈ U.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_pderiv] at hm
          intro hc
          exact hm (by rw [hc, zero_mul])
        have hle : (m + Finsupp.single (4 : Fin 5) 1).sum (fun _ e => e) ≤ U.totalDegree :=
          Finset.le_sup (f := fun s => s.sum fun _ e => e) hm'
        have hadd : (m + Finsupp.single (4 : Fin 5) 1).sum (fun _ e => e) =
            m.sum (fun _ e => e) + 1 := by
          change multiOrder (m + Finsupp.single (4 : Fin 5) 1) = multiOrder m + 1
          rw [multiOrder_add]; simp [multiOrder]
        omega
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.pderiv (4 : Fin 5) U) (partialFlow5 f)
      have h2 := totalDegree_pderiv_le_sub (4 : Fin 5) U
      have h3 := totalDegree_partialFlow5_le f
      rcases hU with _ | hf1
      · by_cases hf0 : f.totalDegree = 0
        · have hfC : partialFlow5 f = MvPolynomial.C (f.coeff 0).derivative := by
            have hfc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0
            rw [hfc, partialFlow5_C]
            simp
          rw [hfC, mul_comm]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]; omega)
        · omega
      · omega

theorem totalDegree_jetNumerator5_le (f : Row5) (hf : 1 ≤ f.totalDegree) (k : ℕ) :
    (jetNumerator5 f k).totalDegree ≤ 1 + 2 * k * (f.totalDegree - 1) := by
  induction k with
  | zero =>
    simp [jetNumerator5, MvPolynomial.totalDegree_X]
  | succ k ih =>
    unfold jetNumerator5 clearedStep5
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · have h1 := MvPolynomial.totalDegree_mul (separant5 f) (flowNumerator5 f (jetNumerator5 f k))
      have h2 := totalDegree_separant5_le f
      have h3 := totalDegree_flowNumerator5_le f (jetNumerator5 f k) (Or.inr hf)
      have hmul : 2 * (k + 1) * (f.totalDegree - 1) =
          2 * k * (f.totalDegree - 1) + (f.totalDegree - 1) + (f.totalDegree - 1) := by ring
      omega
    · have h1 := MvPolynomial.totalDegree_mul
        (MvPolynomial.C ((2 * k : ℕ) : Polynomial K1_13.Geom) * flowNumerator5 f (separant5 f))
        (jetNumerator5 f k)
      have h2 := MvPolynomial.totalDegree_mul
        (MvPolynomial.C ((2 * k : ℕ) : Polynomial K1_13.Geom))
        (flowNumerator5 f (separant5 f))
      have h3 := totalDegree_flowNumerator5_le f (separant5 f) (Or.inr hf)
      have h4 := totalDegree_separant5_le f
      rw [MvPolynomial.totalDegree_C, zero_add] at h2
      have hmul : 2 * (k + 1) * (f.totalDegree - 1) =
          2 * k * (f.totalDegree - 1) + (f.totalDegree - 1) + (f.totalDegree - 1) := by ring
      omega

/-! ### Value Cut Construction (`exists_value_cut_5`) in `GeoJets5` -/

/-- Constants `Geom ↪ GenericField` (`c ↦ C c / 1`). -/
private abbrev constants5 : K1_13.Geom →+* K1_13_6.GenericField :=
  polyToGeneric.comp Polynomial.C

/-- Generic center `x ∈ GenericField` (`X / 1`). -/
private abbrev center5 : K1_13_6.GenericField :=
  polyToGeneric Polynomial.X

private theorem eval_at_center5 (S : Polynomial K1_13.Geom) :
    (S.map constants5).eval center5 = polyToGeneric S := by
  rw [Polynomial.eval_map]
  change Polynomial.eval₂RingHom constants5 center5 S = polyToGeneric S
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp [constants5]
  · simp [center5]

private theorem taylor_value5 {L : ℕ} (S : Polynomial K1_13.Geom) (hS : S.natDegree < L)
    (x : K1_13.Geom) :
    (∑ i : Fin L, polyToGeneric (Polynomial.hasseDeriv i.val S) *
      (constants5 x - center5) ^ i.val) = constants5 (S.eval x) := by
  let P := S.map constants5
  have hdeg : (Polynomial.taylor center5 P).natDegree < L := by
    rw [Polynomial.natDegree_taylor]
    exact Polynomial.natDegree_map_le.trans_lt hS
  have hcoeff (i : ℕ) :
      (Polynomial.taylor center5 P).coeff i = polyToGeneric (Polynomial.hasseDeriv i S) := by
    rw [Polynomial.taylor_coeff]
    change (Polynomial.hasseDeriv i (S.map constants5)).eval center5 = _
    rw [Polynomial.hasseDeriv_map, eval_at_center5]
  have heval := (Polynomial.taylor center5 P).eval_eq_sum_range' hdeg (constants5 x - center5)
  rw [← Fin.sum_univ_eq_sum_range] at heval
  simp only [hcoeff] at heval
  rw [Polynomial.taylor_eval_sub,
    show P.eval (constants5 x) = constants5 (S.eval x) from
      Polynomial.eval_map_apply constants5 x] at heval
  exact heval.symm

private theorem factorial_cast_ne_zero5 {k : ℕ} (hk : k < K1.p) :
    (k.factorial : K1_13.Geom) ≠ 0 := by
  intro h0
  have hp : Nat.Prime K1.p :=
    (CharP.char_is_prime_or_zero K1.K K1.p).resolve_right (by decide)
  have hdvd : K1.p ∣ k.factorial := (CharP.cast_eq_zero_iff K1_13.Geom K1.p k.factorial).mp h0
  have hle : K1.p ≤ k := (hp.dvd_factorial).mp hdvd
  omega

private theorem ordinary_eq_hasse5 (S : Polynomial K1_13.Geom) (n : ℕ) :
    Polynomial.derivative^[n] S =
      Polynomial.C (n.factorial : K1_13.Geom) * Polynomial.hasseDeriv n S := by
  ext m
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C_mul, Polynomial.hasseDeriv_coeff,
    Nat.descFactorial_eq_factorial_mul_choose]
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Common denominator `(separant5 f)^(2 * L)` of the `L`-step order-4 Taylor chart. -/
def chartDenom5 (L : ℕ) (f : Row5) : Row5 :=
  separant5 f ^ (2 * L)

/-- `i`-th numerator of the `L`-step order-4 Taylor chart recovering `S^{[i]}`. -/
def chartNum5 (L : ℕ) (f : Row5) (i : Fin L) : Row5 :=
  if h : i.val < 5 then
    chartDenom5 L f * MvPolynomial.X ⟨i.val, h⟩
  else
    MvPolynomial.C (Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹) *
      (separant5 f ^ (2 * (L - i.val)) * jetNumerator5 f i.val)

/-- Explicit value-cut polynomial in `GeoJets5` cutting out `S(x) = a` along `{f = 0}`. -/
def valueCut5 (L : ℕ) (f : Row5) (x a : K1.K) : GeoJets5 :=
  MvPolynomial.C (-constants5 (K1_13.embed a)) * toGenericField5 (chartDenom5 L f) +
    ∑ i : Fin L,
      MvPolynomial.C ((constants5 (K1_13.embed x) - center5) ^ i.val) *
        toGenericField5 (chartNum5 L f i)

theorem totalDegree_chartDenom5_le (L : ℕ) (f : Row5) :
    (chartDenom5 L f).totalDegree ≤ 2 * L * (f.totalDegree - 1) := by
  unfold chartDenom5
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (totalDegree_separant5_le f))

theorem totalDegree_chartNum5_le {L : ℕ} (_hL : 1 ≤ L) (f : Row5) (hf : 1 ≤ f.totalDegree)
    (i : Fin L) : (chartNum5 L f i).totalDegree ≤ 2 * L * f.totalDegree := by
  unfold chartNum5
  split_ifs with hlt
  · have h1 := MvPolynomial.totalDegree_mul (chartDenom5 L f) (MvPolynomial.X ⟨i.val, hlt⟩)
    have h2 := totalDegree_chartDenom5_le L f
    rw [MvPolynomial.totalDegree_X] at h1
    have hmul : 2 * L * (f.totalDegree - 1) + 2 * L = 2 * L * f.totalDegree := by
      calc
        2 * L * (f.totalDegree - 1) + 2 * L = 2 * L * ((f.totalDegree - 1) + 1) := by ring
        _ = 2 * L * f.totalDegree := by rw [Nat.sub_add_cancel hf]
    omega
  · have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹))
      (separant5 f ^ (2 * (L - i.val)) * jetNumerator5 f i.val)
    have h2 := MvPolynomial.totalDegree_mul
      (separant5 f ^ (2 * (L - i.val))) (jetNumerator5 f i.val)
    have h3 := (MvPolynomial.totalDegree_pow (separant5 f) (2 * (L - i.val))).trans
      (Nat.mul_le_mul_left _ (totalDegree_separant5_le f))
    have h4 := totalDegree_jetNumerator5_le f hf i.val
    rw [MvPolynomial.totalDegree_C, zero_add] at h1
    have hsum : 2 * (L - i.val) * (f.totalDegree - 1) + 2 * i.val * (f.totalDegree - 1) =
        2 * L * (f.totalDegree - 1) := by
      have hi : i.val ≤ L := i.isLt.le
      calc
        2 * (L - i.val) * (f.totalDegree - 1) + 2 * i.val * (f.totalDegree - 1)
          = 2 * ((L - i.val) + i.val) * (f.totalDegree - 1) := by ring
        _ = 2 * L * (f.totalDegree - 1) := by rw [Nat.sub_add_cancel hi]
    have hmul : 2 * L * (f.totalDegree - 1) + 2 * L = 2 * L * f.totalDegree := by
      calc
        2 * L * (f.totalDegree - 1) + 2 * L = 2 * L * ((f.totalDegree - 1) + 1) := by ring
        _ = 2 * L * f.totalDegree := by rw [Nat.sub_add_cancel hf]
    omega

theorem totalDegree_valueCut5_le {L : ℕ} (hL : 1 ≤ L) (f : Row5) (hf : 1 ≤ f.totalDegree)
    (x a : K1.K) : (valueCut5 L f x a).totalDegree ≤ 2 * L * f.totalDegree := by
  unfold valueCut5
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_toGenericField5]
    exact (totalDegree_chartDenom5_le L f).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_toGenericField5]
    exact totalDegree_chartNum5_le hL f hf i

/-- **Order-4 Value Cut (`Fin 5`)**: lifts `PortLow6.exists_value_cut` to `Row5` / `GeoJets5`. -/
theorem exists_value_cut_5 {L : ℕ} (hL1 : 1 ≤ L) (hLp : L ≤ K1.p) (f : Row5)
    (hf : 1 ≤ f.totalDegree) (x a : K1.K) :
    ∃ D : GeoJets5, D.totalDegree ≤ 2 * L * f.totalDegree ∧
      ∀ S : Polynomial K1.K, S.natDegree < L →
        K1_13.atJet f (K1_13.extend S) = 0 →
        RegularAt5 f (K1_13.extend S) →
        (evalGeneric5 (K1_13.extend S) D = 0 ↔ S.eval x = a) := by
  refine ⟨valueCut5 L f x a, totalDegree_valueCut5_le hL1 f hf x a, ?_⟩
  intro S hS hvan hreg
  have hden : K1_13.atJet (chartDenom5 L f) (K1_13.extend S) =
      K1_13.atJet (separant5 f) (K1_13.extend S) ^ (2 * L) := by
    unfold chartDenom5 K1_13.atJet
    rw [map_pow]
  have hden_ne : evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) ≠ 0 := by
    rw [evalGeneric5_toGenericField5, map_ne_zero_iff _ polyToGeneric_injective, hden]
    exact pow_ne_zero _ hreg
  have hrec : ∀ i : Fin L,
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartNum5 L f i)) =
        evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) *
          polyToGeneric (Polynomial.hasseDeriv i.val (K1_13.extend S)) := by
    intro i
    rw [evalGeneric5_toGenericField5, evalGeneric5_toGenericField5, ← map_mul]
    apply congrArg polyToGeneric
    unfold chartNum5
    split_ifs with hlt
    · unfold K1_13.atJet
      rw [map_mul, MvPolynomial.eval_X]
      rfl
    · unfold K1_13.atJet
      rw [map_mul, map_mul, map_pow, MvPolynomial.eval_C]
      change Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹ *
          (K1_13.atJet (separant5 f) (K1_13.extend S) ^ (2 * (L - i.val)) *
            K1_13.atJet (jetNumerator5 f i.val) (K1_13.extend S)) = _
      rw [eval_jetNumerator5 f (K1_13.extend S) hvan i.val, ordinary_eq_hasse5]
      have hinv : Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹ *
          Polynomial.C (i.val.factorial : K1_13.Geom) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (factorial_cast_ne_zero5 (i.isLt.trans_le hLp)), map_one]
      have hpow : 2 * (L - i.val) + 2 * i.val = 2 * L := by
        rw [← Nat.mul_add, Nat.sub_add_cancel i.isLt.le]
      calc
        Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹ *
            (K1_13.atJet (separant5 f) (K1_13.extend S) ^ (2 * (L - i.val)) *
              (K1_13.atJet (separant5 f) (K1_13.extend S) ^ (2 * i.val) *
                (Polynomial.C (i.val.factorial : K1_13.Geom) *
                  Polynomial.hasseDeriv i.val (K1_13.extend S))))
          = (Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹ *
              Polynomial.C (i.val.factorial : K1_13.Geom)) *
            ((K1_13.atJet (separant5 f) (K1_13.extend S) ^ (2 * (L - i.val)) *
              K1_13.atJet (separant5 f) (K1_13.extend S) ^ (2 * i.val)) *
              Polynomial.hasseDeriv i.val (K1_13.extend S)) := by ring
        _ = K1_13.atJet (chartDenom5 L f) (K1_13.extend S) *
              Polynomial.hasseDeriv i.val (K1_13.extend S) := by
          rw [hinv, one_mul, ← pow_add, hpow, hden]
  have hdeg : (K1_13.extend S).natDegree < L := Polynomial.natDegree_map_le.trans_lt hS
  have hval := taylor_value5 (K1_13.extend S) hdeg (K1_13.embed x)
  rw [Polynomial.eval_map_apply] at hval
  have hsum :
      (∑ i : Fin L, (constants5 (K1_13.embed x) - center5) ^ i.val *
        (evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) *
          polyToGeneric (Polynomial.hasseDeriv i.val (K1_13.extend S)))) =
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) *
        constants5 (K1_13.embed (S.eval x)) := by
    rw [← hval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold valueCut5
  simp only [map_add, map_sum, map_mul, evalGeneric5, MvPolynomial.eval_C]
  change (-constants5 (K1_13.embed a)) *
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) +
    (∑ i : Fin L, (constants5 (K1_13.embed x) - center5) ^ i.val *
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartNum5 L f i))) = 0 ↔ _
  simp only [hrec, hsum]
  rw [show -constants5 (K1_13.embed a) *
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) +
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) *
        constants5 (K1_13.embed (S.eval x)) =
      evalGeneric5 (K1_13.extend S) (toGenericField5 (chartDenom5 L f)) *
        (constants5 (K1_13.embed (S.eval x)) - constants5 (K1_13.embed a)) by ring,
    mul_eq_zero, or_iff_right hden_ne, sub_eq_zero]
  exact (polyToGeneric_injective.comp Polynomial.C_injective).eq_iff.trans
    K1_13.embed.injective.eq_iff

/-! ### Self-Contained Incidence Bound (`46194 * Γ.card ≤ 82492 * d + 46194`) -/

private theorem occupancy_local {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (marks : Finset α) (nodes : Finset ι) (B : α → Finset ι) (x t cap : ℕ)
    (hB : ∀ a ∈ marks, B a ⊆ nodes ∧ (B a).card = x)
    (hpair : ∀ a ∈ marks, ∀ b ∈ marks, a ≠ b → (B a ∩ B b).card ≤ t)
    (hocc : ∀ i ∈ nodes, (marks.filter fun a => i ∈ B a).card ≤ cap) :
    (marks.card * x) ^ 2 ≤ nodes.card * (marks.card * (x + (marks.card - 1) * t)) ∧
      marks.card * x ≤ nodes.card * cap := by
  classical
  let occ (i : ι) := (marks.filter fun a => i ∈ B a).card
  have section_eq (V : Finset ι) (hV : V ⊆ nodes) : (nodes.filter fun i => i ∈ V) = V := by
    ext i; exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨hV hi, hi⟩⟩
  have first : ∑ i ∈ nodes, occ i = marks.card * x := by
    calc
      _ = ∑ a ∈ marks, (B a).card := by
        simp only [occ, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_boole, Nat.cast_id, section_eq _ (hB a ha).1]
      _ = _ := by rw [Finset.sum_congr rfl (fun a ha => (hB a ha).2), Finset.sum_const, smul_eq_mul]
  have second : ∑ i ∈ nodes, occ i ^ 2 = ∑ a ∈ marks, ∑ b ∈ marks, (B a ∩ B b).card := by
    simp only [occ, sq, Finset.card_filter]
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have id_ite (i : ι) :
        (if i ∈ B a then 1 else 0 : ℕ) * (if i ∈ B b then 1 else 0) =
          if i ∈ B a ∩ B b then 1 else 0 := by
      by_cases h₁ : i ∈ B a <;> by_cases h₂ : i ∈ B b <;> simp [h₁, h₂]
    simp_rw [id_ite]
    rw [Finset.sum_boole, Nat.cast_id, section_eq _ (Finset.inter_subset_left.trans (hB a ha).1)]
  have hcs : (∑ i ∈ nodes, occ i) ^ 2 ≤ nodes.card * ∑ i ∈ nodes, occ i ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ i ∈ nodes, ∑ j ∈ nodes, ((occ i : ℤ) - (occ j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ nodes, ∑ j ∈ nodes, ((occ i : ℤ) - (occ j : ℤ)) ^ 2 =
        2 * ((nodes.card : ℤ) * ∑ i ∈ nodes, (occ i : ℤ) ^ 2 -
          (∑ i ∈ nodes, (occ i : ℤ)) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [← Finset.mul_sum]
      ring
    have hz : (∑ i ∈ nodes, (occ i : ℤ)) ^ 2 ≤
        (nodes.card : ℤ) * ∑ i ∈ nodes, (occ i : ℤ) ^ 2 := by
      linarith
    exact_mod_cast hz
  have hpair_sum : ∑ a ∈ marks, ∑ b ∈ marks, (B a ∩ B b).card ≤
      marks.card * (x + (marks.card - 1) * t) := by
    calc
      _ = ∑ a ∈ marks, ((B a ∩ B a).card + ∑ b ∈ marks.erase a, (B a ∩ B b).card) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.add_sum_erase _ _ ha]
      _ ≤ ∑ a ∈ marks, (x + (marks.card - 1) * t) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.inter_self, (hB a ha).2]
        refine Nat.add_le_add_left ?_ _
        calc
          ∑ b ∈ marks.erase a, (B a ∩ B b).card
            ≤ ∑ _b ∈ marks.erase a, t :=
              Finset.sum_le_sum fun b hb =>
                hpair a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
          _ = (marks.erase a).card * t := by rw [Finset.sum_const, smul_eq_mul]
          _ = (marks.card - 1) * t := by rw [Finset.card_erase_of_mem ha]
      _ = marks.card * (x + (marks.card - 1) * t) := by rw [Finset.sum_const, smul_eq_mul]
  constructor
  · rw [← first]
    exact hcs.trans (Nat.mul_le_mul_left _ (second ▸ hpair_sum))
  · rw [← first]
    calc
      ∑ i ∈ nodes, occ i ≤ ∑ _i ∈ nodes, cap := Finset.sum_le_sum hocc
      _ = nodes.card * cap := by rw [Finset.sum_const, smul_eq_mul]

private theorem incidence_arithmetic_local (errors m x gap cap : ℕ)
    (hm : 0 < m) (hg : 0 < gap) (hx : gap ≤ x) (he : 0 < errors)
    (hsecond : (m * x) ^ 2 ≤ (x + errors) * (m * (x + (m - 1) * (x - gap))))
    (hfirst : m * x ≤ (x + errors) * cap) :
    gap * m ≤ errors * cap + gap := by
  have hcancel : m * x ^ 2 ≤ (x + errors) * (x + (m - 1) * (x - gap)) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m * (m * x ^ 2) = (m * x) ^ 2 := by ring
      _ ≤ (x + errors) * (m * (x + (m - 1) * (x - gap))) := hsecond
      _ = m * ((x + errors) * (x + (m - 1) * (x - gap))) := by ring
  have hM : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub (by omega)
  have hX : ((x - gap : ℕ) : ℤ) = (x : ℤ) - gap := Int.ofNat_sub hx
  have hcancelZ : ((m * x ^ 2 : ℕ) : ℤ) ≤ (((x + errors) * (x + (m - 1) * (x - gap)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hcancel
  push_cast [hM, hX] at hcancelZ
  have hfirstZ : ((m * x : ℕ) : ℤ) ≤ (((x + errors) * cap : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hfirst
  push_cast at hfirstZ
  have secondZ : ((m : ℤ) * errors - ((m : ℤ) - 1) * gap) * x ≥ ((m : ℤ) - 1) * errors * gap := by
    nlinarith only [hcancelZ]
  have firstZ : ((m : ℤ) - (cap : ℤ)) * x ≤ (cap : ℤ) * errors := by
    nlinarith only [hfirstZ]
  by_contra h
  have hbadZ : (errors : ℤ) * cap + gap < (gap : ℤ) * m := by
    have : errors * cap + gap < gap * m := by omega
    exact_mod_cast this
  have hbad : (cap : ℤ) * errors < ((m : ℤ) - 1) * gap := by nlinarith only [hbadZ]
  have hxpos : 0 < (x : ℤ) := by omega
  have cmp : (m : ℤ) * errors - ((m : ℤ) - 1) * gap < ((m : ℤ) - (cap : ℤ)) * errors := by
    linarith only [hbad]
  have left := mul_lt_mul_of_pos_right cmp hxpos
  have right := mul_le_mul_of_nonneg_right firstZ (Int.natCast_nonneg errors)
  have hmid : ((m : ℤ) - (cap : ℤ)) * errors * x ≤ (cap : ℤ) * errors * errors := by
    linarith only [right]
  have hfinal : ((m : ℤ) - 1) * errors * gap < (cap : ℤ) * errors * errors :=
    lt_of_le_of_lt secondZ (lt_of_lt_of_le left hmid)
  have hepos : (0 : ℤ) < (errors : ℤ) := by exact_mod_cast he
  nlinarith only [hfinal, hbad, hepos]

/-- Sharp incidence capacity bound for `Messages6978` (`A = 179,652`, `D = 133,458`,
`err = 82,492`, `gap = 46,194`). -/
theorem section_capacity_6978 {w Γ s} (h : Messages6978 w Γ s) (d : ℕ)
    (hsection : ∀ i : K1.I, (∃ γ ∈ Γ, (s γ).eval (K1.node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (K1.node i) = w i).card ≤ d) :
    (179652 - 133458) * Γ.card ≤ (262144 - 179652) * d + (179652 - 133458) := by
  apply Koala6978.Jet4.incidence79_to_78
  classical
  by_cases hm : Γ.card ≤ 1
  · omega
  let hits (γ : K1.K) : Finset K1.I := Finset.univ.filter fun i => (s γ).eval (K1.node i) = w i
  let common : Finset K1.I := Finset.univ.filter fun i => ∀ γ ∈ Γ, (s γ).eval (K1.node i) = w i
  let nodes : Finset K1.I := Finset.univ \ common
  have common_le (γ : K1.K) (hγ : γ ∈ Γ) : common ⊆ hits γ := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 γ hγ⟩
  have hit_count (γ : K1.K) (hγ : γ ∈ Γ) : 179643 ≤ (hits γ).card := by
    obtain ⟨T, hT, ht⟩ := h.hits γ hγ
    exact hT.trans (Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i hi⟩)
  have pair_count (a : K1.K) (ha : a ∈ Γ) (b : K1.K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (hits a ∩ hits b).card ≤ 133415 := by
    let P := s a - s b
    have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (h.distinct ha hb eq)
    have hroots : ((hits a ∩ hits b).image K1.node).val ⊆ P.roots := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
      rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.eval_sub,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2, sub_self]
    have hcard_img : (hits a ∩ hits b).card = ((hits a ∩ hits b).image K1.node).card :=
      (Finset.card_image_of_injective _ ProximityPrize.Benchmark.IRSProfile.domain.injective).symm
    have hle_roots : ((hits a ∩ hits b).image K1.node).card ≤ P.roots.card := by
      have hsub : ((hits a ∩ hits b).image K1.node).val ≤ P.roots :=
        (Multiset.le_iff_subset ((hits a ∩ hits b).image K1.node).nodup).mpr hroots
      exact Multiset.card_le_card hsub
    exact (hcard_img.le.trans hle_roots).trans
      ((Polynomial.card_roots' P).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (h.degree79 a ha) (h.degree79 b hb))))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Γ.card)
  have hcommon : common.card ≤ 133415 :=
    (Finset.card_le_card (Finset.subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x := 179643 - common.card
  let t := 133415 - common.card
  have ht : t = x - 46228 := by dsimp [t, x]; omega
  have hx : 46228 ≤ x := by dsimp [x]; omega
  have hnodes : nodes.card = x + 82501 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ common), Finset.card_univ,
      ProximityPrize.Benchmark.IRSProfile.card_index]
    dsimp [x]
    omega
  have exists_trim (γ : K1.K) :
      ∃ T : Finset K1.I, γ ∈ Γ → T ⊆ hits γ \ common ∧ T.card = x := by
    by_cases hγ : γ ∈ Γ
    · have hc := hit_count γ hγ
      have hd : x ≤ (hits γ \ common).card := by
        rw [Finset.card_sdiff_of_subset (common_le γ hγ)]
        dsimp [x]
        omega
      obtain ⟨T, hT, hcT⟩ := Finset.exists_subset_card_eq hd
      exact ⟨T, fun _ => ⟨hT, hcT⟩⟩
    · exact ⟨∅, fun h => (hγ h).elim⟩
  choose T hT using exists_trim
  have into_nodes (γ : K1.K) (hγ : γ ∈ Γ) : T γ ⊆ nodes := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ((hT γ hγ).1 hi)).2⟩
  have overlap (a : K1.K) (ha : a ∈ Γ) (b : K1.K) (hb : b ∈ Γ) (hab : a ≠ b) :
      (T a ∩ T b).card ≤ t := by
    have cover : (T a ∩ T b) ∪ common ⊆ hits a ∩ hits b := by
      intro i hi
      rcases Finset.mem_union.mp hi with ht' | hc
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp ((hT a ha).1 (Finset.mem_inter.mp ht').1)).1,
           (Finset.mem_sdiff.mp ((hT b hb).1 (Finset.mem_inter.mp ht').2)).1⟩
      · exact Finset.mem_inter.mpr ⟨common_le a ha hc, common_le b hb hc⟩
    have disj : Disjoint (T a ∩ T b) common := Finset.disjoint_left.mpr fun i hi hi' =>
      (Finset.mem_sdiff.mp (into_nodes a ha (Finset.mem_inter.mp hi).1)).2 hi'
    have hc := (Finset.card_le_card cover).trans (pair_count a ha b hb hab)
    rw [Finset.card_union_of_disjoint disj] at hc
    dsimp [t]
    omega
  have occ_le (i : K1.I) (hi : i ∈ nodes) :
      (Γ.filter fun γ => i ∈ T γ).card ≤ d := by
    have proper : ∃ γ ∈ Γ, (s γ).eval (K1.node i) ≠ w i := by
      by_contra hc
      push Not at hc
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    refine (Finset.card_le_card ?_).trans (hsection i proper)
    intro γ hγ
    obtain ⟨hγ, hi⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr
      ⟨hγ, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((hT γ hγ).1 hi)).1).2⟩
  obtain ⟨sec, first⟩ := occupancy_local Γ nodes T x t d
    (fun γ hγ => ⟨into_nodes γ hγ, (hT γ hγ).2⟩) overlap occ_le
  rw [hnodes, ht] at sec
  rw [hnodes] at first
  exact incidence_arithmetic_local 82501 _ _ 46228 _ (by omega) (by decide) hx (by decide) sec first

/-! ### 5D Curve Counting Bound on `{f = 0}` (`curve_taylor_chart_bound_5D`) -/

private theorem jetPoint5_injOn {w Γ s} (hm : Messages6978 w Γ s) :
    Set.InjOn (fun γ => jetPoint5 (K1_13.extend (s γ))) (Γ : Set K1.K) := by
  intro γ hγ δ hδ heq
  apply hm.distinct hγ hδ
  have h0 := congrFun heq (0 : Fin 5)
  change polyToGeneric (Polynomial.hasseDeriv 0 (K1_13.extend (s γ))) =
    polyToGeneric (Polynomial.hasseDeriv 0 (K1_13.extend (s δ))) at h0
  rw [Polynomial.hasseDeriv_zero, LinearMap.id_apply, LinearMap.id_apply] at h0
  exact Polynomial.map_injective K1_13.embed K1_13.embed.injective (polyToGeneric_injective h0)

private theorem rat_ceil_nat_toNat (δ : ℕ) : (δ : ℚ).ceil.toNat = δ := by
  have h : (δ : ℚ).ceil = (δ : ℤ) := by
    unfold Rat.ceil
    simp
  rw [h, Int.toNat_natCast]

private theorem affineDegree_nat_of_natDegree_le_one {n : ℕ} {k : Type*} [Field k]
    (P : Ideal (MvPolynomial (Fin n) k))
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1) :
    ∃ δ : ℕ, MvPolynomial.affineDegree P = (δ : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  let H := MvPolynomial.affineHilbertPolynomial P
  by_cases h0 : H.natDegree = 0
  · refine ⟨MvPolynomial.affineHilbertFunction P N₀, ?_⟩
    rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff, h0, Nat.factorial_zero, Nat.cast_one,
      one_mul]
    have hev := hN₀ N₀ le_rfl
    have hconst : H.eval (N₀ : ℚ) = H.coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C]
    exact hconst.symm.trans hev
  · have h1 : H.natDegree = 1 := by dsimp only [H] at h0 ⊢; omega
    have hev0 := hN₀ N₀ le_rfl
    have hev1 := hN₀ (N₀ + 1) (Nat.le_succ N₀)
    have hlin : ∀ x : ℚ, H.eval x = H.coeff 0 + H.coeff 1 * x := fun x => by
      rw [Polynomial.eval_eq_sum_range, h1]
      simp [Finset.sum_range_succ]
    have hdiff : H.coeff 1 =
        (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) -
          (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := by
      rw [← hev0, ← hev1, hlin, hlin]
      push_cast
      ring
    have hdeg : MvPolynomial.affineDegree P = H.coeff 1 := by
      rw [MvPolynomial.affineDegree, Polynomial.leadingCoeff, h1, Nat.factorial_one,
        Nat.cast_one, one_mul]
    have hnn : (0 : ℚ) ≤ H.coeff 1 := hdeg ▸ MvPolynomial.affineDegree_nonneg P
    have hle : MvPolynomial.affineHilbertFunction P N₀ ≤
        MvPolynomial.affineHilbertFunction P (N₀ + 1) := by
      have : (0 : ℚ) ≤ (MvPolynomial.affineHilbertFunction P (N₀ + 1) : ℚ) -
          (MvPolynomial.affineHilbertFunction P N₀ : ℚ) := hdiff ▸ hnn
      exact_mod_cast sub_nonneg.mp this
    refine ⟨MvPolynomial.affineHilbertFunction P (N₀ + 1) -
      MvPolynomial.affineHilbertFunction P N₀, ?_⟩
    rw [hdeg, hdiff, Nat.cast_sub hle]

/-- Single-curve bound on `{f = 0} ⊂ 𝔸⁵` intersected with the `L = 133,459` Taylor chart `T_L(f)`. -/
theorem single_curve_taylor_chart_bound_5D {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row5) (hon : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (P : Ideal GeoJets5) (hP : P.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    (hcov : ∀ γ ∈ Γ, jetPoint5 (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GenericField P) :
    (179652 - 133458) * Γ.card ≤
      (262144 - 179652) * (2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat) +
        (179652 - 133458) := by
  classical
  by_cases hΓ0 : Γ = ∅
  · subst hΓ0; simp
  obtain ⟨γ₀, hγ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hΓ0
  have hf_pos : 1 ≤ f.totalDegree := by
    have hsep_ne : separant5 f ≠ 0 := by
      intro h0
      exact hreg γ₀ hγ₀ (by rw [h0]; simp [K1_13.atJet])
    obtain ⟨m, hm_supp⟩ := MvPolynomial.support_nonempty.mpr hsep_ne
    have hm' : m + Finsupp.single (4 : Fin 5) 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hm_supp ⊢
      rw [separant5, MvPolynomial.coeff_pderiv] at hm_supp
      intro hc
      exact hm_supp (by rw [hc, zero_mul])
    have hle : (m + Finsupp.single (4 : Fin 5) 1).sum (fun _ e => e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hm'
    have hadd : (m + Finsupp.single (4 : Fin 5) 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      change multiOrder (m + Finsupp.single (4 : Fin 5) 1) = multiOrder m + 1
      rw [multiOrder_add]; simp [multiOrder]
    omega
  have hinj : Set.InjOn (fun γ => jetPoint5 (K1_13.extend (s γ))) (Γ : Set K1.K) :=
    jetPoint5_injOn hm
  obtain ⟨δ, hδ⟩ := affineDegree_nat_of_natDegree_le_one P hdim
  have hceil : (MvPolynomial.affineDegree P).ceil.toNat = δ := by
    rw [hδ, rat_ceil_nat_toNat]
  rw [hceil]
  apply section_capacity_6978 hm (2 * 133459 * f.totalDegree * δ)
  intro i ⟨γ₁, hγ₁, hmiss⟩
  by_cases hzero : (MvPolynomial.affineHilbertPolynomial P).natDegree = 0
  · have hbound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree
      (K := K1_13_6.GenericField) P hzero
    have hsub : (↑(Γ.image fun γ => jetPoint5 (K1_13.extend (s γ))) :
        Set (Fin 5 → K1_13_6.GenericField)) ⊆ MvPolynomial.zeroLocus K1_13_6.GenericField P := by
      intro x hx
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hcov γ hγ
    have hcard := Set.ncard_le_ncard hsub hbound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hcard
    have hΓle : Γ.card ≤ δ := by
      have hq : (Γ.card : ℚ) ≤ (δ : ℚ) := (Nat.cast_le.mpr hcard).trans (hδ ▸ hbound.2)
      exact_mod_cast hq
    have hmul : δ ≤ 2 * 133459 * f.totalDegree * δ :=
      Nat.le_mul_of_pos_left δ (by positivity)
    exact (Finset.card_filter_le _ _).trans (hΓle.trans hmul)
  · have hone : (MvPolynomial.affineHilbertPolynomial P).natDegree = 1 := by omega
    obtain ⟨D, hDdeg, hDeval⟩ := exists_value_cut_5 (L := 133459) (by omega)
      (by decide : 133459 ≤ K1.p) f hf_pos (K1.node i) (w i)
    have hproper : D ∉ P := by
      intro hDP
      have h0 : evalGeneric5 (K1_13.extend (s γ₁)) D = 0 := hcov γ₁ hγ₁ D hDP
      have hdeg1 : (s γ₁).natDegree < 133459 := Nat.lt_succ_of_le (hm.degree γ₁ hγ₁)
      exact hmiss ((hDeval (s γ₁) hdeg1 (hon γ₁ hγ₁) (hreg γ₁ hγ₁)).mp h0)
    let U := Γ.filter fun γ => (s γ).eval (K1.node i) = w i
    let Ps := (P ⊔ Ideal.span {D}).minimalPrimesFinset
    let part (Q : Ideal GeoJets5) :=
      U.filter fun γ => jetPoint5 (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GenericField Q
    have hcover : U ⊆ Ps.biUnion part := by
      intro γ hγ
      obtain ⟨hγΓ, hv⟩ := Finset.mem_filter.mp hγ
      have hdegγ : (s γ).natDegree < 133459 := Nat.lt_succ_of_le (hm.degree γ hγΓ)
      have hD0 : evalGeneric5 (K1_13.extend (s γ)) D = 0 :=
        (hDeval (s γ) hdegγ (hon γ hγΓ) (hreg γ hγΓ)).mpr hv
      have hp : jetPoint5 (K1_13.extend (s γ)) ∈
          MvPolynomial.zeroLocus K1_13_6.GenericField (P ⊔ Ideal.span {D}) :=
        MvPolynomial.mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hcov γ hγΓ, hD0⟩
      let M := RingHom.ker (MvPolynomial.eval (jetPoint5 (K1_13.extend (s γ))))
      have _ : M.IsPrime := RingHom.ker_isPrime _
      have hJM : P ⊔ Ideal.span {D} ≤ M := fun g hg => hp g hg
      obtain ⟨Q, hQ, hQM⟩ := Ideal.exists_minimalPrimes_le hJM
      have hγQ : jetPoint5 (K1_13.extend (s γ)) ∈
          MvPolynomial.zeroLocus K1_13_6.GenericField Q := fun g hg => hQM hg
      exact Finset.mem_biUnion.mpr
        ⟨Q, Ideal.mem_minimalPrimesFinset.mpr hQ, Finset.mem_filter.mpr ⟨hγ, hγQ⟩⟩
    have hpart_le : ∀ Q ∈ Ps, ((part Q).card : ℚ) ≤ MvPolynomial.affineDegree Q := by
      intro Q hQ
      have hmin := Ideal.mem_minimalPrimesFinset.mp hQ
      have _ := hP
      have hQdim : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 0 := by
        have hdrop := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hproper hmin
        omega
      have hbound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree
        (K := K1_13_6.GenericField) Q hQdim
      have hsub : (↑((part Q).image fun γ => jetPoint5 (K1_13.extend (s γ))) :
          Set (Fin 5 → K1_13_6.GenericField)) ⊆ MvPolynomial.zeroLocus K1_13_6.GenericField Q := by
        intro x hx
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact (Finset.mem_filter.mp hγ).2
      have hcard := Set.ncard_le_ncard hsub hbound.1
      have hinjQ : Set.InjOn (fun γ => jetPoint5 (K1_13.extend (s γ))) (part Q : Set K1.K) :=
        hinj.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinjQ] at hcard
      exact (Nat.cast_le.mpr hcard).trans hbound.2
    have _ := hP
    have hbez := MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le
      (P := P) hproper hDdeg
    have hU_rat : (U.card : ℚ) ≤ (2 * 133459 * f.totalDegree * δ : ℕ) := by
      calc
        (U.card : ℚ)
          ≤ (∑ Q ∈ Ps, (part Q).card : ℕ) := by
            exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        _ = ∑ Q ∈ Ps, ((part Q).card : ℚ) := by push_cast; rfl
        _ ≤ ∑ Q ∈ Ps, MvPolynomial.affineDegree Q := Finset.sum_le_sum hpart_le
        _ ≤ ((2 * 133459 * f.totalDegree : ℕ) : ℚ) * MvPolynomial.affineDegree P := hbez
        _ = (2 * 133459 * f.totalDegree * δ : ℕ) := by rw [hδ]; push_cast; ring
    exact_mod_cast hU_rat

/-- **1D Curve Family Counting Bound on `{f = 0} ⊂ 𝔸⁵`** intersected with one `L = 133,459`
Taylor chart `T_L(f)`. Matches the frozen Group 2 specification in `GATE05_BUILD_SPEC.md` §4. -/
theorem curve_taylor_chart_bound_5D {w Γ s} (hm : Messages6978 w Γ s)
    (f : Row5) (hon : ∀ γ ∈ Γ, K1_13.atJet f (K1_13.extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, RegularAt5 f (K1_13.extend (s γ)))
    (C : Finset (Ideal GeoJets5))
    (hC : ∀ P ∈ C, P.IsPrime ∧ (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1)
    (hcov : ∀ γ ∈ Γ, ∃ P ∈ C, jetPoint5 (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GenericField P) :
    (179652 - 133458) * Γ.card ≤
      (262144 - 179652) * (2 * 133459 * f.totalDegree *
        (∑ P ∈ C, MvPolynomial.affineDegree P).ceil.toNat) + (179652 - 133458) * C.card := by
  classical
  let part (P : Ideal GeoJets5) :=
    Γ.filter fun γ => jetPoint5 (K1_13.extend (s γ)) ∈ MvPolynomial.zeroLocus K1_13_6.GenericField P
  have hcover : Γ ⊆ C.biUnion part := by
    intro γ hγ
    obtain ⟨P, hPC, hγP⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨P, hPC, Finset.mem_filter.mpr ⟨hγ, hγP⟩⟩
  have hsum_ceil :
      ∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat =
        (∑ P ∈ C, MvPolynomial.affineDegree P).ceil.toNat := by
    have hnat : ∀ P ∈ C, ∃ δ : ℕ, MvPolynomial.affineDegree P = (δ : ℚ) :=
      fun P hP => affineDegree_nat_of_natDegree_le_one P (hC P hP).2
    choose δ hδ using hnat
    have h1 : ∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat =
        ∑ P ∈ C.attach, δ P.1 P.2 := by
      rw [← Finset.sum_attach C]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [hδ P.1 P.2, rat_ceil_nat_toNat]
    have h2 : ∑ P ∈ C, MvPolynomial.affineDegree P =
        ((∑ P ∈ C.attach, δ P.1 P.2 : ℕ) : ℚ) := by
      rw [← Finset.sum_attach C, Nat.cast_sum]
      exact Finset.sum_congr rfl fun P _ => hδ P.1 P.2
    rw [h1, h2, rat_ceil_nat_toNat]
  calc
    (179652 - 133458) * Γ.card
      ≤ (179652 - 133458) * ∑ P ∈ C, (part P).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ P ∈ C, (179652 - 133458) * (part P).card := Finset.mul_sum _ _ _
    _ ≤ ∑ P ∈ C, ((262144 - 179652) *
          (2 * 133459 * f.totalDegree * (MvPolynomial.affineDegree P).ceil.toNat) +
          (179652 - 133458)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hsub : part P ⊆ Γ := Finset.filter_subset _ _
        exact single_curve_taylor_chart_bound_5D (hm.mono hsub) f
          (fun γ hγ => hon γ (hsub hγ)) (fun γ hγ => hreg γ (hsub hγ))
          P (hC P hP).1 (hC P hP).2 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    _ = (262144 - 179652) * (2 * 133459 * f.totalDegree *
          ∑ P ∈ C, (MvPolynomial.affineDegree P).ceil.toNat) +
        (179652 - 133458) * C.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm C.card,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hsum_ceil]

end

end Koala6978.Jet4.AlgGeo
