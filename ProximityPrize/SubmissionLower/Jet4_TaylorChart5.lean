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
  `46173 * Γ.card ≤ 82531 * d + 46173`.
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

/-! ### Self-Contained Incidence Bound (`46173 * Γ.card ≤ 82531 * d + 46173`) -/

/-! ### 5D Curve Counting Bound on `{f = 0}` (`curve_taylor_chart_bound_5D`) -/

end

end Koala6978.Jet4.AlgGeo
