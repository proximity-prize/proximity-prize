/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.SmallSubst93
import ProximityPrize.SubmissionLower.Order2_6972SmallEscape
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry
import ProximityPrize.SubmissionLower.Z6969Pack0526
import ProximityPrize.SubmissionLower.Z6969Pack0534


set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-!
# Order-2 Degenerate Case Bound (Case B: `jacDet G = 0`)

Completes the Case B point-count bound for all 3 branches of `DegenerateCase G s`:
1. `zeroSeeds`: `ZeroSeeds.roots` + `ZeroSeeds.line` (`≤ 1 + 1 * R`).
2. `oneSeed j`: `separant_zero_card_le` (with `S₀ = 1`) for singular marks +
   `OneSeed.native_at` for regular marks (`≤ 3*(p+1)*s + (4*s^2 + 2*s) * R^2`).
3. `hasCurve Q₀`:
   - Singular/separant marks (`G₁ = 0 ∨ ∂Q₀/∂y₂ = 0`): `separant_zero_card_le`
     with `D = 4*s - 1`, `d2 = s - 1` (`≤ 3*(p+1)*s + ((10*s - 4)*s^2 + 2*((6*s - 3)*s)*s) * R^2`).
   - Regular marks (`G₁ ≠ 0 ∧ ∂Q₀/∂y₂ ≠ 0`): order-2 jet ladder (`step2` + `jetNum`)
     + `P1_7_3.interpolation_weights` + `supplies_from_nodes_scaled`
     + `EmbeddedCount.hypersurface` (`≤ (4*s)^3 * R^2`).
-/

namespace Koala6993.Order2Small93
open Koala6972.Order2Small (DegenerateCaseTightGen degenerate_tight_of_jacDet_eq_zero_gen)

open Koala6978.Order2Upper (fx_deriv_mul two_mul_hasse2 diff_deriv_mul liftFX3 clearedSubstGen evaluate_clearedSubstGen algebraMap_clearedSubstGen evalJet2_liftFX3 substEval2_liftFX3)

open Koala6971.Order2

noncomputable section

open K1 (K I p node)
open K1_14 (L FX Jet jetAt atX liftPoly seedEmbedding)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6969
open scoped Classical BigOperators Differential

attribute [local instance]
  Research6966.GenericPhysicalCentre.physical
  Research6966.GenericPhysicalCentre.seeds

private theorem totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R]
    (S : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ S, f i).totalDegree ≤ S.sup fun i => (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private theorem le_degOf_mem {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {e : σ →₀ ℕ} (i : σ) (he : e ∈ P.support) : e i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun d : σ →₀ ℕ => d i) he

/-! ### 1. Order-2 Jet Ladder on a Curve `Q₀(y₀, y₁, y₂) = 0` -/

private theorem jet_factor_local (S : Polynomial K) (j : ℕ) :
    Differential.deriv^[j] (atX S) =
      (j.factorial : FX) *
        (Polynomial.taylor K1_14_2_4_2.center (S.map seedEmbedding)).coeff j := by
  rw [show Differential.deriv^[j] (atX S) = atX (Polynomial.derivative^[j] S) from by
    rw [atX, Research6966.GenericPhysicalCentre.physical_iterate]
    simp [atX, liftPoly]]
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, K1_14_2_4_2.eval_center]
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) j) S
  rw [← h, LinearMap.smul_apply]
  simp only [nsmul_eq_mul, atX, liftPoly, Polynomial.map_mul, Polynomial.map_natCast,
    map_mul, map_natCast]

private theorem deriv_atX_eq (S : Polynomial K) :
    Differential.deriv (atX S) = atX S.derivative := by
  rw [atX, Research6966.GenericPhysicalCentre.physical_poly]
  simp [atX, liftPoly]

private theorem deriv_atX_derivative_eq (S : Polynomial K) :
    Differential.deriv (atX S.derivative) = 2 * atX (hasse2 S) := by
  rw [deriv_atX_eq, ← two_mul_hasse2 S, atX, liftPoly, Polynomial.map_mul,
    Polynomial.map_ofNat, map_mul, map_ofNat, atX, liftPoly]

/-- Total derivative without the `y₂'` term:
`∂_x F + (∂F/∂y₀) y₁ + (∂F/∂y₁) (2 y₂)`. -/
private def totalDerivNoY2 (F : MvPolynomial (Fin 3) FX) : MvPolynomial (Fin 3) FX :=
  Differential.deriv F +
    MvPolynomial.pderiv 0 F * MvPolynomial.X 1 +
    MvPolynomial.pderiv 1 F * (2 * MvPolynomial.X 2)

private theorem totalDegree_deriv_le (F : MvPolynomial (Fin 3) FX) :
    (Differential.deriv F).totalDegree ≤ F.totalDegree := by
  apply Finset.sup_le; intro e he
  have hmem : e ∈ F.support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp he (by
      rw [Research6966.GenericPhysicalCentre.deriv_coeff,
        MvPolynomial.notMem_support_iff.mp hnot, map_zero])
  exact MvPolynomial.le_totalDegree hmem

private theorem totalDegree_pderiv_le (j : Fin 3) (F : MvPolynomial (Fin 3) FX) :
    (MvPolynomial.pderiv j F).totalDegree ≤ F.totalDegree - 1 := by
  apply Finset.sup_le; intro e he
  have hmem : e + Finsupp.single j 1 ∈ F.support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp he (by
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.notMem_support_iff.mp hnot, zero_mul])
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle ⊢
  fin_cases j <;> simp at hle <;> omega

private theorem totalDegree_totalDerivNoY2_le (F : MvPolynomial (Fin 3) FX) :
    (totalDerivNoY2 F).totalDegree ≤ F.totalDegree := by
  unfold totalDerivNoY2
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_deriv_le F) ?_)
    by_cases h0 : MvPolynomial.pderiv 0 F = 0
    · simp [h0]
    · have hpos : 1 ≤ F.totalDegree := by
        by_contra hlt
        have hF0 : F.totalDegree = 0 := by omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hF0
        apply h0; rw [hC, MvPolynomial.pderiv_C]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) FX).totalDegree = 1 :=
        MvPolynomial.totalDegree_X 1
      have hp := totalDegree_pderiv_le 0 F
      omega
  · by_cases h1 : MvPolynomial.pderiv 1 F = 0
    · simp [h1]
    · have hpos : 1 ≤ F.totalDegree := by
        by_contra hlt
        have hF0 : F.totalDegree = 0 := by omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hF0
        apply h1; rw [hC, MvPolynomial.pderiv_C]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (2 * MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) FX).totalDegree ≤ 1 := by
        rw [show (2 : MvPolynomial (Fin 3) FX) = MvPolynomial.C 2 from rfl]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      have hp := totalDegree_pderiv_le 1 F
      omega

private theorem deriv_aeval_jet2 (y₀ y₁ y₂ : FX)
    (h1 : Differential.deriv y₀ = y₁) (h2 : Differential.deriv y₁ = 2 * y₂)
    (F : MvPolynomial (Fin 3) FX) :
    Differential.deriv (MvPolynomial.aeval ![y₀, y₁, y₂] F) =
      MvPolynomial.aeval ![y₀, y₁, y₂] (totalDerivNoY2 F) +
      MvPolynomial.aeval ![y₀, y₁, y₂] (MvPolynomial.pderiv 2 F) * Differential.deriv y₂ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hdC : Differential.deriv (MvPolynomial.C a : MvPolynomial (Fin 3) FX) =
        MvPolynomial.C (Differential.deriv a) := by
      apply MvPolynomial.ext; intro e
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      split_ifs <;> simp
    simp [totalDerivNoY2, hdC]
  | add P Q hP hQ =>
    have ht : totalDerivNoY2 (P + Q) = totalDerivNoY2 P + totalDerivNoY2 Q := by
      unfold totalDerivNoY2; simp only [map_add]; ring
    rw [map_add, map_add, ht, map_add, map_add, map_add, hP, hQ]
    ring
  | mul_X P j hP =>
    have hdX : Differential.deriv (MvPolynomial.X j : MvPolynomial (Fin 3) FX) = 0 := by
      apply MvPolynomial.ext; intro e
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_X]
      split_ifs <;> simp
    have hdPX : Differential.deriv (P * MvPolynomial.X j) =
        Differential.deriv P * MvPolynomial.X j := by
      rw [diff_deriv_mul, hdX, mul_zero, zero_add, mul_comm]
    have ht : totalDerivNoY2 (P * MvPolynomial.X j) =
        totalDerivNoY2 P * MvPolynomial.X j +
          (if j = 0 then P * MvPolynomial.X 1
           else if j = 1 then P * (2 * MvPolynomial.X 2)
           else 0) := by
      unfold totalDerivNoY2
      rw [hdPX, (MvPolynomial.pderiv 0).leibniz, (MvPolynomial.pderiv 1).leibniz]
      simp only [smul_eq_mul, MvPolynomial.pderiv_X]
      fin_cases j <;> simp <;> ring
    have hp2 : MvPolynomial.pderiv 2 (P * MvPolynomial.X j) =
        MvPolynomial.pderiv 2 P * MvPolynomial.X j + if j = 2 then P else 0 := by
      rw [(MvPolynomial.pderiv 2).leibniz]
      simp only [smul_eq_mul, MvPolynomial.pderiv_X]
      fin_cases j <;> simp <;> ring
    rw [map_mul, fx_deriv_mul, hP, ht, hp2]
    fin_cases j <;> simp [h1, h2] <;> ring

/-- Denominator-cleared total derivative along `Q₀ = 0`:
`S₀ * F' = step2 Q₀ F` where `S₀ = ∂Q₀/∂y₂`. -/
private def step2 (Q₀ F : MvPolynomial (Fin 3) FX) : MvPolynomial (Fin 3) FX :=
  MvPolynomial.pderiv 2 Q₀ * totalDerivNoY2 F - MvPolynomial.pderiv 2 F * totalDerivNoY2 Q₀

private theorem totalDegree_step2_le {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {Q₀ F : MvPolynomial (Fin 3) FX} (hQ : Q₀.totalDegree ≤ D₀) :
    (step2 Q₀ F).totalDegree ≤ F.totalDegree + (D₀ - 1) := by
  unfold step2
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pderiv_le 2 Q₀
    have h2 := totalDegree_totalDerivNoY2_le F
    omega
  · by_cases hF2 : MvPolynomial.pderiv 2 F = 0
    · simp [hF2]
    · have hFpos : 1 ≤ F.totalDegree := by
        by_contra hlt
        have hF0 : F.totalDegree = 0 := by omega
        apply hF2; rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hF0, MvPolynomial.pderiv_C]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_pderiv_le 2 F
      have h2 := (totalDegree_totalDerivNoY2_le Q₀).trans hQ
      omega

private theorem aeval_step2 (Q₀ F : MvPolynomial (Fin 3) FX) (y₀ y₁ y₂ : FX)
    (h1 : Differential.deriv y₀ = y₁) (h2 : Differential.deriv y₁ = 2 * y₂)
    (hQ0 : MvPolynomial.aeval ![y₀, y₁, y₂] Q₀ = 0) :
    MvPolynomial.aeval ![y₀, y₁, y₂] (MvPolynomial.pderiv 2 Q₀) *
      Differential.deriv (MvPolynomial.aeval ![y₀, y₁, y₂] F) =
      MvPolynomial.aeval ![y₀, y₁, y₂] (step2 Q₀ F) := by
  have hdQ := deriv_aeval_jet2 y₀ y₁ y₂ h1 h2 Q₀
  rw [hQ0, map_zero] at hdQ
  have hdF := deriv_aeval_jet2 y₀ y₁ y₂ h1 h2 F
  rw [hdF, step2, map_sub, map_mul, map_mul]
  linear_combination MvPolynomial.aeval ![y₀, y₁, y₂] (MvPolynomial.pderiv 2 F) * (-hdQ)

/-- Cleared `k`-th derivative numerator along `Q₀ = 0`:
`S₀^(2*k) * deriv^[k] y₀ = aeval ![y₀, y₁, y₂] (jetNum Q₀ k)`. -/
private def jetNum (Q₀ : MvPolynomial (Fin 3) FX) : ℕ → MvPolynomial (Fin 3) FX
  | 0 => MvPolynomial.X 0
  | k + 1 =>
      MvPolynomial.pderiv 2 Q₀ * step2 Q₀ (jetNum Q₀ k) -
      MvPolynomial.C ((2 * k : ℕ) : FX) *
        step2 Q₀ (MvPolynomial.pderiv 2 Q₀) * jetNum Q₀ k

private theorem totalDegree_jetNum_le {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {Q₀ : MvPolynomial (Fin 3) FX} (hQ : Q₀.totalDegree ≤ D₀) (k : ℕ) :
    (jetNum Q₀ k).totalDegree ≤ 1 + k * (2 * (D₀ - 1)) := by
  induction k with
  | zero => simp [jetNum, MvPolynomial.totalDegree_X]
  | succ k ih =>
    dsimp only [jetNum]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_pderiv_le 2 Q₀
      have h1' : (MvPolynomial.pderiv 2 Q₀).totalDegree ≤ D₀ - 1 := by omega
      have h2 := totalDegree_step2_le hD₀ (F := jetNum Q₀ k) hQ
      nlinarith
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C ((2 * k : ℕ) : FX) *
          step2 Q₀ (MvPolynomial.pderiv 2 Q₀)).totalDegree ≤ 2 * (D₀ - 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        have hs := totalDegree_step2_le hD₀ (F := MvPolynomial.pderiv 2 Q₀) hQ
        have hp := totalDegree_pderiv_le 2 Q₀
        omega
      nlinarith

private theorem aeval_jetNum (Q₀ : MvPolynomial (Fin 3) FX) (y₀ y₁ y₂ : FX)
    (h1 : Differential.deriv y₀ = y₁) (h2 : Differential.deriv y₁ = 2 * y₂)
    (hQ0 : MvPolynomial.aeval ![y₀, y₁, y₂] Q₀ = 0) (k : ℕ) :
    MvPolynomial.aeval ![y₀, y₁, y₂] (MvPolynomial.pderiv 2 Q₀) ^ (2 * k) *
      Differential.deriv^[k] y₀ =
      MvPolynomial.aeval ![y₀, y₁, y₂] (jetNum Q₀ k) := by
  let p3 := ![y₀, y₁, y₂]
  let S₀ := MvPolynomial.pderiv 2 Q₀
  induction k with
  | zero => simp [jetNum]
  | succ k ih =>
    have hpow : ∀ (a : FX) (n : ℕ),
        Differential.deriv (a ^ n) = (n : FX) * a ^ (n - 1) * Differential.deriv a := by
      intro a n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, fx_deriv_mul, ihm]
        cases m with
        | zero => simp
        | succ r => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
    have hd := congrArg Differential.deriv ih
    rw [fx_deriv_mul, hpow,
      ← Function.iterate_succ_apply' Differential.deriv k y₀] at hd
    have hstepN := aeval_step2 Q₀ (jetNum Q₀ k) y₀ y₁ y₂ h1 h2 hQ0
    have hstepS := aeval_step2 Q₀ S₀ y₀ y₁ y₂ h1 h2 hQ0
    rw [jetNum, map_sub, map_mul, map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    change MvPolynomial.aeval p3 S₀ ^ (2 * (k + 1)) * Differential.deriv^[k + 1] y₀ =
      MvPolynomial.aeval p3 S₀ * MvPolynomial.aeval p3 (step2 Q₀ (jetNum Q₀ k)) -
      ((2 * k : ℕ) : FX) * MvPolynomial.aeval p3 (step2 Q₀ S₀) *
        MvPolynomial.aeval p3 (jetNum Q₀ k)
    rw [← hstepN, ← hstepS]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero,
        Nat.zero_add, Nat.mul_one] at hd ⊢
      have hd' : Differential.deriv y₀ = Differential.deriv (MvPolynomial.aeval p3 (jetNum Q₀ 0)) := by
        simp [jetNum, p3]
      rw [← hd', Function.iterate_one]
      dsimp only [p3, S₀]
      ring
    | succ r =>
      have hsub : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
      have hpow_eq : MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1) - 1) * MvPolynomial.aeval p3 S₀ =
          MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1)) := by
        rw [← pow_succ, hsub]
      have h2k2 : MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1 + 1)) =
          MvPolynomial.aeval p3 S₀ ^ 2 * MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1)) := by
        rw [← pow_add]; congr 1; omega
      change MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1)) * Differential.deriv^[r + 1 + 1] y₀ +
          Differential.deriv^[r + 1] y₀ *
            (((2 * (r + 1) : ℕ) : FX) * MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1) - 1) *
              Differential.deriv (MvPolynomial.aeval p3 S₀)) =
          Differential.deriv (MvPolynomial.aeval p3 (jetNum Q₀ (r + 1))) at hd
      change MvPolynomial.aeval p3 S₀ ^ (2 * (r + 1)) * Differential.deriv^[r + 1] y₀ =
          MvPolynomial.aeval p3 (jetNum Q₀ (r + 1)) at ih
      rw [h2k2, ← hd, ← ih, ← hpow_eq]
      ring

/-- Linear-interpolation test cut on regular solutions of the order-2 curve `Q₀ = 0`,
with total degree at most `D₀ * max 1 (2 * t)`. -/
private theorem exists_test2 {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (Q₀ : MvPolynomial (Fin 3) FX)
    (hQ : Q₀.totalDegree ≤ D₀)
    (sites : Finset I) (recv : I → K) (d t : ℕ) (short : d ≤ sites.card + t)
    (tame : t < p) (i : I) :
    ∃ cut : MvPolynomial (Fin 3) FX, cut.totalDegree ≤ D₀ * max 1 (2 * t) ∧
      ∀ S : Polynomial K, S.natDegree ≤ d →
        (∀ k ∈ sites, S.eval (node k) = recv k) →
        MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)] Q₀ = 0 →
        MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)]
          (MvPolynomial.pderiv 2 Q₀) ≠ 0 →
        (MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)] cut = 0 ↔
          S.eval (node i) = recv i) := by
  obtain ⟨c, v, interpolate⟩ := P1_7_3.interpolation_weights sites d t short recv (node i)
  let weights (j : Fin (t + 1)) : FX := v j / (j.val.factorial : FX)
  let S₀ : MvPolynomial (Fin 3) FX := MvPolynomial.pderiv 2 Q₀
  let cut : MvPolynomial (Fin 3) FX :=
    MvPolynomial.C (c - seedEmbedding (recv i)) * S₀ ^ (2 * t) +
    ∑ j : Fin (t + 1), MvPolynomial.C (weights j) * S₀ ^ (2 * (t - j.val)) * jetNum Q₀ j.val
  have hS₀_deg : S₀.totalDegree ≤ D₀ - 1 := (totalDegree_pderiv_le 2 Q₀).trans (Nat.sub_le_sub_right hQ 1)
  have hcut_deg : cut.totalDegree ≤ D₀ * max 1 (2 * t) := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 : 2 * t * S₀.totalDegree ≤ 2 * t * D₀ :=
        Nat.mul_le_mul_left _ (hS₀_deg.trans (Nat.sub_le _ _))
      have h2 : 2 * t * D₀ ≤ D₀ * max 1 (2 * t) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right 1 (2 * t))
      exact h1.trans h2
    · refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C (weights j) * S₀ ^ (2 * (t - j.val))).totalDegree ≤
          2 * (t - j.val) * (D₀ - 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hS₀_deg)
      have h2 := totalDegree_jetNum_le hD₀ hQ j.val
      have hj : j.val ≤ t := Nat.le_of_lt_succ j.isLt
      have hsum : 2 * (t - j.val) * (D₀ - 1) + (1 + j.val * (2 * (D₀ - 1))) =
          1 + 2 * t * (D₀ - 1) := by
        have hsub : (t - j.val) + j.val = t := Nat.sub_add_cancel hj
        calc 2 * (t - j.val) * (D₀ - 1) + (1 + j.val * (2 * (D₀ - 1)))
            = 1 + 2 * ((t - j.val) + j.val) * (D₀ - 1) := by ring
          _ = 1 + 2 * t * (D₀ - 1) := by rw [hsub]
      have hfin : 1 + 2 * t * (D₀ - 1) ≤ D₀ * max 1 (2 * t) := by
        cases t with
        | zero => simp [hD₀]
        | succ t' =>
          rw [max_eq_right (by omega : 1 ≤ 2 * (t' + 1))]
          have : D₀ = (D₀ - 1) + 1 := (Nat.sub_add_cancel hD₀).symm
          nlinarith
      omega
  refine ⟨cut, hcut_deg, ?_⟩
  intro S hdeg hcommon hQ0 hS0_ne
  let p3 := ![atX S, atX S.derivative, atX (hasse2 S)]
  have hident := interpolate (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hdeg)
    (fun k hk => by rw [Polynomial.eval_map_apply, hcommon k hk])
  rw [Polynomial.eval_map_apply] at hident
  have hjets (j : Fin (t + 1)) :
      weights j * Differential.deriv^[j.val] (atX S) =
        v j * (Polynomial.taylor K1_14_2_4_2.center (S.map seedEmbedding)).coeff j.val := by
    rw [jet_factor_local, show weights j = v j / (j.val.factorial : FX) from rfl, ← mul_assoc]
    rw [div_mul_cancel₀ _ (K1_14_2_4_2.factorial_ne_zero ((Nat.le_of_lt_succ j.isLt).trans_lt tame))]
  have heval_cut : MvPolynomial.aeval p3 cut =
      MvPolynomial.aeval p3 S₀ ^ (2 * t) *
        ((c - seedEmbedding (recv i)) +
          ∑ j : Fin (t + 1), weights j * Differential.deriv^[j.val] (atX S)) := by
    dsimp only [cut]
    rw [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      map_pow, map_sum, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _
      rw [map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        map_pow, ← aeval_jetNum Q₀ (atX S) (atX S.derivative) (atX (hasse2 S))
          (deriv_atX_eq S) (deriv_atX_derivative_eq S) hQ0 j.val]
      have hpow : MvPolynomial.aeval p3 S₀ ^ (2 * (t - j.val)) *
          MvPolynomial.aeval p3 S₀ ^ (2 * j.val) = MvPolynomial.aeval p3 S₀ ^ (2 * t) := by
        rw [← pow_add]; congr 1; have := Nat.le_of_lt_succ j.isLt; omega
      calc weights j * MvPolynomial.aeval p3 S₀ ^ (2 * (t - j.val)) *
            (MvPolynomial.aeval p3 S₀ ^ (2 * j.val) * Differential.deriv^[j.val] (atX S))
          = (MvPolynomial.aeval p3 S₀ ^ (2 * (t - j.val)) *
              MvPolynomial.aeval p3 S₀ ^ (2 * j.val)) *
              (weights j * Differential.deriv^[j.val] (atX S)) := by ring
        _ = MvPolynomial.aeval p3 S₀ ^ (2 * t) * (weights j * Differential.deriv^[j.val] (atX S)) := by
            rw [hpow]
  rw [heval_cut, mul_eq_zero, or_iff_right (pow_ne_zero _ hS0_ne)]
  simp_rw [hjets]
  rw [← seedEmbedding.injective.eq_iff (a := S.eval (node i)) (b := recv i), hident]
  constructor <;> intro h <;> linear_combination h

/-- Scaled version of `MarkedAdaptive.supplies_from_nodes`: if each cut has degree
at most `M * max 1 (2 * t)`, the adaptive incidence price is `M * price n d agreement`. -/
private theorem supplies_from_nodes_scaled {F σ : Type*} [Field F] {d agreement M : ℕ}
    (dp : 0 < d) (gap : d < agreement)
    (W : Finset (σ → F)) (words : (σ → F) → Polynomial K) (received : I → K)
    (distinct : Set.InjOn words (W : Set _)) (degree : ∀ x ∈ W, (words x).natDegree ≤ d)
    (enough : ∀ x ∈ W, agreement ≤
      (Finset.univ.filter (fun i => (words x).eval (node i) = received i)).card)
    (make : ∀ (sites : Finset I) (t : ℕ), d ≤ sites.card + t → t ≤ d → ∀ i : I,
      ∃ cut : MvPolynomial σ F, cut.totalDegree ≤ M * max 1 (2 * t) ∧
        ∀ x ∈ W, (∀ k ∈ sites, (words x).eval (node k) = received k) →
        (MvPolynomial.aeval x cut = 0 ↔ (words x).eval (node i) = received i)) :
    AdaptiveIncidence.Tests (ι := I) W ((M : ℚ) * MarkedAdaptive.price (Fintype.card I) d agreement) := by
  classical
  intro T sub large
  let sites : Finset I := Finset.univ.filter (fun i => ∀ x ∈ T, (words x).eval (node i) = received i)
  have common {x} (hx : x ∈ T) (i) (hi : i ∈ sites) : (words x).eval (node i) = received i :=
    (Finset.mem_filter.mp hi).2 x hx
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp large
  have diff : words x ≠ words y := fun eq => ne (distinct (sub hx) (sub hy) eq)
  have ld : sites.card ≤ d :=
    KnownGraphShortening.common_card_le sites ProximityPrize.Benchmark.IRSProfile.domain.injective diff
      (fun i hi => (common hx i hi).trans (common hy i hi).symm) (degree y (sub hy)) (degree x (sub hx))
  let t := d - sites.card
  have short : d ≤ sites.card + t := by dsimp [t]; omega
  choose cut bound detect using fun i => make sites t short (Nat.sub_le ..) i
  have actual {x} (hx : x ∈ T) (i : I) :
      MvPolynomial.aeval x (cut i) = 0 ↔ (words x).eval (node i) = received i :=
    detect i x (sub hx) (common hx)
  refine ⟨sitesᶜ, agreement - sites.card, M * max 1 (2 * t), cut, by omega, ?_, ?_, ?_⟩
  · rw [Finset.card_compl]
    have hrat := MarkedAdaptive.ratio (n := Fintype.card I) dp gap ld
    have hMnn : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
    have hmul := mul_le_mul_of_nonneg_left hrat hMnn
    calc ((Fintype.card I - sites.card : ℕ) : ℚ) * ((M * max 1 (2 * t) : ℕ) : ℚ)
        = (M : ℚ) * (((Fintype.card I - sites.card : ℕ) : ℚ) * ((max 1 (2 * t) : ℕ) : ℚ)) := by
            push_cast; ring
      _ ≤ (M : ℚ) * (MarkedAdaptive.price (Fintype.card I) d agreement * ((agreement - sites.card : ℕ) : ℚ)) :=
            hmul
      _ = ((M : ℚ) * MarkedAdaptive.price (Fintype.card I) d agreement) * ((agreement - sites.card : ℕ) : ℚ) := by
            ring
  · intro i hi
    have no := Finset.mem_compl.mp hi
    have ex : ∃ x ∈ T, (words x).eval (node i) ≠ received i := by
      by_contra! same
      exact no (Finset.mem_filter.mpr ⟨Finset.mem_univ i, same⟩)
    obtain ⟨x, hx, miss⟩ := ex
    exact ⟨bound i, x, hx, fun zero => miss ((actual hx i).mp zero)⟩
  · intro x hx
    let hits : Finset I := Finset.univ.filter (fun i => (words x).eval (node i) = received i)
    have required : agreement ≤ hits.card := enough x (sub hx)
    have h : hits.card ≤ (hits \ sites).card + sites.card := Finset.card_le_card_sdiff_add_card
    have left : agreement - sites.card ≤ (hits \ sites).card := Nat.sub_le_of_le_add (required.trans h)
    apply left.trans
    apply Finset.card_le_card
    intro i hi
    obtain ⟨yes, no⟩ := Finset.mem_sdiff.mp hi
    apply (@Finset.mem_filter I (fun j => MvPolynomial.aeval x (cut j) = 0)
      (fun _ => Classical.propDecidable _) sitesᶜ i).mpr
    exact ⟨Finset.mem_compl.mpr no, (actual hx i).mpr (Finset.mem_filter.mp yes).2⟩

/-- Point-count bound on regular marks lying on a `z`-independent order-2 hypersurface
`Q₀(y₀, y₁, y₂) = 0` of total degree `≤ D₀`: `(T_reg.card : ℚ) ≤ D₀^3 * R^2`. -/
private theorem regular_curve_card_le {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2669)
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (Q₀ : MvPolynomial (Fin 3) FX)
    (hQ_ne : Q₀ ≠ 0) (hQ_tot : Q₀.totalDegree ≤ D₀)
    (hQ_on : ∀ γ ∈ T, MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
      atX (hasse2 (F.scalar γ))] Q₀ = 0)
    (hS_ne : ∀ γ ∈ T, MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
      atX (hasse2 (F.scalar γ))] (MvPolynomial.pderiv 2 Q₀) ≠ 0) :
    (T.card : ℚ) ≤ ((D₀ ^ 3 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := by
  classical
  let encode (γ : K) : Fin 3 → FX :=
    ![atX (F.scalar γ), atX (F.scalar γ).derivative, atX (hasse2 (F.scalar γ))]
  have hinj : Set.InjOn encode (T : Set K) := by
    intro γ₁ h₁ γ₂ h₂ heq
    have h0 : atX (F.scalar γ₁) = atX (F.scalar γ₂) := congrFun heq 0
    exact F.distinct (sub h₁) (sub h₂) (K1_14_3.scalar_atX_injective h0)
  let W : Finset (Fin 3 → FX) := T.image encode
  have hcard : W.card = T.card := Finset.card_image_of_injOn hinj
  let back (x : Fin 3 → FX) : K := if h : x ∈ W then Classical.choose (Finset.mem_image.mp h) else 0
  have hrec (x : Fin 3 → FX) (hx : x ∈ W) : back x ∈ T ∧ encode (back x) = x := by
    simp only [back, hx, ↓reduceDIte]; exact Classical.choose_spec (Finset.mem_image.mp hx)
  let words (x : Fin 3 → FX) : Polynomial K := F.scalar (back x)
  have hdeg_mark (γ : K) (hγ : γ ∈ T) : (F.scalar γ).natDegree ≤ 133740 := by
    rcases (F.mark γ (sub hγ)).scalar_degree with h0 | hle
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      cases hm : M.overhead with
      | ofNat n =>
        rw [hm] at hhi hle; simp at hhi
        change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + (n : ℤ) at hle
        omega
      | negSucc n => rw [hm] at hle; omega
  have htests : AdaptiveIncidence.Tests (ι := I) W
      ((D₀ : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506) := by
    refine supplies_from_nodes_scaled (by omega : 0 < 133740) (by omega : 133740 < 179506)
      W words M.word ?_ ?_ ?_ ?_
    · intro x hx y hy heq
      have hEq : back x = back y := F.distinct (sub (hrec x hx).1) (sub (hrec y hy).1) heq
      exact (hrec x hx).2.symm.trans ((congrArg encode hEq).trans (hrec y hy).2)
    · intro x hx; exact hdeg_mark (back x) (hrec x hx).1
    · intro x hx
      have hmark := F.mark (back x) (sub (hrec x hx).1)
      refine hmark.bad.agreement.trans (Finset.card_le_card fun i hi => ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmark.scalar_hits i hi⟩
    · intro sites t hshort ht i
      have htame : t < p := by
        have : 133740 < p := by decide
        omega
      obtain ⟨cut, hcut_deg, hdetect⟩ := exists_test2 hD₀ Q₀ hQ_tot sites M.word 133740 t hshort htame i
      refine ⟨cut, hcut_deg, fun x hx hcommon => ?_⟩
      have hxrec := hrec x hx
      have h1 := hdetect (F.scalar (back x)) (hdeg_mark _ hxrec.1) hcommon
        (hQ_on _ hxrec.1) (hS_ne _ hxrec.1)
      change MvPolynomial.aeval (encode (back x)) cut = 0 ↔ (words x).eval (node i) = M.word i at h1
      rwa [hxrec.2] at h1
  have hprice_ge1 : (1 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
    norm_num
  have hR_ge1 : (1 : ℚ) ≤ (D₀ : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    have hD1 : (1 : ℚ) ≤ (D₀ : ℚ) := by exact_mod_cast hD₀
    nlinarith
  have haff : MvPolynomial.affineDegree
      ((Ideal.span {Q₀}).comap (AlgHom.id FX (MvPolynomial (Fin 3) FX))) ≤ (D₀ : ℚ) := by
    have hcomap : (Ideal.span {Q₀}).comap (AlgHom.id FX (MvPolynomial (Fin 3) FX)) = Ideal.span {Q₀} := by
      ext f; simp
    rw [hcomap, MvPolynomial.affineDegree_span_singleton hQ_ne]
    exact_mod_cast hQ_tot
  have hhyp := EmbeddedCount.hypersurface (AlgHom.id FX (MvPolynomial (Fin 3) FX))
    Function.surjective_id Q₀ hQ_ne (d := 2) (by simp) haff hR_ge1 W htests (by
      intro x hx f hf
      have hf' : f ∈ Ideal.span {Q₀} := hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf'
      rw [map_mul, ← (hrec x hx).2, hQ_on _ (hrec x hx).1, zero_mul])
  rw [hcard] at hhyp
  refine hhyp.trans ?_
  push_cast
  ring_nf
  exact le_rfl

/-! ### 2. Phantom-Constant 1-Seed Reduction over `AlgebraicClosure FX` -/

private abbrev Kbar := AlgebraicClosure FX

private def fxRingDeriv : RingDeriv FX where
  toFun := Differential.deriv
  map_add' := map_add _
  map_mul' := fx_deriv_mul

private theorem polyCoeffDeriv_eq1ToR3 (c : ℕ) (P : K1_14.Equation) (S : Polynomial K) :
    let evP3 : MvPolynomial (Fin 3) FX →+* FX :=
      (MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)]).toRingHom
    polyCoeffDeriv fxRingDeriv ((eq1ToR3 (specEqn c P)).map evP3) =
      (eq1ToR3 (specEqn c (eqDX P))).map evP3 +
      (eq1ToR3 (specEqn c (eqDY0 P))).map evP3 * Polynomial.C (atX S.derivative) := by
  intro evP3
  have hterm (k : ℕ) (m : Fin 2 →₀ ℕ) (a : FX) :
      (eq1ToR3 (specEqn c (Polynomial.monomial k (MvPolynomial.monomial m a)))).map evP3 =
        Polynomial.monomial (m 0) (a * (c : FX) ^ m 1 * (atX S) ^ k) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
    simp only [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow]
    have hC : (eq1ToR3 (specEqn c (Polynomial.C (MvPolynomial.C a)))).map evP3 = Polynomial.C a := by
      simp [specEqn, specSeed, eq1ToR3, evP3, Polynomial.coe_eval₂RingHom]
    have hZ0 : (eq1ToR3 (specEqn c (Polynomial.C (MvPolynomial.X 0)))).map evP3 = Polynomial.X := by
      simp [specEqn, specSeed, eq1ToR3, evP3, Polynomial.coe_eval₂RingHom]
    have hZ1 : (eq1ToR3 (specEqn c (Polynomial.C (MvPolynomial.X 1)))).map evP3 =
        Polynomial.C (c : FX) := by
      simp [specEqn, specSeed, eq1ToR3, evP3, Polynomial.coe_eval₂RingHom]
    have hX : (eq1ToR3 (specEqn c Polynomial.X)).map evP3 = Polynomial.C (atX S) := by
      simp [specEqn, specSeed, eq1ToR3, evP3, Polynomial.coe_eval₂RingHom]
    simp only [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow, hC, hZ0, hZ1, hX]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow]
    ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, (eqDX).map_add, (eqDY0).map_add,
      (polyCoeffDeriv fxRingDeriv).map_add, hp, hq]
    ring
  | monomial k s' =>
    induction s' using MvPolynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ =>
      rw [map_add (Polynomial.monomial k)]
      simp only [map_add, Polynomial.map_add, (eqDX).map_add, (eqDY0).map_add,
        (polyCoeffDeriv fxRingDeriv).map_add, hs₁, hs₂]
      ring
    | monomial m a =>
      have hdx_mon : eqDX (Polynomial.monomial k (MvPolynomial.monomial m a)) =
          Polynomial.monomial k (MvPolynomial.monomial m (Differential.deriv a)) := by
        apply Polynomial.ext; intro n
        rw [eqDX_coeff]
        by_cases hnk : n = k
        · subst hnk
          rw [Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same]
          apply MvPolynomial.ext; intro u
          rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial]
          split_ifs <;> simp
        · rw [Polynomial.coeff_monomial_of_ne _ hnk,
            Polynomial.coeff_monomial_of_ne _ hnk, map_zero]
      have hdy_mon : eqDY0 (Polynomial.monomial k (MvPolynomial.monomial m a)) =
          match k with
          | 0 => 0
          | j + 1 => Polynomial.monomial j (MvPolynomial.monomial m (((j + 1 : ℕ) : FX) * a)) := by
        rw [eqDY0_apply, Polynomial.derivative_monomial]
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.cast_add, Nat.cast_one]
          congr 1
          rw [show ((j : K1_14.Seeds) + 1) = MvPolynomial.C (((j + 1 : ℕ) : FX)) from by
            push_cast; simp, mul_comm, MvPolynomial.C_mul_monomial]
          push_cast; rfl
      rw [hterm k m a, hdx_mon, hterm k m (Differential.deriv a)]
      have hdc : fxRingDeriv ((c : FX) ^ m 1) = 0 := by
        rw [fxRingDeriv.map_pow]
        have h0 : fxRingDeriv (c : FX) = 0 := by
          change Differential.deriv ((c : ℕ) : FX) = 0; simp
        rw [h0, mul_zero]
      have hdS : fxRingDeriv ((atX S) ^ k) =
          match k with
          | 0 => 0
          | j + 1 => (((j + 1 : ℕ) : FX)) * (atX S) ^ j * atX S.derivative := by
        cases k with
        | zero => exact fxRingDeriv.map_one
        | succ j =>
          rw [fxRingDeriv.map_pow, Nat.add_sub_cancel]
          change (((j + 1 : ℕ) : FX)) * (atX S) ^ j * Differential.deriv (atX S) = _
          rw [deriv_atX_eq]
      apply Polynomial.ext; intro r
      rw [polyCoeffDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      by_cases hrm : r = m 0
      · subst hrm
        rw [Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same,
          fxRingDeriv.leibniz, fxRingDeriv.leibniz, hdc, mul_zero, zero_add, hdS, hdy_mon]
        cases k with
        | zero =>
          simp only [pow_zero, mul_zero, zero_add, one_mul, mul_one, map_zero, Polynomial.map_zero,
            Polynomial.coeff_zero, zero_mul, add_zero]
          change (c : FX) ^ m 1 * Differential.deriv a = Differential.deriv a * (c : FX) ^ m 1
          ring
        | succ j =>
          dsimp only
          rw [hterm j m (((j + 1 : ℕ) : FX) * a), Polynomial.coeff_monomial_same]
          change a * (c : FX) ^ m 1 * (((j + 1 : ℕ) : FX) * atX S ^ j * atX S.derivative) +
            atX S ^ (j + 1) * ((c : FX) ^ m 1 * Differential.deriv a) = _
          ring
      · rw [Polynomial.coeff_monomial_of_ne _ hrm, fxRingDeriv.map_zero,
          Polynomial.coeff_monomial_of_ne _ hrm, zero_add, hdy_mon]
        cases k with
        | zero => simp
        | succ j =>
          rw [hterm j m (((j + 1 : ℕ) : FX) * a),
            Polynomial.coeff_monomial_of_ne _ hrm, zero_mul]

private theorem polyCoeffDeriv_gSpec (c : ℕ) (G : Jet) (S : Polynomial K) :
    let evP3 : MvPolynomial (Fin 3) FX →+* FX :=
      (MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)]).toRingHom
    polyCoeffDeriv fxRingDeriv ((gSpec c G).map evP3) =
      (gSpecDeriv c G).map evP3 := by
  intro evP3
  dsimp only [gSpec, gSpecDeriv]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  have hX1 : evP3 (MvPolynomial.X 1) = atX S.derivative := by simp [evP3]
  have hX1sq : evP3 (MvPolynomial.X 1 ^ 2) = atX S.derivative ^ 2 := by simp [evP3]
  have hX2 : evP3 (MvPolynomial.X 2) = atX (hasse2 S) := by simp [evP3]
  have h2 : evP3 (2 : MvPolynomial (Fin 3) FX) = 2 := map_ofNat _ 2
  rw [hX1, hX1sq, hX2, h2]
  rw [(polyCoeffDeriv fxRingDeriv).map_add, (polyCoeffDeriv fxRingDeriv).leibniz,
    polyCoeffDeriv_C, polyCoeffDeriv_eq1ToR3, polyCoeffDeriv_eq1ToR3]
  have hd1 : fxRingDeriv (atX S.derivative) = 2 * atX (hasse2 S) := deriv_atX_derivative_eq S
  rw [hd1]
  have hadd : (eq1ToR3 (specEqn c (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)))).map evP3 =
      (eq1ToR3 (specEqn c (eqDX (G.coeff 1)))).map evP3 +
      (eq1ToR3 (specEqn c (eqDY0 (G.coeff 0)))).map evP3 := by
    simp only [map_add, Polynomial.map_add]
  rw [hadd, map_mul, Polynomial.C_ofNat, Polynomial.C_pow]
  ring

private theorem minpoly_deriv_zero_of_dvd_deriv (f : Polynomial FX) (u : Kbar)
    (hf0 : Polynomial.aeval u f = 0)
    (hfd0 : Polynomial.aeval u (polyCoeffDeriv fxRingDeriv f) = 0)
    (hsep : Polynomial.aeval u f.derivative ≠ 0) :
    polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0 := by
  let μ := minpoly FX u
  have hμ_dvd : μ ∣ f := minpoly.dvd FX u hf0
  obtain ⟨q, hq⟩ := hμ_dvd
  have hμ_u : Polynomial.aeval u μ = 0 := minpoly.aeval FX u
  have hq_ne : Polynomial.aeval u q ≠ 0 := by
    intro hq0
    apply hsep
    rw [hq, Polynomial.derivative_mul, map_add, map_mul, map_mul, hμ_u, hq0, mul_zero, zero_mul, add_zero]
  have hμd_u : Polynomial.aeval u (polyCoeffDeriv fxRingDeriv μ) = 0 := by
    have h := congrArg (Polynomial.aeval u) (congrArg (polyCoeffDeriv fxRingDeriv) hq)
    rw [hfd0, (polyCoeffDeriv fxRingDeriv).leibniz, map_add, map_mul, map_mul, hμ_u,
      zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hq_ne
  have hμ_dvd_d : μ ∣ polyCoeffDeriv fxRingDeriv μ := minpoly.dvd FX u hμd_u
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd hμ_dvd_d hne
  have hlt : (polyCoeffDeriv fxRingDeriv μ).natDegree < μ.natDegree := by
    have hμ_monic : μ.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := FX) u).isIntegral
    have hμ_pos : 0 < μ.natDegree := by
      have hne_c : ¬ μ.natDegree = 0 := by
        intro h0
        have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hlc : μ.leadingCoeff = 1 := hμ_monic.leadingCoeff
        rw [hC, Polynomial.leadingCoeff_C] at hlc
        have h1 : μ = 1 := by rw [hC, hlc, map_one]
        rw [h1, map_one] at hμ_u; exact one_ne_zero hμ_u
      omega
    apply (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro n hn
    rw [polyCoeffDeriv_coeff]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [← Polynomial.leadingCoeff, hμ_monic.leadingCoeff]; exact fxRingDeriv.map_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; exact fxRingDeriv.map_zero
  omega

/-- Evaluate `Eqn (Fin 1) FX` inside `Kbar = AlgebraicClosure FX` at `(u, atX S)`. -/
private def evalKbar (u : Kbar) (S : Polynomial K) :
    Eqn (Fin 1) FX →+* Kbar :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (algebraMap FX Kbar) ![u])
    (algebraMap FX Kbar (atX S))

private theorem evalKbar_eq1ToR3 (c : ℕ) (P : K1_14.Equation) (u : Kbar) (S : Polynomial K) :
    Polynomial.aeval u ((eq1ToR3 (specEqn c P)).map
      (MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)]).toRingHom) =
      evalKbar u S (specEqn c P) := by
  have hcomp :
      ((Polynomial.aeval u).toRingHom.comp
        ((Polynomial.mapRingHom (MvPolynomial.aeval ![atX S, atX S.derivative, atX (hasse2 S)]).toRingHom).comp
          eq1ToR3)) = evalKbar u S := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro a; simp [eq1ToR3, evalKbar, Polynomial.coe_eval₂RingHom]
      · intro j; fin_cases j; simp [eq1ToR3, evalKbar, Polynomial.coe_eval₂RingHom]
    · simp [eq1ToR3, evalKbar, Polynomial.coe_eval₂RingHom]
  exact RingHom.congr_fun hcomp (specEqn c P)

/-- Build a `Differential R` instance on any commutative ring `R` using `Ring.toIntAlgebra R`
(avoiding `Ideal.instAlgebraQuotient ℤ` diamonds on quotient fields). -/
@[instance_reducible]
private def mkDifferential {R : Type*} [CommRing R] (f : R → R)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) : Differential R :=
  let hm : AddMonoidHom R R :=
    { toFun := f
      map_zero' := by
        have h0 := hadd 0 0
        rw [add_zero] at h0
        exact add_left_cancel (h0.symm.trans (add_zero _).symm)
      map_add' := hadd }
  ⟨{ toFun := f
     map_add' := hadd
     map_smul' := fun n a => hm.map_zsmul n a
     map_one_eq_zero' := by
       have h1 := hleib 1 1
       rw [one_mul, one_mul] at h1
       exact add_left_cancel (h1.symm.trans (add_zero _).symm)
     leibniz' := hleib }⟩

/-- Opaque alias for the quotient field `FX[T]/(μ)`, avoiding the `Ideal.instAlgebraQuotient ℤ`
diamond against `Ring.toIntAlgebra` in `Differential`. -/
private def StemField (μ : Polynomial FX) : Type := Polynomial FX ⧸ Ideal.span {μ}

private instance instFieldStemField (μ : Polynomial FX) [h : (Ideal.span {μ}).IsMaximal] :
    Field (StemField μ) := Ideal.Quotient.field (Ideal.span {μ})

private theorem weightedRow_eval_in_Kbar (A B : Eqn (Fin 1) FX) (u : Kbar) (S : Polynomial K)
    (hμd : polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0)
    (hlaw : evalKbar u S A * algebraMap FX Kbar (atX S.derivative) = evalKbar u S B)
    (t : ℕ) (c0 : FX) (w : Fin (t + 1) → FX) :
    evalKbar u S (Research6966.NonlinearMarkRows.weightedRow A B t c0 w) =
      evalKbar u S A ^ (2 * t - 1) *
        algebraMap FX Kbar (c0 + ∑ j : Fin (t + 1), w j * Differential.deriv^[j.val] (atX S)) := by
  classical
  let μ := minpoly FX u
  have hμ_int : IsIntegral FX u := (Algebra.IsAlgebraic.isAlgebraic (R := FX) u).isIntegral
  have hμ_irr : Irreducible μ := minpoly.irreducible hμ_int
  let Iμ : Ideal (Polynomial FX) := Ideal.span {μ}
  haveI : (Ideal.span {μ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hμ_irr
  haveI : Iμ.IsMaximal := inferInstance
  let eE : (Polynomial FX ⧸ Iμ) ≃+* StemField μ := RingEquiv.refl _
  let mkE : Polynomial FX →+* StemField μ := eE.toRingHom.comp (Ideal.Quotient.mk Iμ)
  have hresp : ∀ p₁ p₂ : Polynomial FX, p₁ - p₂ ∈ Iμ →
      mkE (polyCoeffDeriv fxRingDeriv p₁) = mkE (polyCoeffDeriv fxRingDeriv p₂) := by
    intro p₁ p₂ hmem
    change eE (Ideal.Quotient.mk Iμ (polyCoeffDeriv fxRingDeriv p₁)) =
      eE (Ideal.Quotient.mk Iμ (polyCoeffDeriv fxRingDeriv p₂))
    congr 1
    rw [Ideal.Quotient.eq]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    rw [← (polyCoeffDeriv fxRingDeriv).map_sub, hr, (polyCoeffDeriv fxRingDeriv).leibniz,
      hμd, mul_zero, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  let dEFun : StemField μ → StemField μ := fun x =>
    Quotient.lift (fun p => mkE (polyCoeffDeriv fxRingDeriv p)) (fun p₁ p₂ h =>
      hresp p₁ p₂ (by
        have : Ideal.Quotient.mk Iμ p₁ = Ideal.Quotient.mk Iμ p₂ := Quotient.sound h
        exact Ideal.Quotient.eq.mp this)) (eE.symm x)
  have hdE_mk (p : Polynomial FX) : dEFun (mkE p) = mkE (polyCoeffDeriv fxRingDeriv p) := rfl
  letI : Differential (StemField μ) := mkDifferential dEFun
    (fun x y => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eE.symm x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (eE.symm y)
      have hx : x = mkE a := by
        change x = eE (Ideal.Quotient.mk Iμ a); rw [ha, eE.apply_symm_apply]
      have hy : y = mkE b := by
        change y = eE (Ideal.Quotient.mk Iμ b); rw [hb, eE.apply_symm_apply]
      rw [hx, hy, ← map_add, hdE_mk, hdE_mk, hdE_mk, (polyCoeffDeriv fxRingDeriv).map_add, map_add])
    (fun x y => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eE.symm x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (eE.symm y)
      have hx : x = mkE a := by
        change x = eE (Ideal.Quotient.mk Iμ a); rw [ha, eE.apply_symm_apply]
      have hy : y = mkE b := by
        change y = eE (Ideal.Quotient.mk Iμ b); rw [hb, eE.apply_symm_apply]
      rw [hx, hy, ← map_mul, hdE_mk, hdE_mk, hdE_mk, (polyCoeffDeriv fxRingDeriv).leibniz,
        map_add, map_mul, map_mul])
  let algE : FX →+* StemField μ := mkE.comp Polynomial.C
  let xE : StemField μ := mkE Polynomial.X
  have hd_xE : Differential.deriv xE = 0 := by
    change dEFun (mkE Polynomial.X) = 0
    rw [hdE_mk, polyCoeffDeriv_X, map_zero]
  have hd_algE (a : FX) : Differential.deriv (algE a) = algE (Differential.deriv a) := by
    change dEFun (mkE (Polynomial.C a)) = mkE (Polynomial.C (Differential.deriv a))
    rw [hdE_mk, polyCoeffDeriv_C]; rfl
  have hd_algE_iter (k : ℕ) (a : FX) :
      Differential.deriv^[k] (algE a) = algE (Differential.deriv^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hd_algE]
  let emb0 : (Polynomial FX ⧸ Iμ) →+* Kbar :=
    Ideal.Quotient.lift Iμ (Polynomial.aeval u).toRingHom (fun p hp => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp [μ, minpoly.aeval FX u])
  let emb : StemField μ →+* Kbar := emb0.comp eE.symm.toRingHom
  have hemb_inj : Function.Injective emb := emb.injective
  have hemb_alg (a : FX) : emb (algE a) = algebraMap FX Kbar a := by
    have h1 : eE.symm (eE (Ideal.Quotient.mk Iμ (Polynomial.C a))) =
        Ideal.Quotient.mk Iμ (Polynomial.C a) := eE.symm_apply_apply _
    change emb0 (eE.symm (eE (Ideal.Quotient.mk Iμ (Polynomial.C a)))) = _
    rw [h1]; simp [emb0]
  have hemb_x : emb xE = u := by
    have h1 : eE.symm (eE (Ideal.Quotient.mk Iμ Polynomial.X)) =
        Ideal.Quotient.mk Iμ Polynomial.X := eE.symm_apply_apply _
    change emb0 (eE.symm (eE (Ideal.Quotient.mk Iμ Polynomial.X))) = _
    rw [h1]; simp [emb0]
  let seedToE : MvPolynomial (Fin 1) FX →+* StemField μ := MvPolynomial.eval₂Hom algE ![xE]
  let evalE : Eqn (Fin 1) FX →+* StemField μ := Polynomial.eval₂RingHom seedToE (algE (atX S))
  have hemb_eval (P : Eqn (Fin 1) FX) : emb (evalE P) = evalKbar u S P := by
    have hcomp : emb.comp evalE = evalKbar u S := by
      apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext
        · intro a; simp [evalE, seedToE, evalKbar, hemb_alg, Polynomial.coe_eval₂RingHom]
        · intro j; fin_cases j; simp [evalE, seedToE, evalKbar, hemb_x, Polynomial.coe_eval₂RingHom]
      · simp [evalE, evalKbar, hemb_alg, Polynomial.coe_eval₂RingHom]
    exact RingHom.congr_fun hcomp P
  have hlawE : evalE A * Differential.deriv (algE (atX S)) = evalE B := by
    apply hemb_inj
    rw [map_mul, hemb_eval, hemb_eval, hd_algE, deriv_atX_eq, hemb_alg]
    exact hlaw
  letI : Algebra (MvPolynomial (Fin 1) FX) (StemField μ) := seedToE.toAlgebra
  have hdiff_seed : ∀ c : MvPolynomial (Fin 1) FX,
      Differential.deriv (seedToE c) = seedToE (Differential.deriv c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a =>
      have hdC : Differential.deriv (MvPolynomial.C a : MvPolynomial (Fin 1) FX) =
          MvPolynomial.C (Differential.deriv a) := by
        apply MvPolynomial.ext; intro e
        rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
        split_ifs <;> simp
      rw [hdC]; simp [seedToE, hd_algE]
    | add p q hp hq =>
      rw [map_add,
        show Differential.deriv (seedToE p + seedToE q) =
          Differential.deriv (seedToE p) + Differential.deriv (seedToE q) from
          (Differential.deriv (R := StemField μ)).map_add' (seedToE p) (seedToE q),
        show Differential.deriv (p + q) = Differential.deriv p + Differential.deriv q from
          (Differential.deriv (R := MvPolynomial (Fin 1) FX)).map_add' p q,
        map_add, hp, hq]
    | mul_X p j hp =>
      have h0 : j = 0 := Subsingleton.elim j 0
      subst h0
      have hdX : Differential.deriv (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) FX) = 0 := by
        apply MvPolynomial.ext; intro e
        rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_X]
        split_ifs <;> simp
      rw [map_mul, diff_deriv_mul, diff_deriv_mul, hdX, map_add, map_mul, map_mul, map_zero,
        mul_zero, zero_add]
      have hx : seedToE (MvPolynomial.X 0) = xE := by simp [seedToE]
      rw [hx, hd_xE, mul_zero, zero_add, hp, mul_comm]
  letI : DifferentialAlgebra (MvPolynomial (Fin 1) FX) (StemField μ) := ⟨hdiff_seed⟩
  have hcoeffRow_E (j : ℕ) (hj : j ≤ t) :
      evalE (Research6966.NonlinearMarkRows.coeffRow A B t j) =
        evalE A ^ (2 * t - 1) * Differential.deriv^[j] (algE (atX S)) := by
    cases j with
    | zero =>
      rw [Research6966.NonlinearMarkRows.coeffRow, map_mul, map_pow]
      have hX : evalE Polynomial.X = algE (atX S) := by simp [evalE]
      rw [hX, Function.iterate_zero_apply, mul_comm]
    | succ j =>
      have hclr := Research6966.QuadraticWeight.cleared (R := MvPolynomial (Fin 1) FX) (S := StemField μ)
        A B (algE (atX S)) hlawE j
      change evalE A ^ (2 * j + 1) * Differential.deriv^[j + 1] (algE (atX S)) =
        evalE (Research6966.QuadraticWeight.numerator A B j) at hclr
      rw [Research6966.NonlinearMarkRows.coeffRow, map_mul, map_pow, ← hclr]
      have hadd : 2 * j + 1 + (2 * t - 1 - (2 * j + 1)) = 2 * t - 1 := by omega
      rw [mul_right_comm, ← pow_add, hadd]
  have hrowE : evalE (Research6966.NonlinearMarkRows.weightedRow A B t c0 w) =
      evalE A ^ (2 * t - 1) *
        algE (c0 + ∑ j : Fin (t + 1), w j * Differential.deriv^[j.val] (atX S)) := by
    rw [Research6966.NonlinearMarkRows.weightedRow, map_add, map_sum, map_mul, map_pow]
    have hsc (v : FX) : evalE (Polynomial.C (MvPolynomial.C v)) = algE v := by
      simp [evalE, seedToE]
    rw [hsc, map_add, map_sum, mul_add]
    congr 1
    · exact mul_comm _ _
    · rw [show evalE A ^ (2 * t - 1) * ∑ j : Fin (t + 1),
          algE (w j * Differential.deriv^[j.val] (atX S)) =
          ∑ j : Fin (t + 1), evalE A ^ (2 * t - 1) *
            algE (w j * Differential.deriv^[j.val] (atX S)) from Finset.mul_sum _ _ _]
      apply Finset.sum_congr rfl; intro j _
      rw [map_mul, hsc, hcoeffRow_E j.val (Nat.le_of_lt_succ j.isLt), map_mul, hd_algE_iter]
      ring
  have hres := congrArg emb hrowE
  rw [hemb_eval, map_mul, map_pow, hemb_eval, hemb_alg] at hres
  exact hres

private theorem phantom_oneSeed_card_le {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2669)
    {degR s : ℕ} (hr1 : 1 ≤ degR) (hs1 : 1 ≤ s) (A B : Eqn (Fin 1) FX)
    (hA_deg : A.natDegree ≤ degR) (hB_deg : B.natDegree ≤ degR + 1)
    (hA_z : Research6966.NonlinearMarkDegrees.cap (fun _ => 1) s A)
    (hB_z : Research6966.NonlinearMarkDegrees.cap (fun _ => 1) s B)
    (hphantom : ∀ γ ∈ T, ∃ u : Kbar,
      polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0 ∧
      evalKbar u (F.scalar γ) A * algebraMap FX Kbar (atX (F.scalar γ).derivative) =
        evalKbar u (F.scalar γ) B ∧
      evalKbar u (F.scalar γ) A ≠ 0) :
    (T.card : ℚ) ≤ ((2 * degR * s : ℕ) : ℚ) *
      MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := by
  classical
  let σ := MvPolynomial.bidegreeExponents (Fin 1) degR s
  let pickU (γ : K) : Kbar := if h : γ ∈ T then Classical.choose (hphantom γ h) else 0
  have hpickU (γ : K) (hγ : γ ∈ T) :
      polyCoeffDeriv fxRingDeriv (minpoly FX (pickU γ)) = 0 ∧
      evalKbar (pickU γ) (F.scalar γ) A * algebraMap FX Kbar (atX (F.scalar γ).derivative) =
        evalKbar (pickU γ) (F.scalar γ) B ∧
      evalKbar (pickU γ) (F.scalar γ) A ≠ 0 := by
    simp only [pickU, hγ, ↓reduceDIte]; exact Classical.choose_spec (hphantom γ hγ)
  let pt (γ : K) : Option (Fin 1) → Kbar := fun i =>
    i.elim (algebraMap FX Kbar (atX (F.scalar γ))) ![pickU γ]
  let encode (γ : K) : σ → Kbar := MvPolynomial.monomialPoint σ (pt γ)
  have hinj : Set.InjOn encode (T : Set K) := by
    intro γ₁ h₁ γ₂ h₂ heq
    let e0 : σ := ⟨Finsupp.single none 1,
      MvPolynomial.single_mem_bidegreeExponents (by omega : 0 < degR) (by omega : 0 < s) none⟩
    have h0 := congrFun heq e0
    dsimp only [encode, MvPolynomial.monomialPoint, e0, pt] at h0
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      pow_one, pow_one, Option.elim_none, Option.elim_none] at h0
    exact F.distinct (sub h₁) (sub h₂)
      (K1_14_3.scalar_atX_injective ((algebraMap FX Kbar).injective h0))
  let W : Finset (σ → Kbar) := T.image encode
  have hcard : W.card = T.card := Finset.card_image_of_injOn hinj
  let back (x : σ → Kbar) : K := if h : x ∈ W then Classical.choose (Finset.mem_image.mp h) else 0
  have hrec (x : σ → Kbar) (hx : x ∈ W) : back x ∈ T ∧ encode (back x) = x := by
    simp only [back, hx, ↓reduceDIte]; exact Classical.choose_spec (Finset.mem_image.mp hx)
  let words (x : σ → Kbar) : Polynomial K := F.scalar (back x)
  have hdeg_mark (γ : K) (hγ : γ ∈ T) : (F.scalar γ).natDegree ≤ 133740 := by
    rcases (F.mark γ (sub hγ)).scalar_degree with h0 | hle
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      cases hm : M.overhead with
      | ofNat n =>
        rw [hm] at hhi hle; simp at hhi
        change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + (n : ℤ) at hle
        omega
      | negSucc n => rw [hm] at hle; omega
  have hlift (k : ℕ) (Q : Eqn (Fin 1) FX)
      (hfits : OdeEmbedding.poly Q ∈ MvPolynomial.restrictBidegree (Fin 1) FX (degR * k) (s * k)) :
      ∃ cut : MvPolynomial σ Kbar, cut.totalDegree ≤ k ∧
        ∀ γ : K, MvPolynomial.aeval (encode γ) cut = evalKbar (pickU γ) (F.scalar γ) Q := by
    have hexps : BoxEmbedding.exps (OneSeed.widths degR s) = σ := by
      ext m
      rw [MvPolynomial.mem_bidegreeExponents]
      have hdeg1 (d : Fin 1 →₀ ℕ) : d.degree = d 0 := by
        change d.sum (fun _ n => n) = d 0
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
      rw [hdeg1]
      constructor
      · intro h; exact ⟨h none, h (some 0)⟩
      · rintro ⟨hy, hs'⟩ i; cases i with
        | none => exact hy
        | some j => fin_cases j; exact hs'
    have hdeg_of : ∀ i : Option (Fin 1), (OdeEmbedding.poly Q).degreeOf i ≤ OneSeed.widths degR s i * k := by
      intro i
      rw [MvPolynomial.degreeOf_le_iff]; intro m hm
      have ⟨ha, hb⟩ := MvPolynomial.mem_restrictBidegree.mp hfits m hm
      have hdeg1 (d : Fin 1 →₀ ℕ) : d.degree = d 0 := by
        change d.sum (fun _ n => n) = d 0
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
      rw [hdeg1] at hb
      cases i with
      | none => exact ha
      | some j => fin_cases j; exact hb
    obtain ⟨q0, hq0_deg, hq0_map⟩ := BoxEmbedding.exists_lift (OneSeed.widths degR s) k (OdeEmbedding.poly Q) hdeg_of
    let eσ : BoxEmbedding.exps (OneSeed.widths degR s) ≃ σ :=
      Equiv.subtypeEquivRight (fun m => by rw [hexps])
    let qFX : MvPolynomial σ FX := MvPolynomial.rename eσ q0
    let cut : MvPolynomial σ Kbar := MvPolynomial.map (algebraMap FX Kbar) qFX
    refine ⟨cut, ?_, ?_⟩
    · refine (Finset.sup_le fun m hm =>
        MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset (algebraMap FX Kbar) qFX hm)).trans ?_
      refine (MvPolynomial.totalDegree_rename_le eσ q0).trans hq0_deg
    · intro γ
      dsimp only [cut, qFX, encode]
      rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename]
      have hpt : (MvPolynomial.monomialPoint σ (pt γ) ∘ eσ) =
          MvPolynomial.monomialPoint (BoxEmbedding.exps (OneSeed.widths degR s)) (pt γ) := by
        funext m; rfl
      rw [hpt]
      have hmap_mon : ∀ r : MvPolynomial (BoxEmbedding.exps (OneSeed.widths degR s)) FX,
          MvPolynomial.aeval (MvPolynomial.monomialPoint (BoxEmbedding.exps (OneSeed.widths degR s)) (pt γ)) r =
          MvPolynomial.aeval (pt γ) (MvPolynomial.monomialMap FX _ r) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.monomialMap]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a j ha =>
          simp only [map_mul, ha, MvPolynomial.monomialMap_X, MvPolynomial.aeval_X,
            MvPolynomial.aeval_monomial, map_one, one_mul]
          rfl
      rw [hmap_mon q0, hq0_map]
      have hQ_ev : ∀ R : Eqn (Fin 1) FX,
          MvPolynomial.aeval (pt γ) (OdeEmbedding.poly R) = evalKbar (pickU γ) (F.scalar γ) R := by
        have hcomp :
            ((MvPolynomial.aeval (pt γ)).toRingHom.comp
              (MvPolynomial.optionEquivLeft FX (Fin 1)).symm.toRingHom) =
            evalKbar (pickU γ) (F.scalar γ) := by
          apply Polynomial.ringHom_ext'
          · apply MvPolynomial.ringHom_ext
            · intro a; simp [evalKbar, MvPolynomial.optionEquivLeft, Polynomial.coe_eval₂RingHom]
            · intro j
              have h0 : j = 0 := Subsingleton.elim j 0; subst h0
              have hX : (MvPolynomial.optionEquivLeft FX (Fin 1)).symm (Polynomial.C (MvPolynomial.X 0)) =
                  MvPolynomial.X (some 0) := by
                apply (MvPolynomial.optionEquivLeft FX (Fin 1)).injective
                simp [MvPolynomial.optionEquivLeft_X_some]
              simp [evalKbar, hX, pt, Polynomial.coe_eval₂RingHom]
          · have hX : (MvPolynomial.optionEquivLeft FX (Fin 1)).symm Polynomial.X = MvPolynomial.X none := by
              apply (MvPolynomial.optionEquivLeft FX (Fin 1)).injective
              simp [MvPolynomial.optionEquivLeft_X_none]
            simp [evalKbar, hX, pt, Polynomial.coe_eval₂RingHom]
        intro R; exact RingHom.congr_fun hcomp R
      exact hQ_ev Q
  have htests : AdaptiveIncidence.Tests (ι := I) W
      (MarkedAdaptive.price (Fintype.card I) 133740 179506) := by
    have h1 := supplies_from_nodes_scaled (F := Kbar) (M := 1) (by omega : 0 < 133740)
      (by omega : 133740 < 179506) W words M.word
      (fun x hx y hy heq => by
        have hEq : back x = back y := F.distinct (sub (hrec x hx).1) (sub (hrec y hy).1) heq
        exact (hrec x hx).2.symm.trans ((congrArg encode hEq).trans (hrec y hy).2))
      (fun x hx => hdeg_mark (back x) (hrec x hx).1)
      (fun x hx => by
        have hmark := F.mark (back x) (sub (hrec x hx).1)
        refine hmark.bad.agreement.trans (Finset.card_le_card fun i hi => ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmark.scalar_hits i hi⟩)
      (fun sites t hshort ht i => by
        have hp133 : 133740 < p := by change 133740 < 2130706433; omega
        have htame : t < p := by omega
        obtain ⟨c0, v, interpolate⟩ := P1_7_3.interpolation_weights sites 133740 t hshort M.word (node i)
        let weights (j : Fin (t + 1)) : FX := v j / (j.val.factorial : FX)
        let Q := Research6966.NonlinearMarkRows.weightedRow A B t (c0 - seedEmbedding (M.word i)) weights
        have hQ_ord : Q.natDegree ≤ (2 * t - 1) * degR + 1 :=
          Research6966.NonlinearMarkDegrees.weightedRow_ordinate hr1 hA_deg hB_deg t _ weights
        have hQ_z : Research6966.NonlinearMarkDegrees.cap (fun _ => 1) ((2 * t - 1) * s) Q :=
          Research6966.NonlinearMarkDegrees.weightedRow_seeds hA_z hB_z t _ weights
        have hy : (2 * t - 1) * degR + 1 ≤ degR * max 1 (2 * t) := by
          cases t with
          | zero => simp [hr1]
          | succ t =>
            rw [max_eq_right (by omega : 1 ≤ 2 * (t + 1))]
            have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
            rw [hsub]; nlinarith
        have hu : (2 * t - 1) * s ≤ s * max 1 (2 * t) :=
          (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2 * t)))).trans_eq (Nat.mul_comm ..)
        obtain ⟨cut, hcut_deg, hcut_ev⟩ := hlift (max 1 (2 * t)) Q
          (MvPolynomial.mem_restrictBidegree_mono (OdeEmbedding.poly_bound hQ_ord hQ_z) hy hu)
        refine ⟨cut, by simpa using hcut_deg, fun x hx hcommon => ?_⟩
        have hxrec := hrec x hx
        have hce : MvPolynomial.aeval x cut = evalKbar (pickU (back x)) (F.scalar (back x)) Q := by
          conv_lhs => rw [← hxrec.2]
          exact hcut_ev (back x)
        rw [hce]
        have hp := hpickU (back x) hxrec.1
        rw [weightedRow_eval_in_Kbar A B (pickU (back x)) (F.scalar (back x)) hp.1 hp.2.1 t _ weights,
          mul_eq_zero, or_iff_right (pow_ne_zero _ hp.2.2),
          map_eq_zero_iff (algebraMap FX Kbar) (algebraMap FX Kbar).injective]
        have hident := interpolate ((F.scalar (back x)).map seedEmbedding)
          (Polynomial.natDegree_map_le.trans (hdeg_mark _ hxrec.1))
          (fun k hk => by rw [Polynomial.eval_map_apply, hcommon k hk])
        rw [Polynomial.eval_map_apply] at hident
        have hjets (j : Fin (t + 1)) :
            weights j * Differential.deriv^[j.val] (atX (F.scalar (back x))) =
              v j * (Polynomial.taylor K1_14_2_4_2.center ((F.scalar (back x)).map seedEmbedding)).coeff j.val := by
          rw [jet_factor_local, show weights j = v j / (j.val.factorial : FX) from rfl, ← mul_assoc,
            div_mul_cancel₀ _ (K1_14_2_4_2.factorial_ne_zero ((Nat.le_of_lt_succ j.isLt).trans_lt htame))]
        simp_rw [hjets]
        rw [← seedEmbedding.injective.eq_iff (a := (words x).eval (node i)) (b := M.word i), hident]
        constructor <;> intro h <;> linear_combination h)
    simpa using h1
  let J := RingHom.ker (MvPolynomial.bidegreeMap (Fin 1) Kbar degR s)
  have hon : ∀ x ∈ W, x ∈ MvPolynomial.zeroLocus Kbar J := by
    intro x hx f hf
    rw [← (hrec x hx).2]
    dsimp only [encode]
    rw [MvPolynomial.aeval_monomialPoint, ← MvPolynomial.bidegreeMap_eq_monomialMap degR s,
      RingHom.mem_ker.mp hf, map_zero]
  have hdim : (MvPolynomial.affineHilbertPolynomial J).natDegree = 2 := by
    simpa [J, Nat.card_eq_fintype_card] using
      (MvPolynomial.natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ := Fin 1) (k := Kbar)
        (by omega : 0 < degR) (by omega : 0 < s))
  haveI : J.IsPrime := RingHom.ker_isPrime _
  have hprice_ge1 : (1 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
    norm_num
  have haff : MvPolynomial.affineDegree J ≤ ((2 * degR * s : ℕ) : ℚ) := by
    let cQ : ℚ := (degR : ℚ) * s
    let P : Polynomial ℚ := Polynomial.monomial 2 cQ + Polynomial.monomial 1 ((degR : ℚ) + s) + 1
    have hpd : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
    have hpc : P.coeff 2 = cQ := by simp [P, Polynomial.coeff_one]
    have hsize (N : ℕ) : MvPolynomial.affineHilbertFunction J N ≤ (degR * N + 1) * (s * N + 1) := by
      rw [show J = (⊥ : Ideal (MvPolynomial (Option (Fin 1)) Kbar)).comap
        (MvPolynomial.bidegreeMap (Fin 1) Kbar degR s) from rfl]
      apply (MvPolynomial.affineHilbertFunction_comap_bidegreeMap_le _ _ _ _).trans
      apply (Submodule.finrank_map_le _ _).trans
      simp [MvPolynomial.finrank_restrictBidegree, Nat.card_eq_fintype_card]
    have hevP (N : ℕ) : P.eval (N : ℚ) = (((degR * N + 1) * (s * N + 1) : ℕ) : ℚ) := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_monomial, Polynomial.eval_one]
      dsimp [cQ]; push_cast; ring
    have hb := MvPolynomial.affineDegree_le_of_eventually_affineHilbertFunction_le hdim hpd
      (Filter.Eventually.of_forall (fun N => by rw [hevP]; exact_mod_cast hsize N))
    rw [hpc] at hb
    simpa [cQ, Nat.factorial, mul_assoc, mul_left_comm, mul_comm] using hb
  have htot := AdaptiveIncidence.prime_count W hprice_ge1 htests J W (fun _ h => h) hon
  rw [hdim, hcard] at htot
  exact htot.trans (mul_le_mul_of_nonneg_right haff (sq_nonneg _))


/-! ### 2.5. Zero-Seed 2-Variable ODE Bound (`zeroSeed_ode2_card_le`) -/

private def totalDerivNoY1 (F : MvPolynomial (Fin 2) FX) : MvPolynomial (Fin 2) FX :=
  Differential.deriv F + MvPolynomial.pderiv 0 F * MvPolynomial.X 1

private theorem totalDegree_deriv2_le (F : MvPolynomial (Fin 2) FX) :
    (Differential.deriv F).totalDegree ≤ F.totalDegree := by
  apply Finset.sup_le; intro e he
  have hmem : e ∈ F.support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp he (by
      rw [Research6966.GenericPhysicalCentre.deriv_coeff,
        MvPolynomial.notMem_support_iff.mp hnot, map_zero])
  exact MvPolynomial.le_totalDegree hmem

private theorem totalDegree_pderiv2_le (j : Fin 2) (F : MvPolynomial (Fin 2) FX) :
    (MvPolynomial.pderiv j F).totalDegree ≤ F.totalDegree - 1 := by
  apply Finset.sup_le; intro e he
  have hmem : e + Finsupp.single j 1 ∈ F.support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp he (by
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.notMem_support_iff.mp hnot, zero_mul])
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle ⊢
  fin_cases j <;> simp at hle <;> omega

private theorem totalDegree_totalDerivNoY1_le (F : MvPolynomial (Fin 2) FX) :
    (totalDerivNoY1 F).totalDegree ≤ F.totalDegree := by
  unfold totalDerivNoY1
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_deriv2_le F) ?_)
  by_cases h0 : MvPolynomial.pderiv 0 F = 0
  · simp [h0]
  · have hpos : 1 ≤ F.totalDegree := by
      by_contra hlt; push Not at hlt
      have hd0 : F.totalDegree = 0 := by omega
      apply h0; ext e
      have hne : e + Finsupp.single 0 1 ∉ F.support := fun hm => by
        have hle := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle; simp at hle; omega
      simp [MvPolynomial.coeff_pderiv, MvPolynomial.notMem_support_iff.mp hne]
    have h1 := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_pderiv2_le 0 F) (by rw [MvPolynomial.totalDegree_X (1 : Fin 2)]))
    omega

private def step1 (Q F : MvPolynomial (Fin 2) FX) : MvPolynomial (Fin 2) FX :=
  MvPolynomial.pderiv 1 Q * totalDerivNoY1 F - MvPolynomial.pderiv 1 F * totalDerivNoY1 Q

private theorem totalDegree_step1_le {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {Q F : MvPolynomial (Fin 2) FX}
    (hQ : Q.totalDegree ≤ D₀) :
    (step1 Q F).totalDegree ≤ F.totalDegree + (D₀ - 1) := by
  unfold step1
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_pderiv2_le 1 Q).trans (Nat.sub_le_sub_right hQ 1)
    have h2 := totalDegree_totalDerivNoY1_le F; omega
  · by_cases h0 : MvPolynomial.pderiv 1 F = 0
    · simp [h0]
    · have hpos : 1 ≤ F.totalDegree := by
        by_contra hlt; push Not at hlt
        have hd0 : F.totalDegree = 0 := by omega
        apply h0; ext e
        have hne : e + Finsupp.single 1 1 ∉ F.support := fun hm => by
          have hle := MvPolynomial.le_totalDegree hm
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle; simp at hle; omega
        simp [MvPolynomial.coeff_pderiv, MvPolynomial.notMem_support_iff.mp hne]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_pderiv2_le 1 F
      have h2 := (totalDegree_totalDerivNoY1_le Q).trans hQ; omega

private theorem deriv_aeval2_eq (F : MvPolynomial (Fin 2) FX) (y₀ y₁ : FX)
    (h1 : Differential.deriv y₀ = y₁) :
    Differential.deriv (MvPolynomial.aeval ![y₀, y₁] F) =
      MvPolynomial.aeval ![y₀, y₁] (totalDerivNoY1 F) +
      MvPolynomial.aeval ![y₀, y₁] (MvPolynomial.pderiv 1 F) * Differential.deriv y₁ := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hdC : Differential.deriv (MvPolynomial.C a : MvPolynomial (Fin 2) FX) =
        MvPolynomial.C (Differential.deriv a) := by
      apply MvPolynomial.ext; intro e
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
      split_ifs <;> simp
    simp [totalDerivNoY1, hdC]
  | add f g hf hg =>
    have ht : totalDerivNoY1 (f + g) = totalDerivNoY1 f + totalDerivNoY1 g := by
      unfold totalDerivNoY1; simp only [map_add]; ring
    rw [map_add, map_add, ht, map_add, map_add, map_add, hf, hg]; ring
  | mul_X f j hf =>
    have hdX : Differential.deriv (MvPolynomial.X j : MvPolynomial (Fin 2) FX) = 0 := by
      apply MvPolynomial.ext; intro e
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.coeff_X]
      split_ifs <;> simp
    have hdPX : Differential.deriv (f * MvPolynomial.X j) =
        Differential.deriv f * MvPolynomial.X j := by
      rw [diff_deriv_mul, hdX, mul_zero, zero_add, mul_comm]
    have ht : totalDerivNoY1 (f * MvPolynomial.X j) =
        totalDerivNoY1 f * MvPolynomial.X j + (if j = 0 then f * MvPolynomial.X 1 else 0) := by
      unfold totalDerivNoY1
      rw [hdPX, (MvPolynomial.pderiv 0).leibniz]
      simp only [smul_eq_mul, MvPolynomial.pderiv_X]
      fin_cases j <;> simp <;> ring
    have hp1 : MvPolynomial.pderiv 1 (f * MvPolynomial.X j) =
        MvPolynomial.pderiv 1 f * MvPolynomial.X j + if j = 1 then f else 0 := by
      rw [(MvPolynomial.pderiv 1).leibniz]
      simp only [smul_eq_mul, MvPolynomial.pderiv_X]
      fin_cases j <;> simp <;> ring
    rw [map_mul, fx_deriv_mul, hf, ht, hp1]
    fin_cases j <;> simp [h1] <;> ring

private theorem aeval_step1 (Q F : MvPolynomial (Fin 2) FX) (y₀ y₁ : FX)
    (h1 : Differential.deriv y₀ = y₁) (hQ0 : MvPolynomial.aeval ![y₀, y₁] Q = 0) :
    MvPolynomial.aeval ![y₀, y₁] (step1 Q F) =
      MvPolynomial.aeval ![y₀, y₁] (MvPolynomial.pderiv 1 Q) *
        Differential.deriv (MvPolynomial.aeval ![y₀, y₁] F) := by
  have hQ' := deriv_aeval2_eq Q y₀ y₁ h1
  rw [hQ0, map_zero] at hQ'
  have hF' := deriv_aeval2_eq F y₀ y₁ h1
  unfold step1
  rw [map_sub, map_mul, map_mul, hF']
  linear_combination MvPolynomial.aeval ![y₀, y₁] (MvPolynomial.pderiv 1 F) * hQ'

private def jetNum1 (Q : MvPolynomial (Fin 2) FX) : ℕ → MvPolynomial (Fin 2) FX
  | 0 => MvPolynomial.X 0
  | k + 1 =>
      MvPolynomial.pderiv 1 Q * step1 Q (jetNum1 Q k) -
      MvPolynomial.C ((2 * k : ℕ) : FX) * step1 Q (MvPolynomial.pderiv 1 Q) * jetNum1 Q k

private theorem totalDegree_jetNum1_le {D₀ : ℕ} (hD₀ : 1 ≤ D₀) {Q : MvPolynomial (Fin 2) FX}
    (hQ : Q.totalDegree ≤ D₀) (k : ℕ) :
    (jetNum1 Q k).totalDegree ≤ 1 + k * (2 * (D₀ - 1)) := by
  induction k with
  | zero => simp [jetNum1, MvPolynomial.totalDegree_X]
  | succ k ih =>
    rw [jetNum1]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pderiv2_le 1 Q).trans (Nat.sub_le_sub_right hQ 1)
      have h2 := totalDegree_step1_le hD₀ (F := jetNum1 Q k) hQ; nlinarith
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C ((2 * k : ℕ) : FX) * step1 Q (MvPolynomial.pderiv 1 Q)).totalDegree ≤
          2 * (D₀ - 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        have hs := totalDegree_step1_le hD₀ (F := MvPolynomial.pderiv 1 Q) hQ
        have hp := totalDegree_pderiv2_le 1 Q; omega
      nlinarith

private theorem aeval_jetNum1 (Q : MvPolynomial (Fin 2) FX) (y₀ y₁ : FX)
    (h1 : Differential.deriv y₀ = y₁) (hQ0 : MvPolynomial.aeval ![y₀, y₁] Q = 0) (k : ℕ) :
    MvPolynomial.aeval ![y₀, y₁] (MvPolynomial.pderiv 1 Q) ^ (2 * k) * Differential.deriv^[k] y₀ =
      MvPolynomial.aeval ![y₀, y₁] (jetNum1 Q k) := by
  let p2 := ![y₀, y₁]
  let S₀ := MvPolynomial.pderiv 1 Q
  induction k with
  | zero => simp [jetNum1]
  | succ k ih =>
    have hpow : ∀ (a : FX) (n : ℕ),
        Differential.deriv (a ^ n) = (n : FX) * a ^ (n - 1) * Differential.deriv a := by
      intro a n; induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, fx_deriv_mul, ihm]
        cases m with
        | zero => simp
        | succ r => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
    have hd := congrArg Differential.deriv ih
    rw [fx_deriv_mul, hpow, ← Function.iterate_succ_apply' Differential.deriv k y₀] at hd
    have hstepN := aeval_step1 Q (jetNum1 Q k) y₀ y₁ h1 hQ0
    have hstepS := aeval_step1 Q S₀ y₀ y₁ h1 hQ0
    rw [jetNum1, map_sub, map_mul, map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    change MvPolynomial.aeval p2 S₀ ^ (2 * (k + 1)) * Differential.deriv^[k + 1] y₀ =
      MvPolynomial.aeval p2 S₀ * MvPolynomial.aeval p2 (step1 Q (jetNum1 Q k)) -
      ((2 * k : ℕ) : FX) * MvPolynomial.aeval p2 (step1 Q S₀) * MvPolynomial.aeval p2 (jetNum1 Q k)
    rw [hstepN, hstepS]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero,
        Nat.zero_add, Nat.mul_one] at hd ⊢
      have hd' : Differential.deriv y₀ = Differential.deriv (MvPolynomial.aeval p2 (jetNum1 Q 0)) := by
        simp [jetNum1, p2]
      rw [← hd', Function.iterate_one]; dsimp only [p2, S₀]; ring
    | succ r =>
      have hsub : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
      have hpow_eq : MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1) - 1) * MvPolynomial.aeval p2 S₀ =
          MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1)) := by rw [← pow_succ, hsub]
      have h2k2 : MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1 + 1)) =
          MvPolynomial.aeval p2 S₀ ^ 2 * MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1)) := by
        rw [← pow_add]; congr 1; omega
      change MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1)) * Differential.deriv^[r + 1 + 1] y₀ +
          Differential.deriv^[r + 1] y₀ *
            (((2 * (r + 1) : ℕ) : FX) * MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1) - 1) *
              Differential.deriv (MvPolynomial.aeval p2 S₀)) =
          Differential.deriv (MvPolynomial.aeval p2 (jetNum1 Q (r + 1))) at hd
      change MvPolynomial.aeval p2 S₀ ^ (2 * (r + 1)) * Differential.deriv^[r + 1] y₀ =
          MvPolynomial.aeval p2 (jetNum1 Q (r + 1)) at ih
      rw [h2k2, ← hd, ← ih, ← hpow_eq]; ring

private theorem exists_test1 {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (Q : MvPolynomial (Fin 2) FX)
    (hQ : Q.totalDegree ≤ D₀)
    (sites : Finset I) (recv : I → K) (d t : ℕ) (short : d ≤ sites.card + t)
    (tame : t < p) (i : I) :
    ∃ cut : MvPolynomial (Fin 2) FX, cut.totalDegree ≤ D₀ * max 1 (2 * t) ∧
      ∀ S : Polynomial K, S.natDegree ≤ d →
        (∀ k ∈ sites, S.eval (node k) = recv k) →
        MvPolynomial.aeval ![atX S, atX S.derivative] Q = 0 →
        MvPolynomial.aeval ![atX S, atX S.derivative] (MvPolynomial.pderiv 1 Q) ≠ 0 →
        (MvPolynomial.aeval ![atX S, atX S.derivative] cut = 0 ↔ S.eval (node i) = recv i) := by
  obtain ⟨c, v, interpolate⟩ := P1_7_3.interpolation_weights sites d t short recv (node i)
  let weights (j : Fin (t + 1)) : FX := v j / (j.val.factorial : FX)
  let S₀ : MvPolynomial (Fin 2) FX := MvPolynomial.pderiv 1 Q
  let cut : MvPolynomial (Fin 2) FX :=
    MvPolynomial.C (c - seedEmbedding (recv i)) * S₀ ^ (2 * t) +
    ∑ j : Fin (t + 1), MvPolynomial.C (weights j) * S₀ ^ (2 * (t - j.val)) * jetNum1 Q j.val
  have hS₀_deg : S₀.totalDegree ≤ D₀ - 1 := (totalDegree_pderiv2_le 1 Q).trans (Nat.sub_le_sub_right hQ 1)
  have hcut_deg : cut.totalDegree ≤ D₀ * max 1 (2 * t) := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 : 2 * t * S₀.totalDegree ≤ 2 * t * D₀ := Nat.mul_le_mul_left _ (hS₀_deg.trans (Nat.sub_le _ _))
      have h2 : 2 * t * D₀ ≤ D₀ * max 1 (2 * t) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _)
      exact h1.trans h2
    · refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C (weights j) * S₀ ^ (2 * (t - j.val))).totalDegree ≤ 2 * (t - j.val) * (D₀ - 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hS₀_deg)
      have h2 := totalDegree_jetNum1_le hD₀ hQ j.val
      have hj : j.val ≤ t := Nat.le_of_lt_succ j.isLt
      have hsum : 2 * (t - j.val) * (D₀ - 1) + (1 + j.val * (2 * (D₀ - 1))) = 1 + 2 * t * (D₀ - 1) := by
        have hsub : (t - j.val) + j.val = t := Nat.sub_add_cancel hj
        calc 2 * (t - j.val) * (D₀ - 1) + (1 + j.val * (2 * (D₀ - 1)))
            = 1 + 2 * ((t - j.val) + j.val) * (D₀ - 1) := by ring
          _ = 1 + 2 * t * (D₀ - 1) := by rw [hsub]
      have hfin : 1 + 2 * t * (D₀ - 1) ≤ D₀ * max 1 (2 * t) := by
        cases t with
        | zero => simp [hD₀]
        | succ t' =>
          rw [max_eq_right (by omega : 1 ≤ 2 * (t' + 1))]
          have : D₀ = (D₀ - 1) + 1 := (Nat.sub_add_cancel hD₀).symm; nlinarith
      omega
  refine ⟨cut, hcut_deg, ?_⟩
  intro S hdeg hcommon hQ0 hS0_ne
  let p2 := ![atX S, atX S.derivative]
  have hident := interpolate (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hdeg)
    (fun k hk => by rw [Polynomial.eval_map_apply, hcommon k hk])
  rw [Polynomial.eval_map_apply] at hident
  have hjets (j : Fin (t + 1)) :
      weights j * Differential.deriv^[j.val] (atX S) =
        v j * (Polynomial.taylor K1_14_2_4_2.center (S.map seedEmbedding)).coeff j.val := by
    rw [jet_factor_local, show weights j = v j / (j.val.factorial : FX) from rfl, ← mul_assoc]
    rw [div_mul_cancel₀ _ (K1_14_2_4_2.factorial_ne_zero ((Nat.le_of_lt_succ j.isLt).trans_lt tame))]
  have heval_cut : MvPolynomial.aeval p2 cut =
      MvPolynomial.aeval p2 S₀ ^ (2 * t) *
        ((c - seedEmbedding (recv i)) + ∑ j : Fin (t + 1), weights j * Differential.deriv^[j.val] (atX S)) := by
    dsimp only [cut]
    rw [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      map_pow, map_sum, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _
      rw [map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        map_pow, ← aeval_jetNum1 Q (atX S) (atX S.derivative) (deriv_atX_eq S) hQ0 j.val]
      have hpow : MvPolynomial.aeval p2 S₀ ^ (2 * (t - j.val)) * MvPolynomial.aeval p2 S₀ ^ (2 * j.val) =
          MvPolynomial.aeval p2 S₀ ^ (2 * t) := by
        rw [← pow_add]; congr 1; have := Nat.le_of_lt_succ j.isLt; omega
      calc weights j * MvPolynomial.aeval p2 S₀ ^ (2 * (t - j.val)) *
            (MvPolynomial.aeval p2 S₀ ^ (2 * j.val) * Differential.deriv^[j.val] (atX S))
          = (MvPolynomial.aeval p2 S₀ ^ (2 * (t - j.val)) * MvPolynomial.aeval p2 S₀ ^ (2 * j.val)) *
              (weights j * Differential.deriv^[j.val] (atX S)) := by ring
        _ = MvPolynomial.aeval p2 S₀ ^ (2 * t) * (weights j * Differential.deriv^[j.val] (atX S)) := by rw [hpow]
  rw [heval_cut, mul_eq_zero, or_iff_right (pow_ne_zero _ hS0_ne)]
  simp_rw [hjets]
  rw [← seedEmbedding.injective.eq_iff (a := S.eval (node i)) (b := recv i), hident]
  constructor <;> intro h <;> linear_combination h

private theorem regular_ode2_card_le {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2669)
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (Q : MvPolynomial (Fin 2) FX)
    (hQ_ne : Q ≠ 0) (hQ_tot : Q.totalDegree ≤ D₀)
    (hQ_on : ∀ γ ∈ T, MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative] Q = 0)
    (hS_ne : ∀ γ ∈ T, MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative]
      (MvPolynomial.pderiv 1 Q) ≠ 0) :
    (T.card : ℚ) ≤ ((D₀ ^ 2 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
  classical
  let encode (γ : K) : Fin 2 → FX := ![atX (F.scalar γ), atX (F.scalar γ).derivative]
  have hinj : Set.InjOn encode (T : Set K) := fun γ₁ h₁ γ₂ h₂ heq =>
    F.distinct (sub h₁) (sub h₂) (K1_14_3.scalar_atX_injective (congrFun heq 0))
  let W : Finset (Fin 2 → FX) := T.image encode
  have hcard : W.card = T.card := Finset.card_image_of_injOn hinj
  let back (x : Fin 2 → FX) : K := if h : x ∈ W then Classical.choose (Finset.mem_image.mp h) else 0
  have hrec (x : Fin 2 → FX) (hx : x ∈ W) : back x ∈ T ∧ encode (back x) = x := by
    simp only [back, hx, ↓reduceDIte]; exact Classical.choose_spec (Finset.mem_image.mp hx)
  let words (x : Fin 2 → FX) : Polynomial K := F.scalar (back x)
  have hdeg_mark (γ : K) (hγ : γ ∈ T) : (F.scalar γ).natDegree ≤ 133740 := by
    rcases (F.mark γ (sub hγ)).scalar_degree with h0 | hle
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      cases hm : M.overhead with
      | ofNat n =>
        rw [hm] at hhi hle; simp at hhi
        change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + (n : ℤ) at hle; omega
      | negSucc n => rw [hm] at hle; omega
  have htests : AdaptiveIncidence.Tests (ι := I) W
      ((D₀ : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506) := by
    refine supplies_from_nodes_scaled (by omega : 0 < 133740) (by omega : 133740 < 179506)
      W words M.word ?_ ?_ ?_ ?_
    · intro x hx y hy heq
      have hEq : back x = back y := F.distinct (sub (hrec x hx).1) (sub (hrec y hy).1) heq
      exact (hrec x hx).2.symm.trans ((congrArg encode hEq).trans (hrec y hy).2)
    · intro x hx; exact hdeg_mark (back x) (hrec x hx).1
    · intro x hx
      have hmark := F.mark (back x) (sub (hrec x hx).1)
      refine hmark.bad.agreement.trans (Finset.card_le_card fun i hi => ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmark.scalar_hits i hi⟩
    · intro sites t hshort ht i
      have hp133 : 133740 < p := by change 133740 < 2130706433; omega
      have htame : t < p := by omega
      obtain ⟨cut, hcut_deg, hdetect⟩ := exists_test1 hD₀ Q hQ_tot sites M.word 133740 t hshort htame i
      refine ⟨cut, hcut_deg, fun x hx hcommon => ?_⟩
      have hxrec := hrec x hx
      have h1 := hdetect (F.scalar (back x)) (hdeg_mark _ hxrec.1) hcommon
        (hQ_on _ hxrec.1) (hS_ne _ hxrec.1)
      change MvPolynomial.aeval (encode (back x)) cut = 0 ↔ (words x).eval (node i) = M.word i at h1
      rwa [hxrec.2] at h1
  have hprice_ge1 : (1 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; norm_num
  have hR_ge1 : (1 : ℚ) ≤ (D₀ : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    have hD1 : (1 : ℚ) ≤ (D₀ : ℚ) := by exact_mod_cast hD₀
    nlinarith
  have haff : MvPolynomial.affineDegree
      ((Ideal.span {Q}).comap (AlgHom.id FX (MvPolynomial (Fin 2) FX))) ≤ (D₀ : ℚ) := by
    have hcomap : (Ideal.span {Q}).comap (AlgHom.id FX (MvPolynomial (Fin 2) FX)) = Ideal.span {Q} := by
      ext f; simp
    rw [hcomap, MvPolynomial.affineDegree_span_singleton hQ_ne]
    exact_mod_cast hQ_tot
  have hhyp := EmbeddedCount.hypersurface (AlgHom.id FX (MvPolynomial (Fin 2) FX))
    Function.surjective_id Q hQ_ne (d := 1) (by simp) haff hR_ge1 W htests (by
      intro x hx f hf
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, ← (hrec x hx).2, hQ_on _ (hrec x hx).1, zero_mul])
  rw [hcard] at hhyp
  refine hhyp.trans ?_
  push_cast; ring_nf; exact le_rfl

private def mv2ToY1Hom : MvPolynomial (Fin 2) FX →+* Polynomial (Polynomial FX) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]

private def y1ToMv2Hom : Polynomial (Polynomial FX) →+* MvPolynomial (Fin 2) FX :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def mv2ToY1 : MvPolynomial (Fin 2) FX ≃+* Polynomial (Polynomial FX) :=
  RingEquiv.ofRingHom mv2ToY1Hom y1ToMv2Hom
    (by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext a; simp [mv2ToY1Hom, y1ToMv2Hom]
        · simp [mv2ToY1Hom, y1ToMv2Hom]
      · simp [mv2ToY1Hom, y1ToMv2Hom])
    (by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [mv2ToY1Hom, y1ToMv2Hom]
      · intro j; fin_cases j <;> simp [mv2ToY1Hom, y1ToMv2Hom])

private theorem mv2ToY1_monomial (e : Fin 2 →₀ ℕ) (a : FX) :
    mv2ToY1 (MvPolynomial.monomial e a) =
      Polynomial.monomial (e 1) (Polynomial.monomial (e 0) a) := by
  change mv2ToY1Hom (MvPolynomial.monomial e a) = _
  dsimp only [mv2ToY1Hom]
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
    Fin.prod_univ_two, map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  simp only [RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow]
  rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff R k) f s

private theorem mv2ToY1_coeff_natDegree_le (Q : MvPolynomial (Fin 2) FX) (i : ℕ) :
    ((mv2ToY1 Q).coeff i).natDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum, map_sum, poly_coeff_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e he => ?_)
  rw [mv2ToY1_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h1 : e 1 = i
  · rw [if_pos h1]
    have hle := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · rw [if_neg h1]; simp

private theorem mv2ToY1_natDegree_eq (Q : MvPolynomial (Fin 2) FX) :
    (mv2ToY1 Q).natDegree = Q.degreeOf 1 := by
  apply le_antisymm
  · conv_lhs => rw [Q.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e he => ?_)
    rw [mv2ToY1_monomial]
    have hle : e 1 ≤ Q.degreeOf 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) he
    exact (Polynomial.natDegree_monomial_le _).trans hle
  · rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le; intro e he
    have hc_ne : (mv2ToY1 Q).coeff (e 1) ≠ 0 := by
      intro h0
      have hcoeff0 : ((mv2ToY1 Q).coeff (e 1)).coeff (e 0) = 0 := by rw [h0, Polynomial.coeff_zero]
      have hval : ((mv2ToY1 Q).coeff (e 1)).coeff (e 0) = Q.coeff e := by
        conv_lhs => rw [Q.as_sum, map_sum, poly_coeff_sum, poly_coeff_sum]
        rw [Finset.sum_eq_single e]
        · rw [mv2ToY1_monomial, Polynomial.coeff_monomial, Finsupp.single_eq_same,
            Polynomial.coeff_monomial, Finsupp.single_eq_same]
        · intro d hd hde
          rw [mv2ToY1_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
          by_cases h1 : d 1 = e 1
          · rw [if_pos h1, Polynomial.coeff_monomial, Finsupp.single_apply, if_neg]
            intro h0'; apply hde; ext j; fin_cases j <;> assumption
          · rw [if_neg h1, Polynomial.coeff_zero]
        · intro hnot; exact (hnot he).elim
      exact MvPolynomial.mem_support_iff.mp he (hval.symm.trans hcoeff0)
    exact Polynomial.le_natDegree_of_ne_zero hc_ne

private theorem mv2ToY1_pderiv1 (Q : MvPolynomial (Fin 2) FX) :
    mv2ToY1 (MvPolynomial.pderiv 1 Q) = (mv2ToY1 Q).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have hC : mv2ToY1 (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
      change mv2ToY1Hom (MvPolynomial.C a) = _; simp [mv2ToY1Hom]
    rw [MvPolynomial.pderiv_C, map_zero, hC, Polynomial.derivative_C]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f j hf =>
    have hleib : MvPolynomial.pderiv 1 (f * MvPolynomial.X j) =
        MvPolynomial.pderiv 1 f * MvPolynomial.X j + f * MvPolynomial.pderiv 1 (MvPolynomial.X j) := by
      rw [(MvPolynomial.pderiv 1).leibniz]; simp [smul_eq_mul]; ring
    rw [hleib, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, hf]
    fin_cases j
    · dsimp only [Fin.zero_eta]
      have hX0 : mv2ToY1 (MvPolynomial.X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
        change mv2ToY1Hom (MvPolynomial.X 0) = _; simp [mv2ToY1Hom]
      change _ + mv2ToY1 f * mv2ToY1 (MvPolynomial.pderiv 1 (MvPolynomial.X (0 : Fin 2))) =
        _ + mv2ToY1 f * (mv2ToY1 (MvPolynomial.X (0 : Fin 2))).derivative
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, mul_zero,
        hX0, Polynomial.derivative_C, mul_zero]
    · dsimp only [Fin.mk_one]
      have hX1 : mv2ToY1 (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
        change mv2ToY1Hom (MvPolynomial.X 1) = _; simp [mv2ToY1Hom]
      change _ + mv2ToY1 f * mv2ToY1 (MvPolynomial.pderiv 1 (MvPolynomial.X (1 : Fin 2))) =
        _ + mv2ToY1 f * (mv2ToY1 (MvPolynomial.X (1 : Fin 2))).derivative
      rw [MvPolynomial.pderiv_X_self, map_one, mul_one, hX1, Polynomial.derivative_X, mul_one]

private theorem mv2ToY1_eval (Q : MvPolynomial (Fin 2) FX) (y₀ y₁ : FX) :
    ((mv2ToY1 Q).map (Polynomial.evalRingHom y₀)).eval y₁ =
      MvPolynomial.aeval ![y₀, y₁] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have hC : mv2ToY1 (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
      change mv2ToY1Hom (MvPolynomial.C a) = _; simp [mv2ToY1Hom]
    rw [hC, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  | add f g hf hg => simp [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hf]
    fin_cases j
    · have hX0 : mv2ToY1 (MvPolynomial.X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
        change mv2ToY1Hom (MvPolynomial.X 0) = _; simp [mv2ToY1Hom]
      change _ * ((mv2ToY1 (MvPolynomial.X (0 : Fin 2))).map _).eval _ =
        _ * MvPolynomial.aeval ![y₀, y₁] (MvPolynomial.X (0 : Fin 2))
      rw [hX0, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    · have hX1 : mv2ToY1 (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
        change mv2ToY1Hom (MvPolynomial.X 1) = _; simp [mv2ToY1Hom]
      change _ * ((mv2ToY1 (MvPolynomial.X (1 : Fin 2))).map _).eval _ =
        _ * MvPolynomial.aeval ![y₀, y₁] (MvPolynomial.X (1 : Fin 2))
      rw [hX1, Polynomial.map_X, Polynomial.eval_X, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero]

private theorem totalDegree2_mul_eq (f g : MvPolynomial (Fin 2) FX) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul f g)
  let df := f.totalDegree
  let dg := g.totalDegree
  let hf_top := MvPolynomial.homogeneousComponent df f
  let hg_top := MvPolynomial.homogeneousComponent dg g
  have hf_top_ne : hf_top ≠ 0 := by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun s => s.sum fun _ k => k)
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) FX => p.coeff e) h0
    dsimp only [hf_top] at hc
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
      if_pos (show Finsupp.degree e = df from hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hg_top_ne : hg_top ≠ 0 := by
    have hne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
    obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup g.support hne (fun s => s.sum fun _ k => k)
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) FX => p.coeff e) h0
    dsimp only [hg_top] at hc
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
      if_pos (show Finsupp.degree e = dg from hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hprod_ne : hf_top * hg_top ≠ 0 := mul_ne_zero hf_top_ne hg_top_ne
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have he_deg : (e.sum fun _ k => k) = df + dg := by
    have hhom : (hf_top * hg_top).IsHomogeneous (df + dg) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous df f).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous dg g)
    have h1 := hhom (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply] using h1
  have hcoeff_eq : (f * g).coeff e = (hf_top * hg_top).coeff e := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl; intro uv huv
    obtain ⟨u, v⟩ := uv
    have huv_eq : u + v = e := Finset.mem_antidiagonal.mp huv
    have hsum_uv : (u.sum fun _ k => k) + (v.sum fun _ k => k) = df + dg := by
      have : (u + v).sum (fun _ k => k) = (u.sum fun _ k => k) + (v.sum fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp; omega
      rw [← this, huv_eq, he_deg]
    by_cases hu : u ∈ f.support
    · by_cases hv : v ∈ g.support
      · have hule : (u.sum fun _ k => k) ≤ df := MvPolynomial.le_totalDegree hu
        have hvle : (v.sum fun _ k => k) ≤ dg := MvPolynomial.le_totalDegree hv
        have hueq : Finsupp.degree u = df := by change (u.sum fun _ k => k) = df; omega
        have hveq : Finsupp.degree v = dg := by change (v.sum fun _ k => k) = dg; omega
        dsimp only [hf_top, hg_top]
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
          if_pos hueq, if_pos hveq]
      · have hv0 : g.coeff v = 0 := MvPolynomial.notMem_support_iff.mp hv
        dsimp only [hf_top, hg_top]
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent, hv0]
        split_ifs <;> simp
    · have hu0 : f.coeff u = 0 := MvPolynomial.notMem_support_iff.mp hu
      dsimp only [hf_top, hg_top]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent, hu0]
      split_ifs <;> simp
  have he_fg : e ∈ (f * g).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp he
  exact he_deg ▸ MvPolynomial.le_totalDegree he_fg

private theorem natDegree_resultant_poly_le (f g : Polynomial (Polynomial FX)) (m n d : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ d) (hg : ∀ i, (g.coeff i).natDegree ≤ d) :
    (Polynomial.resultant f g m n).natDegree ≤ (m + n) * d := by
  change (Polynomial.sylvester f g m n).det.natDegree ≤ (m + n) * d
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun τ _ => ?_)
  let P : Polynomial FX := ∏ i : Fin (m + n), Polynomial.sylvester f g m n (τ i) i
  have hsmul : (Equiv.Perm.sign τ • P).natDegree ≤ P.natDegree := by
    cases Int.units_eq_one_or (Equiv.Perm.sign τ) with
    | inl h => rw [h, one_smul]
    | inr h =>
      rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, Polynomial.natDegree_neg]
  refine hsmul.trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hentry : ∀ i : Fin (m + n), (Polynomial.sylvester f g m n (τ i) i).natDegree ≤ d := by
    intro i
    refine Fin.addCases (m := m) (n := n) (motive := fun j => (Polynomial.sylvester f g m n (τ j) j).natDegree ≤ d)
      (fun j => ?_) (fun j => ?_) i
    · have hM : Polynomial.sylvester f g m n (τ (j.castAdd n)) (j.castAdd n) =
          if (τ (j.castAdd n)).val ∈ Set.Icc j.val (j.val + n) then
            g.coeff ((τ (j.castAdd n)).val - j.val) else 0 := by simp [Polynomial.sylvester]
      rw [hM]; split_ifs <;> simp [hg]
    · have hM : Polynomial.sylvester f g m n (τ (j.natAdd m)) (j.natAdd m) =
          if (τ (j.natAdd m)).val ∈ Set.Icc j.val (j.val + m) then
            f.coeff ((τ (j.natAdd m)).val - j.val) else 0 := by simp [Polynomial.sylvester]
      rw [hM]; split_ifs <;> simp [hf]
  calc ∑ i : Fin (m + n), (Polynomial.sylvester f g m n (τ i) i).natDegree
      ≤ ∑ _i : Fin (m + n), d := Finset.sum_le_sum fun i _ => hentry i
    _ = (m + n) * d := by simp

private theorem zeroSeed_ode2_card_le {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2669)
    {D : ℕ} (hD_lt : D < p) (Q : MvPolynomial (Fin 2) FX)
    (hQ_ne : Q ≠ 0) (hQ_tot : Q.totalDegree ≤ D)
    (hQ_on : ∀ γ ∈ T, MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative] Q = 0) :
    (T.card : ℚ) ≤ ((2 * D ^ 2 : ℕ) : ℚ) +
      ((D ^ 2 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
  induction D using Nat.strong_induction_on generalizing T Q with
  | _ D ih =>
    classical
    have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
      rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; norm_num
    by_cases hD0 : Q.totalDegree = 0
    · have hQ_C : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD0
      have hc_ne : Q.coeff 0 ≠ 0 := fun hc0 => hQ_ne (by rw [hQ_C, hc0, map_zero])
      have hT_empty : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have := hQ_on γ hγ
        rw [hQ_C, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at this
        exact hc_ne this
      rw [hT_empty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hQ_pos : 1 ≤ Q.totalDegree := by omega
      have hD_pos : 1 ≤ D := by omega
      by_cases hd1 : Q.degreeOf 1 = 0
      · let U : Polynomial FX := (mv2ToY1 Q).coeff 0
        have hQ_eq : mv2ToY1 Q = Polynomial.C U := by
          apply Polynomial.eq_C_of_natDegree_eq_zero
          rw [mv2ToY1_natDegree_eq, hd1]
        have hU_ne : U ≠ 0 := fun hU0 => hQ_ne (mv2ToY1.injective (by rw [hQ_eq, hU0, map_zero, map_zero]))
        have hU_deg : U.natDegree ≤ D := (mv2ToY1_coeff_natDegree_le Q 0).trans hQ_tot
        have hinj : Set.InjOn (fun γ => atX (F.scalar γ)) (T : Set K) := fun γ₁ h₁ γ₂ h₂ h =>
          F.distinct (sub h₁) (sub h₂) (K1_14_3.scalar_atX_injective h)
        have hsub_r : T.image (fun γ => atX (F.scalar γ)) ⊆ U.roots.toFinset := by
          intro x hx
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hU_ne]
          have hev := mv2ToY1_eval Q (atX (F.scalar γ)) (atX (F.scalar γ).derivative)
          rw [hQ_eq, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hev
          exact hev.trans (hQ_on γ hγ)
        have hcard : T.card ≤ D := calc
          T.card = (T.image (fun γ => atX (F.scalar γ))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ U.roots.toFinset.card := Finset.card_le_card hsub_r
          _ ≤ U.roots.card := Multiset.toFinset_card_le _
          _ ≤ U.natDegree := Polynomial.card_roots' U
          _ ≤ D := hU_deg
        have hD_le : (T.card : ℚ) ≤ ((2 * D ^ 2 : ℕ) : ℚ) := by
          exact_mod_cast (hcard.trans (by nlinarith : D ≤ 2 * D ^ 2))
        nlinarith
      · have hd1_pos : 1 ≤ Q.degreeOf 1 := by omega
        by_cases hIrr : Irreducible Q
        · let Tsing := T.filter fun γ =>
            MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative]
              (MvPolynomial.pderiv 1 Q) = 0
          let Treg := T.filter fun γ =>
            MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative]
              (MvPolynomial.pderiv 1 Q) ≠ 0
          have hsplit : T.card = Tsing.card + Treg.card :=
            (T.card_filter_add_card_filter_not _).symm
          have hreg := regular_ode2_card_le F ((Finset.filter_subset _ T).trans sub) hhi hD_pos
            Q hQ_ne hQ_tot
            (fun γ hγ => hQ_on γ (Finset.mem_filter.mp hγ).1)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          let f : Polynomial (Polynomial FX) := mv2ToY1 Q
          let m := f.natDegree
          have hm_eq : m = Q.degreeOf 1 := mv2ToY1_natDegree_eq Q
          have hm_pos : 1 ≤ m := hm_eq.symm ▸ hd1_pos
          have hm_le : m ≤ D := hm_eq.symm ▸ (MvPolynomial.degreeOf_le_totalDegree Q 1).trans hQ_tot
          have hm_lt_p : m < p := lt_of_le_of_lt hm_le hD_lt
          have hf_ne : f ≠ 0 := fun h0 => hQ_ne (mv2ToY1.injective (by rw [map_zero]; exact h0))
          have hf'_ne : f.derivative ≠ 0 := by
            intro h0
            have hc := congrArg (fun q : Polynomial (Polynomial FX) => q.coeff (m - 1)) h0
            rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos] at hc
            have hlc_ne : f.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
            have hm_cast_ne : ((m : Polynomial FX)) ≠ 0 := by
              intro hmc
              have hc0 := congrArg (fun q : Polynomial FX => q.coeff 0) hmc
              rw [Polynomial.coeff_zero, show ((m : Polynomial FX)).coeff 0 = (m : FX) from by
                rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_zero]] at hc0
              have : CharP FX p := charP_FX
              have hdvd := (CharP.cast_eq_zero_iff FX p m).mp hc0
              exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
            have hcast_eq : ((m - 1 : ℕ) : Polynomial FX) + 1 = (m : Polynomial FX) := by
              have hsub : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
              rw [← hsub, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
            rw [hcast_eq] at hc
            exact mul_ne_zero hlc_ne hm_cast_ne hc
          let n := f.derivative.natDegree
          have hn_lt : n < m := Polynomial.natDegree_derivative_lt (by omega : m ≠ 0)
          let Res : Polynomial FX := Polynomial.resultant f f.derivative m n
          have hRes_ne : Res ≠ 0 := by
            let K1 := FractionRing (Polynomial FX)
            let inc1 : Polynomial FX →+* K1 := algebraMap (Polynomial FX) K1
            have hinc1_inj : Function.Injective inc1 := IsFractionRing.injective (Polynomial FX) K1
            have hf_irr : Irreducible f := (MulEquiv.irreducible_iff mv2ToY1.toMulEquiv).mpr hIrr
            have hf_prim : f.IsPrimitive := hf_irr.isPrimitive (by omega)
            have hfK_irr : Irreducible (f.map inc1) :=
              hf_prim.irreducible_iff_irreducible_map_fraction_map.mp hf_irr
            have hfK_deg : (f.map inc1).natDegree = m := Polynomial.natDegree_map_eq_of_injective hinc1_inj f
            have hfK'_deg : (f.derivative.map inc1).natDegree = n :=
              Polynomial.natDegree_map_eq_of_injective hinc1_inj f.derivative
            have hfK'_ne : f.derivative.map inc1 ≠ 0 := fun h0 =>
              hf'_ne (Polynomial.map_eq_zero_iff hinc1_inj |>.mp h0)
            have hnot_dvd : ¬ (f.map inc1 ∣ f.derivative.map inc1) := by
              intro hdvd
              have hle := Polynomial.natDegree_le_of_dvd hdvd hfK'_ne
              omega
            have hcop : IsCoprime (f.map inc1) (f.derivative.map inc1) := by
              apply EuclideanDomain.isCoprime_of_dvd (fun h => hfK'_ne h.2)
              intro q hq_nu _ hq1 hq2
              rcases hq1 with ⟨r, hr⟩
              rcases hfK_irr.isUnit_or_isUnit hr with hu | hu
              · exact hq_nu hu
              · have hfd : f.map inc1 ∣ q := ⟨((hu.unit⁻¹ : (Polynomial K1)ˣ) : Polynomial K1), by
                  rw [hr, mul_assoc]; simp⟩
                exact hnot_dvd (hfd.trans hq2)
            have hresK_ne : Polynomial.resultant (f.map inc1) (f.derivative.map inc1) m n ≠ 0 := by
              rw [← hfK_deg, ← hfK'_deg]
              exact Polynomial.resultant_ne_zero _ _ hcop
            intro hRes0
            apply hresK_ne
            rw [Polynomial.resultant_map_map, show Polynomial.resultant f f.derivative m n = Res from rfl,
              hRes0, map_zero]
          have hRes_deg : Res.natDegree ≤ 2 * D ^ 2 := by
            have h1 := natDegree_resultant_poly_le f f.derivative m n D
              (fun i => (mv2ToY1_coeff_natDegree_le Q i).trans hQ_tot)
              (fun i => by
                rw [Polynomial.coeff_derivative]
                have h2 : (f.coeff (i + 1) * ((i : Polynomial FX) + 1)).natDegree ≤
                    (f.coeff (i + 1)).natDegree := by
                  rw [show ((i : Polynomial FX) + 1) = Polynomial.C ((i : FX) + 1) from by simp]
                  exact (Polynomial.natDegree_mul_le).trans (by simp)
                exact h2.trans ((mv2ToY1_coeff_natDegree_le Q (i + 1)).trans hQ_tot))
            have hmn : m + n ≤ 2 * D := by omega
            calc Res.natDegree ≤ (m + n) * D := h1
              _ ≤ (2 * D) * D := Nat.mul_le_mul_right D hmn
              _ = 2 * D ^ 2 := by ring
          have hsing_card : Tsing.card ≤ 2 * D ^ 2 := by
            obtain ⟨a, b, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
              f f.derivative le_rfl le_rfl (Or.inl (by omega))
            have hinj : Set.InjOn (fun γ => atX (F.scalar γ)) (Tsing : Set K) := fun γ₁ h₁ γ₂ h₂ h =>
              F.distinct (sub (Finset.mem_filter.mp h₁).1) (sub (Finset.mem_filter.mp h₂).1)
                (K1_14_3.scalar_atX_injective h)
            have hsub_r : Tsing.image (fun γ => atX (F.scalar γ)) ⊆ Res.roots.toFinset := by
              intro x hx
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hRes_ne]
              let ev0 : Polynomial FX →+* FX := Polynomial.evalRingHom (atX (F.scalar γ))
              have hhm := congrArg (fun p => (p.map ev0).eval (atX (F.scalar γ).derivative)) hbez
              simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
                Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hhm
              have hf0 : (f.map ev0).eval (atX (F.scalar γ).derivative) = 0 :=
                (mv2ToY1_eval Q _ _).trans (hQ_on γ (Finset.mem_filter.mp hγ).1)
              have hf'0 : (f.derivative.map ev0).eval (atX (F.scalar γ).derivative) = 0 := by
                rw [← mv2ToY1_pderiv1 Q]
                exact (mv2ToY1_eval (MvPolynomial.pderiv 1 Q) _ _).trans (Finset.mem_filter.mp hγ).2
              rw [hf0, hf'0, zero_mul, zero_mul, add_zero] at hhm
              exact hhm.symm
            calc Tsing.card = (Tsing.image (fun γ => atX (F.scalar γ))).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ Res.roots.toFinset.card := Finset.card_le_card hsub_r
              _ ≤ Res.roots.card := Multiset.toFinset_card_le _
              _ ≤ Res.natDegree := Polynomial.card_roots' Res
              _ ≤ 2 * D ^ 2 := hRes_deg
          rw [hsplit, Nat.cast_add]
          have hsingQ : (Tsing.card : ℚ) ≤ ((2 * D ^ 2 : ℕ) : ℚ) := by exact_mod_cast hsing_card
          nlinarith
        · have hQ_nu : ¬ IsUnit Q := by
            intro hu
            obtain ⟨R, hR⟩ := hu.exists_right_inv
            have hR_ne : R ≠ 0 := fun h0 => by rw [h0, mul_zero] at hR; exact zero_ne_one hR
            have htot := totalDegree2_mul_eq Q R hQ_ne hR_ne
            rw [hR, MvPolynomial.totalDegree_one] at htot
            omega
          have hred : ∃ Q₁ Q₂ : MvPolynomial (Fin 2) FX, Q = Q₁ * Q₂ ∧ ¬ IsUnit Q₁ ∧ ¬ IsUnit Q₂ := by
            by_contra hnone
            push Not at hnone
            apply hIrr
            refine ⟨hQ_nu, fun a b hab => ?_⟩
            by_contra hboth; push Not at hboth
            exact hboth.2 (hnone a b hab hboth.1)
          obtain ⟨Q₁, Q₂, hQ_eq, hnu1, hnu2⟩ := hred
          have hQ1_ne : Q₁ ≠ 0 := fun h0 => hQ_ne (by rw [hQ_eq, h0, zero_mul])
          have hQ2_ne : Q₂ ≠ 0 := fun h0 => hQ_ne (by rw [hQ_eq, h0, mul_zero])
          have hdeg_pos : ∀ (P : MvPolynomial (Fin 2) FX), P ≠ 0 → ¬ IsUnit P → 1 ≤ P.totalDegree := by
            intro P hP hnu
            by_contra h0; have hd0 : P.totalDegree = 0 := by omega
            have hPC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
            have hc_ne : P.coeff 0 ≠ 0 := fun hc0 => hP (by rw [hPC, hc0, map_zero])
            apply hnu; rw [hPC]; exact (IsUnit.mk0 (P.coeff 0) hc_ne).map MvPolynomial.C
          have hd1_pos' : 1 ≤ Q₁.totalDegree := hdeg_pos Q₁ hQ1_ne hnu1
          have hd2_pos' : 1 ≤ Q₂.totalDegree := hdeg_pos Q₂ hQ2_ne hnu2
          have hsum_deg : Q₁.totalDegree + Q₂.totalDegree ≤ D := by
            rw [← totalDegree2_mul_eq Q₁ Q₂ hQ1_ne hQ2_ne, ← hQ_eq]; exact hQ_tot
          let T₁ := T.filter fun γ =>
            MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative] Q₁ = 0
          let T₂ := T.filter fun γ =>
            MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative] Q₂ = 0
          have hcov : T ⊆ T₁ ∪ T₂ := by
            intro γ hγ
            have h0 := hQ_on γ hγ
            rw [hQ_eq, map_mul, mul_eq_zero] at h0
            rcases h0 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
          have hcard_le : T.card ≤ T₁.card + T₂.card :=
            (Finset.card_le_card hcov).trans (Finset.card_union_le T₁ T₂)
          have hb1 := ih Q₁.totalDegree (by omega) ((Finset.filter_subset _ T).trans sub)
            (by omega) Q₁ hQ1_ne le_rfl (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          have hb2 := ih Q₂.totalDegree (by omega) ((Finset.filter_subset _ T).trans sub)
            (by omega) Q₂ hQ2_ne le_rfl (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          have hsq : Q₁.totalDegree ^ 2 + Q₂.totalDegree ^ 2 ≤ D ^ 2 := by nlinarith
          have hsqQ : ((Q₁.totalDegree ^ 2 : ℕ) : ℚ) + ((Q₂.totalDegree ^ 2 : ℕ) : ℚ) ≤
              ((D ^ 2 : ℕ) : ℚ) := by exact_mod_cast hsq
          have h2sqQ : ((2 * Q₁.totalDegree ^ 2 : ℕ) : ℚ) + ((2 * Q₂.totalDegree ^ 2 : ℕ) : ℚ) ≤
              ((2 * D ^ 2 : ℕ) : ℚ) := by exact_mod_cast (show 2 * Q₁.totalDegree ^ 2 + 2 * Q₂.totalDegree ^ 2 ≤ 2 * D ^ 2 by nlinarith)
          have hcardQ : (T.card : ℚ) ≤ (T₁.card : ℚ) + (T₂.card : ℚ) := by exact_mod_cast hcard_le
          nlinarith

private def dropY2 : MvPolynomial (Fin 3) FX →+* MvPolynomial (Fin 2) FX :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0]

private theorem dropY2_aeval (P : MvPolynomial (Fin 3) FX) (hP2 : P.degreeOf 2 = 0)
    (y₀ y₁ y₂ : FX) :
    MvPolynomial.aeval ![y₀, y₁] (dropY2 P) = MvPolynomial.aeval ![y₀, y₁, y₂] P := by
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  apply Finset.sum_congr rfl; intro e he
  have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degOf_mem 2 he).trans_eq hP2)
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
    he2, pow_zero, mul_one]
  simp [dropY2]

private theorem dropY2_totalDegree_le (P : MvPolynomial (Fin 3) FX) :
    (dropY2 P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
  simp only [dropY2, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  by_cases h2 : e 2 = 0
  · rw [h2, pow_zero, mul_one]
    have hle := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
    have h1 : (MvPolynomial.C (P.coeff e) * ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) FX) ^ e 0 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) FX) ^ e 1)).totalDegree ≤ e 0 + e 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx0 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) FX) ^ e 0).totalDegree ≤ e 0 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp)
      have hx1 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) FX) ^ e 1).totalDegree ≤ e 1 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp)
      exact Nat.add_le_add hx0 hx1
    exact h1.trans (by omega)
  · rw [zero_pow h2, mul_zero, mul_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _

private theorem dropY2_ne_zero (P : MvPolynomial (Fin 3) FX) (hP_ne : P ≠ 0) (hP2 : P.degreeOf 2 = 0) :
    dropY2 P ≠ 0 := by
  intro h0
  let lift2 : MvPolynomial (Fin 2) FX →+* MvPolynomial (Fin 3) FX :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]
  have hback : lift2 (dropY2 P) = P := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum]
    conv_rhs => rw [P.as_sum]
    apply Finset.sum_congr rfl; intro e he
    have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degOf_mem 2 he).trans_eq hP2)
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
      he2, pow_zero, mul_one]
    simp [dropY2, lift2]
  exact hP_ne (by rw [← hback, h0, map_zero])

/-! ### 3. Main Tight General-`a` Case B Bound Theorem (`caseB_zero_card_le_gen`) -/

theorem caseB_zero_card_le_gen {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ)
    (hhi : M.overhead.toNat ≤ 2669)
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s) (hjac : jacDet G = 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤
      (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
      ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 +
      ((((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ))) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := by
  classical
  have hs_bound : 4 * s ^ 2 + 2 * a * s < p := by
    change 4 * s ^ 2 + 2 * a * s < 2130706433; nlinarith
  have ha1_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hG1_ne : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  have hG1_deg : (G.coeff 1).natDegree ≤ a - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    by_contra hne; have := (jetDegree_le G a).mp (le_of_eq hjet) 1 k hne; omega
  have hG0_deg : (G.coeff 0).natDegree ≤ a := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    by_contra hne; have := (jetDegree_le G a).mp (le_of_eq hjet) 0 k hne; omega
  have hdeg_mark (γ : K) (hγ : γ ∈ T) : (F.scalar γ).natDegree ≤ 133740 := by
    rcases (F.mark γ (sub hγ)).scalar_degree with h0 | hle
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      cases hm : M.overhead with
      | ofNat n =>
        rw [hm] at hhi hle; simp at hhi
        change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + (n : ℤ) at hle; omega
      | negSucc n => rw [hm] at hle; omega
  have hlaw (γ : K) (hγ : γ ∈ T) :
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) *
        atX (F.scalar γ).derivative =
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (-G.coeff 0) := by
    simpa only [Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
      NativeLostCurve.seed, NativeSurfaceCount.label] using
      Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ)
  have hR_ge1 : (1 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; norm_num
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by linarith
  have hR2nn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := sq_nonneg _
  rcases degenerate_tight_of_jacDet_eq_zero_gen ha2 hs1 hs_bound hprime hslope (le_of_eq hjet) hseed hjac with
    ⟨h0, h1⟩ | ⟨j, h0, h1⟩ | ⟨Q₀, hQ_ne, hQ_tot, hQ_d2_pos, hQ_d2_le, hQ_eval, hS_ne⟩ |
    ⟨c, m, n, U₀, hm1, hms, hn1, hns, hgC_deg, hgC'_deg, hRc_tot, hRc_d2, hRc_eval,
      hlc1_tot, hlc1_d2, hlc1_ev, hlc2_tot, hlc2_d2, hlc2_ev, hdisc_tot, hdisc_d2, hdisc_ev,
      hU0_ne, hU0_deg, hU0_comb⟩
  · -- Branch 1: `zeroSeeds`
    let bad := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0
    let good := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) ≠ 0
    have hsplit : T.card = bad.card + good.card := (T.card_filter_add_card_filter_not _).symm
    have hbad : bad.card ≤ a - 1 :=
      (ZeroSeeds.roots F ((Finset.filter_subset _ T).trans sub) (G.coeff 1) hG1_ne h1
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)).trans hG1_deg
    have hgood : (good.card : ℚ) ≤ ((a - 1 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
      have hneg0 : (-G.coeff 0).natDegree ≤ (a - 1) + 1 := by
        rw [Polynomial.natDegree_neg]; exact hG0_deg.trans (by omega)
      have hneg0_z : ∀ k, ((-G.coeff 0).coeff k).totalDegree = 0 := fun k => by
        rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]; exact h0 k
      simpa using ZeroSeeds.lineAt F ((Finset.filter_subset _ T).trans sub)
        (by omega : 0 < a - 1) (by omega : 0 < 133740) (by omega : 133740 < 179506)
        (by change 133740 < 2130706433; omega)
        (by rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide)
        (G.coeff 1) (-G.coeff 0) hG1_deg hneg0 h1 hneg0_z
        (fun γ hγ => hdeg_mark γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => ⟨hlaw γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩)
    have hbadQ : (bad.card : ℚ) ≤
        (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast (hbad.trans (show a - 1 ≤ _ by nlinarith))
    have hgoodC : ((a - 1 : ℕ) : ℚ) ≤ (((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast (show a - 1 ≤ (2 * a * s) ^ 2 + a ^ 2 by nlinarith)
    rw [hsplit, Nat.cast_add]; nlinarith
  · -- Branch 2: `oneSeed j`
    let bad := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0
    let good := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) ≠ 0
    have hsplit : T.card = bad.card + good.card := (T.card_filter_add_card_filter_not _).symm
    have hbad := separant_zero_card_le_gen F ((Finset.filter_subset _ T).trans sub) hhi
      ha2 ha7 hs1 hs30 (by decide : 0 < 1 + 2 * 0) hprime hslope hjet hseed
      (1 : MvPolynomial (Fin 3) FX) (by simp) (by simp) (by simp [evalQ0])
      (fun γ hγ => hzeros γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => Or.inl (Finset.mem_filter.mp hγ).2)
    have hgood : (good.card : ℚ) ≤ ((2 * (a - 1) * s : ℕ) : ℚ) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := by
      let param (γ : K) (k : Fin 2) : FX :=
        if k = j then NativeSurfaceCount.label (M.label γ) j else 0
      have hfixed (γ : K) (k : Fin 2) : Differential.deriv (param γ k) = 0 := by
        dsimp only [param]; split_ifs
        · exact NativeSurfaceCount.label_fixed (M.label γ) j
        · exact map_zero _
      have heval_eq (P : Eqn (Fin 2) FX) (hsupp : ∀ k, ∀ l : Fin 2, l ≠ j → (P.coeff k).degreeOf l = 0)
          (γ : K) (y : FX) :
          evaluate (param γ) y P = evaluate (NativeSurfaceCount.label (M.label γ)) y P := by
        unfold evaluate
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
        apply Finset.sum_congr rfl; intro k _
        apply congrArg (· * y ^ k)
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
        apply Finset.sum_congr rfl; intro m hm
        apply congrArg ((P.coeff k).coeff m * ·)
        apply Finset.prod_congr rfl; intro l _
        by_cases hlj : l = j
        · subst hlj; simp [param]
        · have hml : m l = 0 := by
            have hle := le_degOf_mem l hm; have := hsupp k l hlj; omega
          simp [hml]
      have hsupp1 : Research6969.OneSeed.supportedOn j (G.coeff 1) := by
        intro k l hlj
        have hl : l = 1 - j := by fin_cases j <;> fin_cases l <;> first | rfl | exact (hlj rfl).elim
        subst hl; exact h1 k
      have hsupp0 : Research6969.OneSeed.supportedOn j (-G.coeff 0) := by
        intro k l hlj
        have hl : l = 1 - j := by fin_cases j <;> fin_cases l <;> first | rfl | exact (hlj rfl).elim
        subst hl; rw [Polynomial.coeff_neg, MvPolynomial.degreeOf_neg]; exact h0 k
      let H : Eqn (Fin 2) FX := Polynomial.C (MvPolynomial.X (1 - j))
      have hnot_supp : ¬ Research6969.OneSeed.supportedOn j H := by
        intro hs; have hne_j : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
        have hdeg := hs 0 (1 - j) hne_j; simp [H] at hdeg
      have hH_ne : H ≠ 0 := by simp [H]
      have hH_deg : H.natDegree ≤ 0 := by simp [H]
      have hH_z (k : ℕ) : (H.coeff k).degreeOf j ≤ 0 := by
        cases k with
        | zero =>
          have hne_j : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
          simp [H, MvPolynomial.degreeOf_X, hne_j.symm]
        | succ k => simp [H]
      have hH_on (γ : K) (_ : γ ∈ good) : evaluate (param γ) (atX (F.scalar γ)) H = 0 := by
        have hne_j : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
        simp [H, evaluate, param, hne_j]
      have hposI : 179506 ≤ Fintype.card I := by
        rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
      have hseed' := (seedDegree_le G s).mp hseed
      have hbound := OneSeed.native_at F ((Finset.filter_subset _ T).trans sub) param hfixed j
        (by omega : 0 < a - 1) (by omega : 0 < s) (by omega : 0 < 133740)
        (by omega : 133740 < 179506) hposI (by change 133740 < 2130706433; omega)
        (G.coeff 1) (-G.coeff 0) H hG1_deg (by rw [Polynomial.natDegree_neg]; omega) hsupp1 hsupp0
        (fun k => (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hseed' 1 k))
        (fun k => by
          rw [Polynomial.coeff_neg, MvPolynomial.degreeOf_neg]
          exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hseed' 0 k))
        hH_ne hH_deg hH_z
        (fun γ hγ => hdeg_mark γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          rw [heval_eq (G.coeff 1) hsupp1, heval_eq (-G.coeff 0) hsupp0]
          exact hlaw γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          rw [heval_eq (G.coeff 1) hsupp1]; exact (Finset.mem_filter.mp hγ).2)
        hH_on
      simpa [hnot_supp] using hbound
    rw [hsplit, Nat.cast_add]
    have hlinQ : (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) ≤
        (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : (2 * a - 1) * ((p + 1) * s) ≤ _)
    have hcoefQ : ((((a - 1) * (1 + 2 * 0) + 1) * s ^ 2 + 2 * ((1 + 2 * 0) * s) * (a - 1) * s : ℕ) : ℚ) +
        ((2 * (a - 1) * s : ℕ) : ℚ) ≤
        ((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ) := by
      exact_mod_cast (show ((a - 1) * (1 + 2 * 0) + 1) * s ^ 2 + 2 * ((1 + 2 * 0) * s) * (a - 1) * s +
          2 * (a - 1) * s ≤ ((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 by
        have hlin : (a - 1) * 1 + 1 + 2 * (a - 1) ≤ (a - 1) * (3 * a + 6) + a := by nlinarith
        have hmul := Nat.mul_le_mul_right (s ^ 2) hlin
        have heq1 : ((a - 1) * (1 + 2 * 0) + 1) * s ^ 2 + 2 * ((1 + 2 * 0) * s) * (a - 1) * s =
            ((a - 1) * 1 + 1 + 2 * (a - 1)) * s ^ 2 := by ring
        omega)
    have hmid : (0 : ℚ) ≤ (((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 := by positivity
    nlinarith
  · -- Branch 3: `tinyCurve Q₀` (`deg Q₀ ≤ a`, `deg_{y₂} Q₀ = 1`)
    let S₀ : MvPolynomial (Fin 3) FX := MvPolynomial.pderiv 2 Q₀
    let Tsep := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))] S₀ = 0
    let Treg := T.filter fun γ =>
      ¬ (evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
         MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
           atX (hasse2 (F.scalar γ))] S₀ = 0)
    have hsplit : T.card = Tsep.card + Treg.card := (T.card_filter_add_card_filter_not _).symm
    have hS_tot : S₀.totalDegree ≤ a - 1 := (totalDegree_pderiv_le 2 Q₀).trans (by omega)
    have hS_d2 : S₀.degreeOf 2 ≤ 0 := by
      have hlt : S₀.degreeOf 2 < Q₀.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hQ_d2_pos]
        intro e he
        have hne : Q₀.coeff (e + Finsupp.single 2 1) ≠ 0 := by
          intro h0
          exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
        have hle := le_degOf_mem 2 (MvPolynomial.mem_support_iff.mpr hne)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      omega
    have hsep_bound := separant_zero_card_le_gen F ((Finset.filter_subset _ T).trans sub) hhi
      ha2 ha7 hs1 hs30 (by omega : 0 < (a - 1) + 2 * 0) hprime hslope hjet hseed
      S₀ hS_tot hS_d2 hS_ne
      (fun γ hγ => hzeros γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hQ_K : ∀ e ∈ (liftFX3 Q₀).support, e 1 + 3 * e 2 ≤ a + 2 := by
      intro e he
      have heQ : e ∈ Q₀.support := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.mp he (by
          dsimp only [liftFX3]
          rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
      have htot : e 0 + e 1 + e 2 ≤ a := by
        have := (MvPolynomial.le_totalDegree heQ).trans hQ_tot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
      have hd2 : e 2 ≤ 1 := (le_degOf_mem 2 heQ).trans hQ_d2_le
      omega
    have hcleared_zero : clearedSubstGen G (a + 2) (liftFX3 Q₀) = 0 := by
      apply IsFractionRing.injective (Eqn (Fin 2) FX) K0
      rw [algebraMap_clearedSubstGen G (a + 2) (liftFX3 Q₀) hG1_ne hQ_K,
        substEval2_liftFX3, hQ_eval, mul_zero, map_zero]
    have hQ_on_reg : ∀ γ ∈ Treg,
        MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
          atX (hasse2 (F.scalar γ))] Q₀ = 0 := by
      intro γ hγ
      have hmem := (Finset.mem_filter.mp hγ).1
      have hnot := (Finset.mem_filter.mp hγ).2
      push Not at hnot
      have hev := evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hmem)
        (a + 2) (liftFX3 Q₀) hQ_K
      rw [hcleared_zero, map_zero, evalJet2_liftFX3] at hev
      have h2ne : (2 : FX) ≠ 0 := by
        have : CharP FX p := charP_FX
        intro h; have hd := (CharP.cast_eq_zero_iff FX p 2).mp (by simpa using h)
        exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
      have hfac_ne : (2 * evaluate (NativeSurfaceCount.label (M.label γ))
          (atX (F.scalar γ)) (G.coeff 1)) ^ (a + 2) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero h2ne hnot.1)
      exact (mul_eq_zero.mp hev.symm).resolve_left hfac_ne
    have hS_on_reg : ∀ γ ∈ Treg,
        MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
          atX (hasse2 (F.scalar γ))] S₀ ≠ 0 := by
      intro γ hγ
      have hnot := (Finset.mem_filter.mp hγ).2; push Not at hnot; exact hnot.2
    have hreg_bound := regular_curve_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (by omega : 1 ≤ a) Q₀ hQ_ne hQ_tot hQ_on_reg hS_on_reg
    rw [hsplit, Nat.cast_add]
    have hlinQ : (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) ≤
        (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : (2 * a - 1) * ((p + 1) * s) ≤ _)
    have hcoefQ : ((((a - 1) * ((a - 1) + 2 * 0) + (a - 1)) * s ^ 2 +
          2 * (((a - 1) + 2 * 0) * s) * (a - 1) * s : ℕ) : ℚ) + ((a ^ 3 : ℕ) : ℚ) ≤
        ((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ) := by
      exact_mod_cast (show ((a - 1) * ((a - 1) + 2 * 0) + (a - 1)) * s ^ 2 +
          2 * (((a - 1) + 2 * 0) * s) * (a - 1) * s + a ^ 3 ≤
          ((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 by
        have hlin : (a - 1) * (a - 1) + (a - 1) + 2 * (a - 1) * (a - 1) ≤ (a - 1) * (3 * a + 6) + a := by nlinarith
        have hmul := Nat.mul_le_mul_right (s ^ 2) hlin
        nlinarith)
    have hmid : (0 : ℚ) ≤ (((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 := by positivity
    nlinarith
  · -- Branch 4: `phantomOneSeed` with zero-seed `Fin 2` ODE bound on `Tdisc` & `Tlc1`!
    let Rc := Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n
    let lc1 := (gSpec c G).leadingCoeff
    let lc2 := (gSpecDeriv c G).leadingCoeff
    let disc := Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)
    let ev3 (γ : K) : MvPolynomial (Fin 3) FX →+* FX :=
      (MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))]).toRingHom
    let Tdisc := T.filter fun γ => ev3 γ disc = 0
    let Tlc1 := T.filter fun γ => ev3 γ lc1 = 0
    let Tlc2 := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      ev3 γ lc2 = 0
    let TU0 := T.filter fun γ => U₀.eval (atX (F.scalar γ)) = 0
    let Treg := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) ≠ 0 ∧
      ev3 γ disc ≠ 0 ∧ ev3 γ lc1 ≠ 0 ∧ ev3 γ lc2 ≠ 0 ∧ U₀.eval (atX (F.scalar γ)) ≠ 0
    have hcover : T ⊆ Tdisc ∪ Tlc1 ∪ Tlc2 ∪ TU0 ∪ Treg := by
      intro γ hγ
      by_cases h1 : evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, Or.inl h1⟩)))
      by_cases h2 : ev3 γ disc = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h2⟩))))
      by_cases h3 : ev3 γ lc1 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h3⟩))))
      by_cases h4 : ev3 γ lc2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, Or.inr h4⟩)))
      by_cases h5 : U₀.eval (atX (F.scalar γ)) = 0
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h5⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h1, h2, h3, h4, h5⟩)
    have hcard_le : T.card ≤ Tdisc.card + Tlc1.card + Tlc2.card + TU0.card + Treg.card := by
      have := Finset.card_le_card hcover
      have u1 := Finset.card_union_le (Tdisc ∪ Tlc1 ∪ Tlc2 ∪ TU0) Treg
      have u2 := Finset.card_union_le (Tdisc ∪ Tlc1 ∪ Tlc2) TU0
      have u3 := Finset.card_union_le (Tdisc ∪ Tlc1) Tlc2
      have u4 := Finset.card_union_le Tdisc Tlc1
      omega
    have hdisc_ne : disc ≠ 0 := fun h0 => hdisc_ev (by rw [show Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1) = disc from rfl, h0, map_zero])
    have hlc1_ne : lc1 ≠ 0 := fun h0 => hlc1_ev (by rw [show (gSpec c G).leadingCoeff = lc1 from rfl, h0, map_zero])
    have hB_disc := zeroSeed_ode2_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (D := 2 * a * s) (by nlinarith) (dropY2 disc)
      (dropY2_ne_zero disc hdisc_ne hdisc_d2)
      ((dropY2_totalDegree_le disc).trans (hdisc_tot.trans (Nat.sub_le _ _)))
      (fun γ hγ => by
        rw [dropY2_aeval disc hdisc_d2 (atX (F.scalar γ)) (atX (F.scalar γ).derivative) (atX (hasse2 (F.scalar γ)))]
        exact (Finset.mem_filter.mp hγ).2)
    have hB_lc1 := zeroSeed_ode2_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (D := a) (by change a < 2130706433; omega) (dropY2 lc1)
      (dropY2_ne_zero lc1 hlc1_ne hlc1_d2)
      ((dropY2_totalDegree_le lc1).trans hlc1_tot)
      (fun γ hγ => by
        rw [dropY2_aeval lc1 hlc1_d2 (atX (F.scalar γ)) (atX (F.scalar γ).derivative) (atX (hasse2 (F.scalar γ)))]
        exact (Finset.mem_filter.mp hγ).2)
    have hB_lc2 := separant_zero_card_le_gen F ((Finset.filter_subset _ T).trans sub) hhi
      ha2 ha7 hs1 hs30 (by omega : 0 < a + 2 * 1) hprime hslope hjet hseed
      lc2 hlc2_tot hlc2_d2 hlc2_ev
      (fun γ hγ => hzeros γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hB_U0 : TU0.card ≤ (2 * a - 1) * s := by
      have hinj : Set.InjOn (fun γ => atX (F.scalar γ)) (TU0 : Set K) := fun γ₁ h₁ γ₂ h₂ h =>
        F.distinct (sub (Finset.mem_filter.mp h₁).1) (sub (Finset.mem_filter.mp h₂).1)
          (K1_14_3.scalar_atX_injective h)
      have hsub_r : TU0.image (fun γ => atX (F.scalar γ)) ⊆ U₀.roots.toFinset := by
        intro x hx
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hU0_ne]
        exact (Finset.mem_filter.mp hγ).2
      calc TU0.card = (TU0.image (fun γ => atX (F.scalar γ))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ U₀.roots.toFinset.card := Finset.card_le_card hsub_r
        _ ≤ U₀.roots.card := Multiset.toFinset_card_le _
        _ ≤ U₀.natDegree := Polynomial.card_roots' U₀
        _ ≤ (2 * a - 1) * s := hU0_deg
    have hRc_K : ∀ e ∈ (liftFX3 Rc).support, e 1 + 3 * e 2 ≤ (2 * a + 2) * s := by
      intro e he
      have heR : e ∈ Rc.support := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.mp he (by
          dsimp only [liftFX3]
          rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
      have htot : e 0 + e 1 + e 2 ≤ 2 * a * s := by
        have := (MvPolynomial.le_totalDegree heR).trans hRc_tot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
      have hd2 : e 2 ≤ s := (le_degOf_mem 2 heR).trans hRc_d2
      nlinarith
    have hcleared_Rc : clearedSubstGen G ((2 * a + 2) * s) (liftFX3 Rc) = 0 := by
      apply IsFractionRing.injective (Eqn (Fin 2) FX) K0
      rw [algebraMap_clearedSubstGen G ((2 * a + 2) * s) (liftFX3 Rc) hG1_ne hRc_K,
        substEval2_liftFX3, hRc_eval, mul_zero, map_zero]
    have hA_deg : (specEqn c (G.coeff 1)).natDegree ≤ a - 1 :=
      Polynomial.natDegree_map_le.trans hG1_deg
    have hB_deg : (specEqn c (-G.coeff 0)).natDegree ≤ (a - 1) + 1 :=
      Polynomial.natDegree_map_le.trans (by rw [Polynomial.natDegree_neg]; omega)
    have hcap_spec (P : K1_14.Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) :
        Research6966.NonlinearMarkDegrees.cap (fun _ => 1) s (specEqn c P) := by
      intro i
      rw [MvPolynomial.mem_restrictWeightAtMost]
      intro d hd
      change d.sum (fun _ k => k * 1) ≤ s
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one, mul_one]
      have hcoeff : (specEqn c P).coeff i = specSeed c (P.coeff i) := Polynomial.coeff_map _ _
      rw [hcoeff] at hd
      by_contra hgt
      apply MvPolynomial.mem_support_iff.mp hd
      conv_lhs => rw [(P.coeff i).as_sum, map_sum, MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero; intro e he
      have he_le : e 0 ≤ s := by
        have := (MvPolynomial.le_totalDegree he).trans (hP i)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this; omega
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
      have h0s : specSeed c (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [specSeed]
      have h1s : specSeed c (MvPolynomial.X 1) = MvPolynomial.C (c : FX) := by simp [specSeed]
      have hCs : specSeed c (MvPolynomial.C ((P.coeff i).coeff e)) =
          MvPolynomial.C ((P.coeff i).coeff e) := by simp [specSeed]
      rw [map_mul, map_mul, map_pow, map_pow, hCs, h0s, h1s]
      have hmon : MvPolynomial.C ((P.coeff i).coeff e) * (MvPolynomial.X (0 : Fin 1) ^ e 0 *
            MvPolynomial.C (c : FX) ^ e 1) =
          MvPolynomial.monomial (Finsupp.single 0 (e 0)) (((P.coeff i).coeff e) * (c : FX) ^ e 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_one]
        simp only [Finsupp.single_eq_same, map_mul, map_pow]; ring
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have h0 : e 0 = d 0 := by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq
      omega
    have hseed' := (seedDegree_le G s).mp hseed
    have hA_z := hcap_spec (G.coeff 1) (hseed' 1)
    have hB_z := hcap_spec (-G.coeff 0) (fun k => by
      rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]; exact hseed' 0 k)
    have hphantom : ∀ γ ∈ Treg, ∃ u : Kbar,
        polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0 ∧
        evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) *
            algebraMap FX Kbar (atX (F.scalar γ).derivative) =
          evalKbar u (F.scalar γ) (specEqn c (-G.coeff 0)) ∧
        evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) ≠ 0 := by
      intro γ hγ
      obtain ⟨hmem, hG1_nz, hdisc_nz, hlc1_nz, hlc2_nz, hU0_nz⟩ := Finset.mem_filter.mp hγ
      have hRc_zero : ev3 γ Rc = 0 := by
        have hev := evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hmem)
          ((2 * a + 2) * s) (liftFX3 Rc) hRc_K
        rw [hcleared_Rc, map_zero, evalJet2_liftFX3] at hev
        have h2ne : (2 : FX) ≠ 0 := by
          have : CharP FX p := charP_FX
          intro h; have hd := (CharP.cast_eq_zero_iff FX p 2).mp (by simpa using h)
          exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
        have hfac_ne : (2 * evaluate (NativeSurfaceCount.label (M.label γ))
            (atX (F.scalar γ)) (G.coeff 1)) ^ ((2 * a + 2) * s) ≠ 0 :=
          pow_ne_zero _ (mul_ne_zero h2ne hG1_nz)
        exact (mul_eq_zero.mp hev.symm).resolve_left hfac_ne
      let fS : Polynomial FX := (gSpec c G).map (ev3 γ)
      let hS : Polynomial FX := (gSpecDeriv c G).map (ev3 γ)
      have hfS_deg : fS.natDegree = m :=
        le_antisymm (Polynomial.natDegree_map_le.trans (le_of_eq hgC_deg))
          (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, ← hgC_deg]; exact hlc1_nz))
      have hhS_deg : hS.natDegree = n :=
        le_antisymm (Polynomial.natDegree_map_le.trans (le_of_eq hgC'_deg))
          (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, ← hgC'_deg]; exact hlc2_nz))
      have hres_zero : Polynomial.resultant fS hS = 0 := by
        rw [hfS_deg, hhS_deg]
        dsimp only [fS, hS]
        rw [Polynomial.resultant_map_map]
        exact hRc_zero
      have hnot_cop : ¬ IsCoprime fS hS := fun hcop =>
        Polynomial.resultant_ne_zero fS hS hcop hres_zero
      let q : Polynomial FX := EuclideanDomain.gcd fS hS
      have hq_nu : ¬ IsUnit q := fun hu => hnot_cop (by
        let a' := EuclideanDomain.gcdA fS hS
        let b' := EuclideanDomain.gcdB fS hS
        have hab : q = fS * a' + hS * b' := EuclideanDomain.gcd_eq_gcd_ab fS hS
        let hq_inv := hu.unit⁻¹
        refine ⟨a' * (hq_inv : Polynomial FX), b' * (hq_inv : Polynomial FX), ?_⟩
        calc a' * (hq_inv : Polynomial FX) * fS + b' * (hq_inv : Polynomial FX) * hS
            = (fS * a' + hS * b') * (hq_inv : Polynomial FX) := by ring
          _ = q * (hq_inv : Polynomial FX) := by rw [← hab]
          _ = 1 := by rw [← hu.unit_spec]; exact_mod_cast hu.unit.mul_inv)
      have hq_ne : q ≠ 0 := by
        intro h0
        have hf0 : fS = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
        have : m = 0 := by rw [← hfS_deg, hf0, Polynomial.natDegree_zero]
        omega
      have hq_deg_pos : 0 < q.natDegree := by
        by_contra h0
        have hdeg0 : q.natDegree = 0 := by omega
        apply hq_nu
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (IsUnit.mk0 (q.coeff 0) (fun hc => hq_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))).map Polynomial.C
      have hq_map_deg : (q.map (algebraMap FX Kbar)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap FX Kbar).injective,
          Polynomial.degree_eq_natDegree hq_ne]
        exact_mod_cast (show q.natDegree ≠ 0 by omega)
      obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root (q.map (algebraMap FX Kbar)) hq_map_deg
      have hu_q : Polynomial.aeval u q = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hu_root
      have hu_f : Polynomial.aeval u fS = 0 := by
        obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left fS hS
        rw [hr, map_mul, hu_q, zero_mul]
      have hu_h : Polynomial.aeval u hS = 0 := by
        obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right fS hS
        rw [hr, map_mul, hu_q, zero_mul]
      have hu_sep : Polynomial.aeval u fS.derivative ≠ 0 := by
        intro hfd0
        have hres_fd : Polynomial.resultant fS fS.derivative m (m - 1) ≠ 0 := by
          dsimp only [fS]
          rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
          exact hdisc_nz
        obtain ⟨a', b', _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
          (m := m) (n := m - 1) fS fS.derivative (le_of_eq hfS_deg)
          ((Polynomial.natDegree_derivative_le fS).trans (by omega)) (Or.inl (by omega))
        have hev := congrArg (Polynomial.aeval u) hbez
        rw [map_add, map_mul, map_mul, hu_f, hfd0, zero_mul, zero_mul, add_zero,
          Polynomial.aeval_C] at hev
        exact hres_fd ((algebraMap FX Kbar).injective (hev.symm.trans (map_zero _).symm))
      have hμd : polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0 :=
        minpoly_deriv_zero_of_dvd_deriv fS u hu_f
          (by rw [polyCoeffDeriv_gSpec c G (F.scalar γ)]; exact hu_h) hu_sep
      have hfS_eq : evalKbar u (F.scalar γ) (specEqn c (G.coeff 0)) +
          evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) *
            algebraMap FX Kbar (atX (F.scalar γ).derivative) = 0 := by
        have h := hu_f
        dsimp only [fS, gSpec] at h
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          map_add, map_mul, Polynomial.aeval_C, evalKbar_eq1ToR3, evalKbar_eq1ToR3] at h
        have hX1 : ev3 γ (MvPolynomial.X 1) = atX (F.scalar γ).derivative := by simp [ev3]
        rw [hX1] at h
        exact h
      have hlaw_u : evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) *
            algebraMap FX Kbar (atX (F.scalar γ).derivative) =
          evalKbar u (F.scalar γ) (specEqn c (-G.coeff 0)) := by
        rw [map_neg, map_neg]
        linear_combination hfS_eq
      have hA_nz : evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) ≠ 0 := by
        intro hA0
        have hB0 : evalKbar u (F.scalar γ) (specEqn c (G.coeff 0)) = 0 := by
          rw [hA0, zero_mul, add_zero] at hfS_eq; exact hfS_eq
        obtain ⟨pa, pb, hcomb⟩ := hU0_comb
        have hm := congrArg (Polynomial.aeval u) (congrArg (Polynomial.map (ev3 γ)) hcomb)
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          map_add, map_mul, Polynomial.aeval_C] at hm
        rw [evalKbar_eq1ToR3, evalKbar_eq1ToR3, hB0, hA0, mul_zero, mul_zero, add_zero] at hm
        have hev_U0 : ev3 γ (U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = U₀.eval (atX (F.scalar γ)) := by
          suffices ∀ Q : Polynomial FX,
              ev3 γ (Q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = Q.eval (atX (F.scalar γ)) from this U₀
          intro Q
          induction Q using Polynomial.induction_on' with
          | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, Polynomial.eval_add, hp, hq]
          | monomial k v =>
            rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow]
            simp [ev3]
        rw [hev_U0] at hm
        exact hU0_nz ((algebraMap FX Kbar).injective (hm.symm.trans (map_zero _).symm))
      exact ⟨u, hμd, hlaw_u, hA_nz⟩
    have hB_reg := phantom_oneSeed_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (by omega : 1 ≤ a - 1) hs1 (specEqn c (G.coeff 1)) (specEqn c (-G.coeff 0))
      hA_deg hB_deg hA_z hB_z hphantom
    have hcardQ : (T.card : ℚ) ≤ (Tdisc.card : ℚ) + (Tlc1.card : ℚ) + (Tlc2.card : ℚ) +
        (TU0.card : ℚ) + (Treg.card : ℚ) := by exact_mod_cast hcard_le
    have hU0Q : (TU0.card : ℚ) ≤ (((2 * a - 1) * s : ℕ) : ℚ) := by exact_mod_cast hB_U0
    have hconst : ((2 * (2 * a * s) ^ 2 : ℕ) : ℚ) + ((2 * a ^ 2 : ℕ) : ℚ) +
        (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) + (((2 * a - 1) * s : ℕ) : ℚ) =
        (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) := by
      push_cast; ring
    have hR1 : (((2 * a * s) ^ 2 : ℕ) : ℚ) + ((a ^ 2 : ℕ) : ℚ) =
        ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) := by push_cast; ring
    have hR2 : ((((a - 1) * (a + 2 * 1) + a) * s ^ 2 + 2 * ((a + 2 * 1) * s) * (a - 1) * s : ℕ) : ℚ) +
        ((2 * (a - 1) * s : ℕ) : ℚ) ≤
        ((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ) := by
      exact_mod_cast (show ((a - 1) * (a + 2 * 1) + a) * s ^ 2 + 2 * ((a + 2 * 1) * s) * (a - 1) * s +
          2 * (a - 1) * s ≤ ((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 by
        have hlin : (a - 1) * (a + 2) + a + 2 * (a + 2) * (a - 1) ≤ (a - 1) * (3 * a + 6) + a := by nlinarith
        have hmul := Nat.mul_le_mul_right (s ^ 2) hlin
        have heq1 : ((a - 1) * (a + 2 * 1) + a) * s ^ 2 + 2 * ((a + 2 * 1) * s) * (a - 1) * s =
            ((a - 1) * (a + 2) + a + 2 * (a + 2) * (a - 1)) * s ^ 2 := by ring
        omega)
    change (Tdisc.card : ℚ) ≤ _ at hB_disc
    change (Tlc1.card : ℚ) ≤ _ at hB_lc1
    change (Tlc2.card : ℚ) ≤ _ at hB_lc2
    change (Treg.card : ℚ) ≤ _ at hB_reg
    nlinarith

/- Case B port from private recovery 663bbe6f and the Apache-2.0 gunjoh001
   proof at d4f404e5, Yukon submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
   The smaller escape set and residual estimate follow the earlier
   campaign's math_7_unified. -/
/-- The part of the Jacobian-zero split paid without the auxiliary equation. -/
def residual93 (a s : ℕ) : ℕ :=
  (2*a-1)*s + (2+390620)*((2*a*s)^2+a^2) + 390620^2*(2*(a-1)*s+a^3)

private theorem residual_bound93 {a s n x y z : ℕ}
    (hx : x ≤ (2*a-1)*s + 2*((2*a*s)^2+a^2))
    (hy : y ≤ (2*a*s)^2+a^2) (hz : z ≤ 2*(a-1)*s+a^3)
    (count : (n : ℚ) ≤ (x : ℚ) + y * MarkedAdaptive.price (Fintype.card I) 133740 179506 +
      z * MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2) :
    n ≤ residual93 a s := by
  have cards : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  have upper : MarkedAdaptive.price (Fintype.card I) 133740 179506 ≤ (390620 : ℚ) := by
    rw [cards]
    decide +kernel
  have low : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    rw [cards]
    decide +kernel
  have a1 : (x : ℚ) ≤ (((2*a-1)*s + 2*((2*a*s)^2+a^2) : ℕ) : ℚ) := by exact_mod_cast hx
  have a2 : (y : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 ≤
      (((2*a*s)^2+a^2 : ℕ) : ℚ)*390620 :=
    mul_le_mul (by exact_mod_cast hy) upper low (Nat.cast_nonneg _)
  have a3 : (z : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 ≤
      ((2*(a-1)*s+a^3 : ℕ) : ℚ)*390620^2 :=
    mul_le_mul (by exact_mod_cast hz) (pow_le_pow_left₀ low upper _) (sq_nonneg _) (Nat.cast_nonneg _)
  have bound : (n : ℚ) ≤ (residual93 a s : ℚ) := by
    refine count.trans ((add_le_add (add_le_add a1 a2) a3).trans_eq ?_)
    unfold residual93
    push_cast
    ring
  exact_mod_cast bound

open Finset (card_image_of_injOn card_le_card card_union_le empty_subset filter_subset
  mem_filter mem_image mem_sdiff mem_union sdiff_empty)

private theorem complementary93 (T : Finset K) (P : K → Prop) [DecidablePred P] :
    T \ T.filter P = T.filter (fun z => ¬ P z) := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  tauto

set_option maxHeartbeats 10500000 in
theorem caseB_equation93 {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ) (hhi : M.overhead.toNat ≤ 2669)
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 74)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s) (hjac : jacDet G = 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ T₀ ⊆ T, ∃ H : K1_14.Equation, H ≠ 0 ∧
      H.natDegree ≤ a + (a-1)*(a+2) ∧ (∀ i, (H.coeff i).totalDegree ≤ (a+2)*s) ∧
      (∀ γ ∈ T₀, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0) ∧
      (T \ T₀).card ≤ residual93 a s := by
  classical
  have hs_bound : 4 * s ^ 2 + 2 * a * s < p := by
    change 4 * s ^ 2 + 2 * a * s < 2130706433; nlinarith
  have ha1_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hG1_ne : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  have hG1_deg : (G.coeff 1).natDegree ≤ a - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    by_contra hne; have := (jetDegree_le G a).mp (le_of_eq hjet) 1 k hne; omega
  have hG0_deg : (G.coeff 0).natDegree ≤ a := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    by_contra hne; have := (jetDegree_le G a).mp (le_of_eq hjet) 0 k hne; omega
  have hdeg_mark (γ : K) (hγ : γ ∈ T) : (F.scalar γ).natDegree ≤ 133740 := by
    rcases (F.mark γ (sub hγ)).scalar_degree with h0 | hle
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      cases hm : M.overhead with
      | ofNat n =>
        rw [hm] at hhi hle; simp at hhi
        change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + (n : ℤ) at hle; omega
      | negSucc n => rw [hm] at hle; omega
  have hlaw (γ : K) (hγ : γ ∈ T) :
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) *
        atX (F.scalar γ).derivative =
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (-G.coeff 0) := by
    simpa only [Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
      NativeLostCurve.seed, NativeSurfaceCount.label] using
      Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ)
  have hR_ge1 : (1 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
    rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; norm_num
  have hRnn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 := by linarith
  have hR2nn : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := sq_nonneg _
  rcases degenerate_tight_of_jacDet_eq_zero_gen ha2 hs1 hs_bound hprime hslope (le_of_eq hjet) hseed hjac with
    ⟨h0, h1⟩ | ⟨j, h0, h1⟩ | ⟨Q₀, hQ_ne, hQ_tot, hQ_d2_pos, hQ_d2_le, hQ_eval, hS_ne⟩ |
    ⟨c, m, n, U₀, hm1, hms, hn1, hns, hgC_deg, hgC'_deg, hRc_tot, hRc_d2, hRc_eval,
      hlc1_tot, hlc1_d2, hlc1_ev, hlc2_tot, hlc2_d2, hlc2_ev, hdisc_tot, hdisc_d2, hdisc_ev,
      hU0_ne, hU0_deg, hU0_comb⟩
  · -- Branch 1: `zeroSeeds`
    let bad := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0
    let good := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) ≠ 0
    have hsplit : T.card = bad.card + good.card := (T.card_filter_add_card_filter_not _).symm
    have hbad : bad.card ≤ a - 1 :=
      (ZeroSeeds.roots F ((Finset.filter_subset _ T).trans sub) (G.coeff 1) hG1_ne h1
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)).trans hG1_deg
    have hgood : (good.card : ℚ) ≤ ((a - 1 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133740 179506 := by
      have hneg0 : (-G.coeff 0).natDegree ≤ (a - 1) + 1 := by
        rw [Polynomial.natDegree_neg]; exact hG0_deg.trans (by omega)
      have hneg0_z : ∀ k, ((-G.coeff 0).coeff k).totalDegree = 0 := fun k => by
        rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]; exact h0 k
      simpa using ZeroSeeds.lineAt F ((Finset.filter_subset _ T).trans sub)
        (by omega : 0 < a - 1) (by omega : 0 < 133740) (by omega : 133740 < 179506)
        (by change 133740 < 2130706433; omega)
        (by rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide)
        (G.coeff 1) (-G.coeff 0) hG1_deg hneg0 h1 hneg0_z
        (fun γ hγ => hdeg_mark γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => ⟨hlaw γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩)

    refine ⟨∅,empty_subset _,1,one_ne_zero,by simp,?_,by simp,?_⟩
    · intro i
      rw [Polynomial.coeff_one]
      split <;> simp only [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero, Nat.zero_le]
    simp only [sdiff_empty]
    apply residual_bound93 (a := a) (s := s) (x := a-1) (y := a-1) (z := 0)
    · have base : a-1 ≤ 2*a-1 := by omega
      exact (base.trans (Nat.le_mul_of_pos_right _ hs1)).trans (Nat.le_add_right _ _)
    · have square : a ≤ a^2 := by
        simpa [pow_two] using Nat.le_mul_of_pos_right a (show 0 < a by omega)
      omega
    · positivity
    have q : (bad.card : ℚ) ≤ ((a-1 : ℕ) : ℚ) := by exact_mod_cast hbad
    rw [hsplit,Nat.cast_add]
    simpa only [Nat.cast_zero,zero_mul,add_zero] using add_le_add q hgood
  · -- Branch 2: `oneSeed j`
    let bad := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0
    let good := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) ≠ 0
    have hsplit : T.card = bad.card + good.card := (T.card_filter_add_card_filter_not _).symm
    have hgood : (good.card : ℚ) ≤ ((2 * (a - 1) * s : ℕ) : ℚ) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 := by
      let param (γ : K) (k : Fin 2) : FX :=
        if k = j then NativeSurfaceCount.label (M.label γ) j else 0
      have hfixed (γ : K) (k : Fin 2) : Differential.deriv (param γ k) = 0 := by
        dsimp only [param]; split_ifs
        · exact NativeSurfaceCount.label_fixed (M.label γ) j
        · exact map_zero _
      have heval_eq (P : Eqn (Fin 2) FX) (hsupp : ∀ k, ∀ l : Fin 2, l ≠ j → (P.coeff k).degreeOf l = 0)
          (γ : K) (y : FX) :
          evaluate (param γ) y P = evaluate (NativeSurfaceCount.label (M.label γ)) y P := by
        unfold evaluate
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
        apply Finset.sum_congr rfl; intro k _
        apply congrArg (· * y ^ k)
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
        apply Finset.sum_congr rfl; intro m hm
        apply congrArg ((P.coeff k).coeff m * ·)
        apply Finset.prod_congr rfl; intro l _
        by_cases hlj : l = j
        · subst hlj; simp [param]
        · have hml : m l = 0 := by
            have hle := le_degOf_mem l hm; have := hsupp k l hlj; omega
          simp [hml]
      have hsupp1 : Research6969.OneSeed.supportedOn j (G.coeff 1) := by
        intro k l hlj
        have hl : l = 1 - j := by fin_cases j <;> fin_cases l <;> first | rfl | exact (hlj rfl).elim
        subst hl; exact h1 k
      have hsupp0 : Research6969.OneSeed.supportedOn j (-G.coeff 0) := by
        intro k l hlj
        have hl : l = 1 - j := by fin_cases j <;> fin_cases l <;> first | rfl | exact (hlj rfl).elim
        subst hl; rw [Polynomial.coeff_neg, MvPolynomial.degreeOf_neg]; exact h0 k
      let H : Eqn (Fin 2) FX := Polynomial.C (MvPolynomial.X (1 - j))
      have hnot_supp : ¬ Research6969.OneSeed.supportedOn j H := by
        intro hs; have hne_j : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
        have hdeg := hs 0 (1 - j) hne_j; simp [H] at hdeg
      have hH_ne : H ≠ 0 := by simp [H]
      have hH_deg : H.natDegree ≤ 0 := by simp [H]
      have hH_z (k : ℕ) : (H.coeff k).degreeOf j ≤ 0 := by
        cases k with
        | zero =>
          have hne_j : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
          simp [H, MvPolynomial.degreeOf_X, hne_j.symm]
        | succ k => simp [H]
      have hH_on (γ : K) (_ : γ ∈ good) : evaluate (param γ) (atX (F.scalar γ)) H = 0 := by
        have hne_j : (1 - j : Fin 2) ≠ j := by fin_cases j <;> decide
        simp [H, evaluate, param, hne_j]
      have hposI : 179506 ≤ Fintype.card I := by
        rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
      have hseed' := (seedDegree_le G s).mp hseed
      have hbound := OneSeed.native_at F ((Finset.filter_subset _ T).trans sub) param hfixed j
        (by omega : 0 < a - 1) (by omega : 0 < s) (by omega : 0 < 133740)
        (by omega : 133740 < 179506) hposI (by change 133740 < 2130706433; omega)
        (G.coeff 1) (-G.coeff 0) H hG1_deg (by rw [Polynomial.natDegree_neg]; omega) hsupp1 hsupp0
        (fun k => (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hseed' 1 k))
        (fun k => by
          rw [Polynomial.coeff_neg, MvPolynomial.degreeOf_neg]
          exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hseed' 0 k))
        hH_ne hH_deg hH_z
        (fun γ hγ => hdeg_mark γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          rw [heval_eq (G.coeff 1) hsupp1, heval_eq (-G.coeff 0) hsupp0]
          exact hlaw γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          rw [heval_eq (G.coeff 1) hsupp1]; exact (Finset.mem_filter.mp hγ).2)
        hH_on
      simpa [hnot_supp] using hbound

    obtain ⟨H,hn,hd,hw,hon⟩ := separant_equation93
      (T := bad) (D := 1) (d2 := 0) F ha2 (by decide) hprime hslope hjet.le hseed
      (1 : MvPolynomial (Fin 3) FX) (by simp) (by simp) (by simp [evalQ0])
      (fun γ hγ => hzeros γ (mem_filter.mp hγ).1) (fun γ hγ => Or.inl (mem_filter.mp hγ).2)
    refine ⟨bad,filter_subset _ _,H,hn,hd.trans (by
      have d := Nat.mul_le_mul_left (a-1) (show 1 ≤ a+2 by omega)
      simp at d ⊢; omega),fun i => (hw i).trans (Nat.mul_le_mul_right s (by omega)),hon,?_⟩
    have eq : T \ bad = good := complementary93 T _
    rw [eq]
    apply residual_bound93 (a := a) (s := s) (x := 0) (y := 0) (z := 2*(a-1)*s)
    · positivity
    · positivity
    · omega
    simpa using hgood
  · -- Branch 3: `tinyCurve Q₀` (`deg Q₀ ≤ a`, `deg_{y₂} Q₀ = 1`)
    let S₀ : MvPolynomial (Fin 3) FX := MvPolynomial.pderiv 2 Q₀
    let Tsep := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))] S₀ = 0
    let Treg := T.filter fun γ =>
      ¬ (evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
         MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
           atX (hasse2 (F.scalar γ))] S₀ = 0)
    have hsplit : T.card = Tsep.card + Treg.card := (T.card_filter_add_card_filter_not _).symm
    have hS_tot : S₀.totalDegree ≤ a - 1 := (totalDegree_pderiv_le 2 Q₀).trans (by omega)
    have hS_d2 : S₀.degreeOf 2 ≤ 0 := by
      have hlt : S₀.degreeOf 2 < Q₀.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hQ_d2_pos]
        intro e he
        have hne : Q₀.coeff (e + Finsupp.single 2 1) ≠ 0 := by
          intro h0
          exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
        have hle := le_degOf_mem 2 (MvPolynomial.mem_support_iff.mpr hne)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      omega
    have hQ_K : ∀ e ∈ (liftFX3 Q₀).support, e 1 + 3 * e 2 ≤ a + 2 := by
      intro e he
      have heQ : e ∈ Q₀.support := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.mp he (by
          dsimp only [liftFX3]
          rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
      have htot : e 0 + e 1 + e 2 ≤ a := by
        have := (MvPolynomial.le_totalDegree heQ).trans hQ_tot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
      have hd2 : e 2 ≤ 1 := (le_degOf_mem 2 heQ).trans hQ_d2_le
      omega
    have hcleared_zero : clearedSubstGen G (a + 2) (liftFX3 Q₀) = 0 := by
      apply IsFractionRing.injective (Eqn (Fin 2) FX) K0
      rw [algebraMap_clearedSubstGen G (a + 2) (liftFX3 Q₀) hG1_ne hQ_K,
        substEval2_liftFX3, hQ_eval, mul_zero, map_zero]
    have hQ_on_reg : ∀ γ ∈ Treg,
        MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
          atX (hasse2 (F.scalar γ))] Q₀ = 0 := by
      intro γ hγ
      have hmem := (Finset.mem_filter.mp hγ).1
      have hnot := (Finset.mem_filter.mp hγ).2
      push Not at hnot
      have hev := evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hmem)
        (a + 2) (liftFX3 Q₀) hQ_K
      rw [hcleared_zero, map_zero, evalJet2_liftFX3] at hev
      have h2ne : (2 : FX) ≠ 0 := by
        have : CharP FX p := charP_FX
        intro h; have hd := (CharP.cast_eq_zero_iff FX p 2).mp (by simpa using h)
        exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
      have hfac_ne : (2 * evaluate (NativeSurfaceCount.label (M.label γ))
          (atX (F.scalar γ)) (G.coeff 1)) ^ (a + 2) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero h2ne hnot.1)
      exact (mul_eq_zero.mp hev.symm).resolve_left hfac_ne
    have hS_on_reg : ∀ γ ∈ Treg,
        MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
          atX (hasse2 (F.scalar γ))] S₀ ≠ 0 := by
      intro γ hγ
      have hnot := (Finset.mem_filter.mp hγ).2; push Not at hnot; exact hnot.2
    have hreg_bound := regular_curve_card_le (T := Treg) (D₀ := a) F ((Finset.filter_subset _ T).trans sub) hhi
      (by omega : 1 ≤ a) Q₀ hQ_ne hQ_tot hQ_on_reg hS_on_reg

    obtain ⟨H,hn,hd,hw,hon⟩ := separant_equation93
      (T := Tsep) (D := a-1) (d2 := 0) F ha2 (by omega) hprime hslope hjet.le hseed S₀ hS_tot hS_d2 hS_ne
      (fun γ hγ => hzeros γ (mem_filter.mp hγ).1) (fun γ hγ => (mem_filter.mp hγ).2)
    refine ⟨Tsep,filter_subset _ _,H,hn,hd.trans (by
      have d := Nat.mul_le_mul_left (a-1) (show a-1 ≤ a+2 by omega)
      simp at d ⊢; omega),fun i => (hw i).trans (Nat.mul_le_mul_right s (by omega)),hon,?_⟩
    have eq : T \ Tsep = Treg := complementary93 T _
    rw [eq]
    apply residual_bound93 (a := a) (s := s) (x := 0) (y := 0) (z := a^3)
    · positivity
    · positivity
    · omega
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
    exact hreg_bound
  · -- Branch 4: `phantomOneSeed` with zero-seed `Fin 2` ODE bound on `Tdisc` & `Tlc1`!
    let Rc := Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n
    let lc1 := (gSpec c G).leadingCoeff
    let lc2 := (gSpecDeriv c G).leadingCoeff
    let disc := Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)
    let ev3 (γ : K) : MvPolynomial (Fin 3) FX →+* FX :=
      (MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))]).toRingHom
    let Tdisc := T.filter fun γ => ev3 γ disc = 0
    let Tlc1 := T.filter fun γ => ev3 γ lc1 = 0
    let Tlc2 := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      ev3 γ lc2 = 0
    let TU0 := T.filter fun γ => U₀.eval (atX (F.scalar γ)) = 0
    let Treg := T.filter fun γ =>
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) ≠ 0 ∧
      ev3 γ disc ≠ 0 ∧ ev3 γ lc1 ≠ 0 ∧ ev3 γ lc2 ≠ 0 ∧ U₀.eval (atX (F.scalar γ)) ≠ 0
    have hcover : T ⊆ Tdisc ∪ Tlc1 ∪ Tlc2 ∪ TU0 ∪ Treg := by
      intro γ hγ
      by_cases h1 : evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, Or.inl h1⟩)))
      by_cases h2 : ev3 γ disc = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h2⟩))))
      by_cases h3 : ev3 γ lc1 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h3⟩))))
      by_cases h4 : ev3 γ lc2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, Or.inr h4⟩)))
      by_cases h5 : U₀.eval (atX (F.scalar γ)) = 0
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h5⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h1, h2, h3, h4, h5⟩)
    have hcard_le : T.card ≤ Tdisc.card + Tlc1.card + Tlc2.card + TU0.card + Treg.card := by
      have := Finset.card_le_card hcover
      have u1 := Finset.card_union_le (Tdisc ∪ Tlc1 ∪ Tlc2 ∪ TU0) Treg
      have u2 := Finset.card_union_le (Tdisc ∪ Tlc1 ∪ Tlc2) TU0
      have u3 := Finset.card_union_le (Tdisc ∪ Tlc1) Tlc2
      have u4 := Finset.card_union_le Tdisc Tlc1
      omega
    have hdisc_ne : disc ≠ 0 := fun h0 => hdisc_ev (by rw [show Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1) = disc from rfl, h0, map_zero])
    have hlc1_ne : lc1 ≠ 0 := fun h0 => hlc1_ev (by rw [show (gSpec c G).leadingCoeff = lc1 from rfl, h0, map_zero])
    have hB_disc := zeroSeed_ode2_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (D := 2 * a * s) (by nlinarith) (dropY2 disc)
      (dropY2_ne_zero disc hdisc_ne hdisc_d2)
      ((dropY2_totalDegree_le disc).trans (hdisc_tot.trans (Nat.sub_le _ _)))
      (fun γ hγ => by
        rw [dropY2_aeval disc hdisc_d2 (atX (F.scalar γ)) (atX (F.scalar γ).derivative) (atX (hasse2 (F.scalar γ)))]
        exact (Finset.mem_filter.mp hγ).2)
    have hB_lc1 := zeroSeed_ode2_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (D := a) (by change a < 2130706433; omega) (dropY2 lc1)
      (dropY2_ne_zero lc1 hlc1_ne hlc1_d2)
      ((dropY2_totalDegree_le lc1).trans hlc1_tot)
      (fun γ hγ => by
        rw [dropY2_aeval lc1 hlc1_d2 (atX (F.scalar γ)) (atX (F.scalar γ).derivative) (atX (hasse2 (F.scalar γ)))]
        exact (Finset.mem_filter.mp hγ).2)
    have hB_U0 : TU0.card ≤ (2 * a - 1) * s := by
      have hinj : Set.InjOn (fun γ => atX (F.scalar γ)) (TU0 : Set K) := fun γ₁ h₁ γ₂ h₂ h =>
        F.distinct (sub (Finset.mem_filter.mp h₁).1) (sub (Finset.mem_filter.mp h₂).1)
          (K1_14_3.scalar_atX_injective h)
      have hsub_r : TU0.image (fun γ => atX (F.scalar γ)) ⊆ U₀.roots.toFinset := by
        intro x hx
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hU0_ne]
        exact (Finset.mem_filter.mp hγ).2
      calc TU0.card = (TU0.image (fun γ => atX (F.scalar γ))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ U₀.roots.toFinset.card := Finset.card_le_card hsub_r
        _ ≤ U₀.roots.card := Multiset.toFinset_card_le _
        _ ≤ U₀.natDegree := Polynomial.card_roots' U₀
        _ ≤ (2 * a - 1) * s := hU0_deg
    have hRc_K : ∀ e ∈ (liftFX3 Rc).support, e 1 + 3 * e 2 ≤ (2 * a + 2) * s := by
      intro e he
      have heR : e ∈ Rc.support := by
        by_contra hnot
        exact MvPolynomial.mem_support_iff.mp he (by
          dsimp only [liftFX3]
          rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
      have htot : e 0 + e 1 + e 2 ≤ 2 * a * s := by
        have := (MvPolynomial.le_totalDegree heR).trans hRc_tot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
      have hd2 : e 2 ≤ s := (le_degOf_mem 2 heR).trans hRc_d2
      nlinarith
    have hcleared_Rc : clearedSubstGen G ((2 * a + 2) * s) (liftFX3 Rc) = 0 := by
      apply IsFractionRing.injective (Eqn (Fin 2) FX) K0
      rw [algebraMap_clearedSubstGen G ((2 * a + 2) * s) (liftFX3 Rc) hG1_ne hRc_K,
        substEval2_liftFX3, hRc_eval, mul_zero, map_zero]
    have hA_deg : (specEqn c (G.coeff 1)).natDegree ≤ a - 1 :=
      Polynomial.natDegree_map_le.trans hG1_deg
    have hB_deg : (specEqn c (-G.coeff 0)).natDegree ≤ (a - 1) + 1 :=
      Polynomial.natDegree_map_le.trans (by rw [Polynomial.natDegree_neg]; omega)
    have hcap_spec (P : K1_14.Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) :
        Research6966.NonlinearMarkDegrees.cap (fun _ => 1) s (specEqn c P) := by
      intro i
      rw [MvPolynomial.mem_restrictWeightAtMost]
      intro d hd
      change d.sum (fun _ k => k * 1) ≤ s
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one, mul_one]
      have hcoeff : (specEqn c P).coeff i = specSeed c (P.coeff i) := Polynomial.coeff_map _ _
      rw [hcoeff] at hd
      by_contra hgt
      apply MvPolynomial.mem_support_iff.mp hd
      conv_lhs => rw [(P.coeff i).as_sum, map_sum, MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero; intro e he
      have he_le : e 0 ≤ s := by
        have := (MvPolynomial.le_totalDegree he).trans (hP i)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this; omega
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
      have h0s : specSeed c (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [specSeed]
      have h1s : specSeed c (MvPolynomial.X 1) = MvPolynomial.C (c : FX) := by simp [specSeed]
      have hCs : specSeed c (MvPolynomial.C ((P.coeff i).coeff e)) =
          MvPolynomial.C ((P.coeff i).coeff e) := by simp [specSeed]
      rw [map_mul, map_mul, map_pow, map_pow, hCs, h0s, h1s]
      have hmon : MvPolynomial.C ((P.coeff i).coeff e) * (MvPolynomial.X (0 : Fin 1) ^ e 0 *
            MvPolynomial.C (c : FX) ^ e 1) =
          MvPolynomial.monomial (Finsupp.single 0 (e 0)) (((P.coeff i).coeff e) * (c : FX) ^ e 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_one]
        simp only [Finsupp.single_eq_same, map_mul, map_pow]; ring
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have h0 : e 0 = d 0 := by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq
      omega
    have hseed' := (seedDegree_le G s).mp hseed
    have hA_z := hcap_spec (G.coeff 1) (hseed' 1)
    have hB_z := hcap_spec (-G.coeff 0) (fun k => by
      rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]; exact hseed' 0 k)
    have hphantom : ∀ γ ∈ Treg, ∃ u : Kbar,
        polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0 ∧
        evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) *
            algebraMap FX Kbar (atX (F.scalar γ).derivative) =
          evalKbar u (F.scalar γ) (specEqn c (-G.coeff 0)) ∧
        evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) ≠ 0 := by
      intro γ hγ
      obtain ⟨hmem, hG1_nz, hdisc_nz, hlc1_nz, hlc2_nz, hU0_nz⟩ := Finset.mem_filter.mp hγ
      have hRc_zero : ev3 γ Rc = 0 := by
        have hev := evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hmem)
          ((2 * a + 2) * s) (liftFX3 Rc) hRc_K
        rw [hcleared_Rc, map_zero, evalJet2_liftFX3] at hev
        have h2ne : (2 : FX) ≠ 0 := by
          have : CharP FX p := charP_FX
          intro h; have hd := (CharP.cast_eq_zero_iff FX p 2).mp (by simpa using h)
          exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
        have hfac_ne : (2 * evaluate (NativeSurfaceCount.label (M.label γ))
            (atX (F.scalar γ)) (G.coeff 1)) ^ ((2 * a + 2) * s) ≠ 0 :=
          pow_ne_zero _ (mul_ne_zero h2ne hG1_nz)
        exact (mul_eq_zero.mp hev.symm).resolve_left hfac_ne
      let fS : Polynomial FX := (gSpec c G).map (ev3 γ)
      let hS : Polynomial FX := (gSpecDeriv c G).map (ev3 γ)
      have hfS_deg : fS.natDegree = m :=
        le_antisymm (Polynomial.natDegree_map_le.trans (le_of_eq hgC_deg))
          (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, ← hgC_deg]; exact hlc1_nz))
      have hhS_deg : hS.natDegree = n :=
        le_antisymm (Polynomial.natDegree_map_le.trans (le_of_eq hgC'_deg))
          (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, ← hgC'_deg]; exact hlc2_nz))
      have hres_zero : Polynomial.resultant fS hS = 0 := by
        rw [hfS_deg, hhS_deg]
        dsimp only [fS, hS]
        rw [Polynomial.resultant_map_map]
        exact hRc_zero
      have hnot_cop : ¬ IsCoprime fS hS := fun hcop =>
        Polynomial.resultant_ne_zero fS hS hcop hres_zero
      let q : Polynomial FX := EuclideanDomain.gcd fS hS
      have hq_nu : ¬ IsUnit q := fun hu => hnot_cop (by
        let a' := EuclideanDomain.gcdA fS hS
        let b' := EuclideanDomain.gcdB fS hS
        have hab : q = fS * a' + hS * b' := EuclideanDomain.gcd_eq_gcd_ab fS hS
        let hq_inv := hu.unit⁻¹
        refine ⟨a' * (hq_inv : Polynomial FX), b' * (hq_inv : Polynomial FX), ?_⟩
        calc a' * (hq_inv : Polynomial FX) * fS + b' * (hq_inv : Polynomial FX) * hS
            = (fS * a' + hS * b') * (hq_inv : Polynomial FX) := by ring
          _ = q * (hq_inv : Polynomial FX) := by rw [← hab]
          _ = 1 := by rw [← hu.unit_spec]; exact_mod_cast hu.unit.mul_inv)
      have hq_ne : q ≠ 0 := by
        intro h0
        have hf0 : fS = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
        have : m = 0 := by rw [← hfS_deg, hf0, Polynomial.natDegree_zero]
        omega
      have hq_deg_pos : 0 < q.natDegree := by
        by_contra h0
        have hdeg0 : q.natDegree = 0 := by omega
        apply hq_nu
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (IsUnit.mk0 (q.coeff 0) (fun hc => hq_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))).map Polynomial.C
      have hq_map_deg : (q.map (algebraMap FX Kbar)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap FX Kbar).injective,
          Polynomial.degree_eq_natDegree hq_ne]
        exact_mod_cast (show q.natDegree ≠ 0 by omega)
      obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root (q.map (algebraMap FX Kbar)) hq_map_deg
      have hu_q : Polynomial.aeval u q = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hu_root
      have hu_f : Polynomial.aeval u fS = 0 := by
        obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left fS hS
        rw [hr, map_mul, hu_q, zero_mul]
      have hu_h : Polynomial.aeval u hS = 0 := by
        obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right fS hS
        rw [hr, map_mul, hu_q, zero_mul]
      have hu_sep : Polynomial.aeval u fS.derivative ≠ 0 := by
        intro hfd0
        have hres_fd : Polynomial.resultant fS fS.derivative m (m - 1) ≠ 0 := by
          dsimp only [fS]
          rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
          exact hdisc_nz
        obtain ⟨a', b', _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
          (m := m) (n := m - 1) fS fS.derivative (le_of_eq hfS_deg)
          ((Polynomial.natDegree_derivative_le fS).trans (by omega)) (Or.inl (by omega))
        have hev := congrArg (Polynomial.aeval u) hbez
        rw [map_add, map_mul, map_mul, hu_f, hfd0, zero_mul, zero_mul, add_zero,
          Polynomial.aeval_C] at hev
        exact hres_fd ((algebraMap FX Kbar).injective (hev.symm.trans (map_zero _).symm))
      have hμd : polyCoeffDeriv fxRingDeriv (minpoly FX u) = 0 :=
        minpoly_deriv_zero_of_dvd_deriv fS u hu_f
          (by rw [polyCoeffDeriv_gSpec c G (F.scalar γ)]; exact hu_h) hu_sep
      have hfS_eq : evalKbar u (F.scalar γ) (specEqn c (G.coeff 0)) +
          evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) *
            algebraMap FX Kbar (atX (F.scalar γ).derivative) = 0 := by
        have h := hu_f
        dsimp only [fS, gSpec] at h
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          map_add, map_mul, Polynomial.aeval_C, evalKbar_eq1ToR3, evalKbar_eq1ToR3] at h
        have hX1 : ev3 γ (MvPolynomial.X 1) = atX (F.scalar γ).derivative := by simp [ev3]
        rw [hX1] at h
        exact h
      have hlaw_u : evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) *
            algebraMap FX Kbar (atX (F.scalar γ).derivative) =
          evalKbar u (F.scalar γ) (specEqn c (-G.coeff 0)) := by
        rw [map_neg, map_neg]
        linear_combination hfS_eq
      have hA_nz : evalKbar u (F.scalar γ) (specEqn c (G.coeff 1)) ≠ 0 := by
        intro hA0
        have hB0 : evalKbar u (F.scalar γ) (specEqn c (G.coeff 0)) = 0 := by
          rw [hA0, zero_mul, add_zero] at hfS_eq; exact hfS_eq
        obtain ⟨pa, pb, hcomb⟩ := hU0_comb
        have hm := congrArg (Polynomial.aeval u) (congrArg (Polynomial.map (ev3 γ)) hcomb)
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          map_add, map_mul, Polynomial.aeval_C] at hm
        rw [evalKbar_eq1ToR3, evalKbar_eq1ToR3, hB0, hA0, mul_zero, mul_zero, add_zero] at hm
        have hev_U0 : ev3 γ (U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = U₀.eval (atX (F.scalar γ)) := by
          suffices ∀ Q : Polynomial FX,
              ev3 γ (Q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = Q.eval (atX (F.scalar γ)) from this U₀
          intro Q
          induction Q using Polynomial.induction_on' with
          | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, Polynomial.eval_add, hp, hq]
          | monomial k v =>
            rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow]
            simp [ev3]
        rw [hev_U0] at hm
        exact hU0_nz ((algebraMap FX Kbar).injective (hm.symm.trans (map_zero _).symm))
      exact ⟨u, hμd, hlaw_u, hA_nz⟩
    have hB_reg := phantom_oneSeed_card_le F ((Finset.filter_subset _ T).trans sub) hhi
      (by omega : 1 ≤ a - 1) hs1 (specEqn c (G.coeff 1)) (specEqn c (-G.coeff 0))
      hA_deg hB_deg hA_z hB_z hphantom

    obtain ⟨H,hne,hdegree,hseed',hroot⟩ := separant_equation93
      (T := Tlc2) (D := a) (d2 := 1) F ha2 (by omega) hprime hslope hjet.le hseed
      lc2 hlc2_tot hlc2_d2 hlc2_ev
      (fun γ hγ => hzeros γ (mem_filter.mp hγ).1) (fun γ hγ => (mem_filter.mp hγ).2)
    refine ⟨Tlc2,filter_subset _ _,H,hne,?_,?_,hroot,?_⟩
    · simpa only [mul_one,add_comm a] using hdegree
    · simpa only [mul_one] using hseed'
    have outside : T \ Tlc2 ⊆ Tdisc ∪ Tlc1 ∪ TU0 ∪ Treg := by
      intro γ hγ
      have h := hcover (mem_sdiff.mp hγ).1
      have no := (mem_sdiff.mp hγ).2
      simp only [mem_union] at h ⊢
      rcases h with (((h|h)|h)|h)|h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact (no h).elim
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have card := card_le_card outside
    have b1 := card_union_le Tdisc Tlc1
    have b2 := card_union_le (Tdisc ∪ Tlc1) TU0
    have b3 := card_union_le (Tdisc ∪ Tlc1 ∪ TU0) Treg
    have total : (T \ Tlc2).card ≤ Tdisc.card + Tlc1.card + TU0.card + Treg.card := by omega
    have q : ((T \ Tlc2).card : ℚ) ≤ (Tdisc.card : ℚ) + Tlc1.card + TU0.card + Treg.card := by exact_mod_cast total
    have uq : (TU0.card : ℚ) ≤ (((2*a-1)*s : ℕ) : ℚ) := by exact_mod_cast hB_U0
    apply residual_bound93 (a := a) (s := s)
      (x := (2*a-1)*s+2*((2*a*s)^2+a^2)) (y := (2*a*s)^2+a^2) (z := 2*(a-1)*s)
      le_rfl le_rfl (Nat.le_add_right _ _)
    change (Tdisc.card : ℚ) ≤ _ at hB_disc
    change (Tlc1.card : ℚ) ≤ _ at hB_lc1
    change (Treg.card : ℚ) ≤ _ at hB_reg
    refine q.trans ((add_le_add (add_le_add (add_le_add hB_disc hB_lc1) uq) hB_reg).trans ?_)
    push_cast
    ring_nf <;> exact le_rfl

#print axioms caseB_equation93

#print axioms caseB_zero_card_le_gen
end
end Koala6993.Order2Small93
