import ProximityPrize.SubmissionLower.Band73_O2JacobianEscape

namespace Band74U

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# General-`a` Tight Case B Classification (`Order2_6972SmallEscape.lean`)

Generalizes `Koala6971.Order2.DegenerateCaseTight` and `degenerate_tight_of_jacDet_eq_zero`
from `jetDegree G ≤ 2` to arbitrary `2 ≤ a` (`jetDegree G ≤ a`).
-/

namespace Koala6974.Band74U.Order2Small

noncomputable section

open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Koala6971.Order2
open scoped Polynomial BigOperators Differential nonZeroDivisors
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

private theorem dZ_alg (i : Fin 2) (f : Equation) :
    dZ i (algebraMap Equation K0 f) = algebraMap Equation K0 (eqDZ i f) :=
  liftDerivFrac_alg (eqDZ i) f


private theorem le_degreeOf_of_mem_support {σ R : Type*} [CommSemiring R]
    (j : σ) {P : MvPolynomial σ R} {e : σ →₀ ℕ} (he : e ∈ P.support) :
    e j ≤ P.degreeOf j := by
  rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : σ →₀ ℕ => d j) he

private theorem degreeOf_eq_zero_iff_support {σ R : Type*} [CommSemiring R]
    (j : σ) (P : MvPolynomial σ R) :
    P.degreeOf j = 0 ↔ ∀ e ∈ P.support, e j = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  constructor
  · intro h e he; exact Nat.eq_zero_of_le_zero ((Finset.le_sup he).trans_eq h)
  · intro h; exact Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => le_of_eq (h e he))

private theorem coord_le_totalDegree {σ R : Type*} [Fintype σ] [CommSemiring R]
    (j : σ) {P : MvPolynomial σ R} {e : σ →₀ ℕ} (he : e ∈ P.support) :
    e j ≤ P.totalDegree := by
  have h1 : e j ≤ e.sum fun _ k => k := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact h1.trans (MvPolynomial.le_totalDegree he)

/-- Chain rule for `eval31 G` under `dZ 0` and `dZ 1`. -/
private theorem dZ0_eval31 (G : Jet) (Q : MvPolynomial (Fin 4) FX) :
    dZ 0 (eval31 G Q) =
      eval31 G (MvPolynomial.pderiv 1 Q) * dZ 0 (y1Star G) +
      eval31 G (MvPolynomial.pderiv 2 Q) * dZ 0 (y2Star G) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, (dZ 0).map_add, h₁, h₂]; ring
  | monomial e c =>
    have hmon (d : Fin 4 →₀ ℕ) (a : FX) :
        eval31 G (MvPolynomial.monomial d a) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a)) *
            (algebraMap Equation K0 Polynomial.X) ^ d 0 * (y1Star G) ^ d 1 *
            (y2Star G) ^ d 2 * (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) ^ d 3 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp [eval31, mul_assoc]
    have hdZ0_C (a : FX) : dZ 0 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a))) = 0 := by
      rw [dZ_alg, eqDZ_C, MvPolynomial.pderiv_C, map_zero, map_zero]
    have hdZ0_X : dZ 0 (algebraMap Equation K0 Polynomial.X) = 0 := by
      rw [dZ_alg, eqDZ_X, map_zero]
    have hdZ0_Z1 : dZ 0 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) = 0 := by
      rw [dZ_alg, eqDZ_C]
      simp [MvPolynomial.pderiv_X]
    have hpow (x : K0) (n : ℕ) : dZ 0 (x ^ n) = (n : K0) * x ^ (n - 1) * dZ 0 x :=
      (dZ 0).map_pow x n
    have hpd (j : Fin 4) :
        MvPolynomial.pderiv j (MvPolynomial.monomial e c) =
          if e j = 0 then 0
          else MvPolynomial.monomial (e - Finsupp.single j 1) (c * (e j : FX)) := by
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      by_cases h0 : e j = 0
      · rw [if_pos h0, MvPolynomial.coeff_zero]
        have hne : e ≠ d + Finsupp.single j 1 := by
          intro heq; have := congrArg (fun f : Fin 4 →₀ ℕ => f j) heq; simp [h0] at this
        simp [hne]
      · rw [if_neg h0, MvPolynomial.coeff_monomial]
        by_cases heq : e = d + Finsupp.single j 1
        · have heq' : e - Finsupp.single j 1 = d := by rw [heq]; simp
          have hval : e j = d j + 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f j) heq
          rw [if_pos heq, if_pos heq', hval]; simp [Nat.cast_add]
        · have hne' : e - Finsupp.single j 1 ≠ d := by
            intro h; apply heq; ext k
            by_cases hk : k = j
            · subst hk; have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h; simp at this ⊢; omega
            · have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h
              simp [Finsupp.single_eq_of_ne hk] at this ⊢; exact this
          simp [heq, hne']
    rw [hmon, hpd 1, hpd 2]
    simp only [(dZ 0).leibniz, hpow, hdZ0_C, hdZ0_X, hdZ0_Z1, mul_zero, zero_mul,
      add_zero, zero_add]
    split_ifs <;> simp [hmon, map_mul, map_natCast, *] <;> ring

private theorem dZ1_eval31 (G : Jet) (Q : MvPolynomial (Fin 4) FX) :
    dZ 1 (eval31 G Q) =
      eval31 G (MvPolynomial.pderiv 1 Q) * dZ 1 (y1Star G) +
      eval31 G (MvPolynomial.pderiv 2 Q) * dZ 1 (y2Star G) +
      eval31 G (MvPolynomial.pderiv 3 Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, (dZ 1).map_add, h₁, h₂]; ring
  | monomial e c =>
    have hmon (d : Fin 4 →₀ ℕ) (a : FX) :
        eval31 G (MvPolynomial.monomial d a) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a)) *
            (algebraMap Equation K0 Polynomial.X) ^ d 0 * (y1Star G) ^ d 1 *
            (y2Star G) ^ d 2 * (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) ^ d 3 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp [eval31, mul_assoc]
    have hdZ1_C (a : FX) : dZ 1 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a))) = 0 := by
      rw [dZ_alg, eqDZ_C, MvPolynomial.pderiv_C, map_zero, map_zero]
    have hdZ1_X : dZ 1 (algebraMap Equation K0 Polynomial.X) = 0 := by
      rw [dZ_alg, eqDZ_X, map_zero]
    have hdZ1_Z1 : dZ 1 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) = 1 := by
      rw [dZ_alg, eqDZ_C]
      simp [MvPolynomial.pderiv_X]
    have hpow (x : K0) (n : ℕ) : dZ 1 (x ^ n) = (n : K0) * x ^ (n - 1) * dZ 1 x :=
      (dZ 1).map_pow x n
    have hpd (j : Fin 4) :
        MvPolynomial.pderiv j (MvPolynomial.monomial e c) =
          if e j = 0 then 0
          else MvPolynomial.monomial (e - Finsupp.single j 1) (c * (e j : FX)) := by
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      by_cases h0 : e j = 0
      · rw [if_pos h0, MvPolynomial.coeff_zero]
        have hne : e ≠ d + Finsupp.single j 1 := by
          intro heq; have := congrArg (fun f : Fin 4 →₀ ℕ => f j) heq; simp [h0] at this
        simp [hne]
      · rw [if_neg h0, MvPolynomial.coeff_monomial]
        by_cases heq : e = d + Finsupp.single j 1
        · have heq' : e - Finsupp.single j 1 = d := by rw [heq]; simp
          have hval : e j = d j + 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f j) heq
          rw [if_pos heq, if_pos heq', hval]; simp [Nat.cast_add]
        · have hne' : e - Finsupp.single j 1 ≠ d := by
            intro h; apply heq; ext k
            by_cases hk : k = j
            · subst hk; have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h; simp at this ⊢; omega
            · have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h
              simp [Finsupp.single_eq_of_ne hk] at this ⊢; exact this
          simp [heq, hne']
    rw [hmon, hpd 1, hpd 2, hpd 3]
    simp only [(dZ 1).leibniz, hpow, hdZ1_C, hdZ1_X, hdZ1_Z1, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    split_ifs with h1 h2 h3 <;> simp [hmon, map_mul, map_natCast, *] <;> ring

private theorem degreeOf_pderiv_lt {σ R : Type*} [CommSemiring R] {i : σ}
    {P : MvPolynomial σ R} (hpos : 0 < P.degreeOf i) :
    (MvPolynomial.pderiv i P).degreeOf i < P.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos]
  intro e he
  have hne : P.coeff (e + Finsupp.single i 1) ≠ 0 := by
    intro h0
    exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
  have hle := le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega


private theorem resultant_weight_le {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (w : (σ →₀ ℕ) →+ ℕ) (f g : Polynomial (MvPolynomial σ R)) (m n a b : ℕ)
    (hf : ∀ i ≤ m, ∀ e ∈ (f.coeff i).support, w e ≤ a)
    (hg : ∀ i ≤ n, ∀ e ∈ (g.coeff i).support, w e ≤ b) :
    ∀ e ∈ (Polynomial.resultant f g m n).support, w e ≤ n * a + m * b := by
  classical
  have hadd : ∀ {p q : MvPolynomial σ R} {d : ℕ},
      (∀ e ∈ p.support, w e ≤ d) → (∀ e ∈ q.support, w e ≤ d) →
      ∀ e ∈ (p + q).support, w e ≤ d := by
    intro p q d hp hq e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hp e h
    · exact hq e h
  have hsum : ∀ {ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ R) (d : ℕ),
      (∀ i ∈ S, ∀ e ∈ (F i).support, w e ≤ d) → ∀ e ∈ (∑ i ∈ S, F i).support, w e ≤ d := by
    intro ι S F d hF
    induction S using Finset.induction_on with
    | empty => intro e he; simp at he
    | insert x S hx ih =>
      rw [Finset.sum_insert hx]
      exact hadd (hF x (Finset.mem_insert_self _ _))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hmul : ∀ {p q : MvPolynomial σ R} {d₁ d₂ : ℕ},
      (∀ e ∈ p.support, w e ≤ d₁) → (∀ e ∈ q.support, w e ≤ d₂) →
      ∀ e ∈ (p * q).support, w e ≤ d₁ + d₂ := by
    intro p q d₁ d₂ hp hq e he
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
    rw [map_add]
    exact Nat.add_le_add (hp u hu) (hq v hv)
  have hprod : ∀ {ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ R) (B : ι → ℕ),
      (∀ i ∈ S, ∀ e ∈ (F i).support, w e ≤ B i) →
      ∀ e ∈ (∏ i ∈ S, F i).support, w e ≤ ∑ i ∈ S, B i := by
    intro ι S F B hF
    induction S using Finset.induction_on with
    | empty =>
      intro e he
      rw [Finset.sum_empty]
      have he0 : e = 0 := by
        by_contra hne
        exact MvPolynomial.mem_support_iff.mp he (by simp [MvPolynomial.coeff_one, Ne.symm hne])
      rw [he0, map_zero]
    | insert x S hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact hmul (hF x (Finset.mem_insert_self _ _))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hzsmul : ∀ (k : ℤ) {p : MvPolynomial σ R} {d : ℕ},
      (∀ e ∈ p.support, w e ≤ d) → ∀ e ∈ (k • p).support, w e ≤ d := by
    intro k p d hp e he
    apply hp e
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro h0; apply he
    rw [MvPolynomial.coeff_smul, h0, smul_zero]
  change ∀ e ∈ (Polynomial.sylvester f g m n).det.support, w e ≤ n * a + m * b
  rw [Matrix.det_apply]
  apply hsum; intro τ _
  apply hzsmul
  let B : Fin (m + n) → ℕ := Fin.addCases (fun _ : Fin m => b) (fun _ : Fin n => a)
  have hBsum : ∑ i : Fin (m + n), B i = n * a + m * b := by
    simp [B, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, add_comm]
  rw [← hBsum]
  apply hprod; intro i _ e he
  cases i using Fin.addCases with
  | left j =>
    simp only [B, Fin.addCases_left]
    have hM : Polynomial.sylvester f g m n (τ (j.castAdd n)) (j.castAdd n) =
        if (τ (j.castAdd n)).val ∈ Set.Icc j.val (j.val + n) then
          g.coeff ((τ (j.castAdd n)).val - j.val) else 0 := by simp [Polynomial.sylvester]
    rw [hM] at he
    split_ifs at he with hI
    · exact hg _ (by have := hI.2; omega) e he
    · simp at he
  | right j =>
    simp only [B, Fin.addCases_right]
    have hM : Polynomial.sylvester f g m n (τ (j.natAdd m)) (j.natAdd m) =
        if (τ (j.natAdd m)).val ∈ Set.Icc j.val (j.val + m) then
          f.coeff ((τ (j.natAdd m)).val - j.val) else 0 := by simp [Polynomial.sylvester]
    rw [hM] at he
    split_ifs at he with hI
    · exact hf _ (by have := hI.2; omega) e he
    · simp at he

/-- Embed `Equation` into `Polynomial (MvPolynomial (Fin 4) FX)` (outer var = `z₀`, inner = `(y₀, y₁, y₂, z₁)`). -/
private def eqToR4 : Equation →+* Polynomial (MvPolynomial (Fin 4) FX) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun j => if j = 0 then Polynomial.X else Polynomial.C (MvPolynomial.X 3)))
    (Polynomial.C (MvPolynomial.X 0))

/-- Evaluate `Polynomial (MvPolynomial (Fin 4) FX)` at `z₀` (outer) and `(y₀, y₁*, y₂*, z₁)` (inner). -/
private def eval31Poly (G : Jet) : Polynomial (MvPolynomial (Fin 4) FX) →+* K0 :=
  Polynomial.eval₂RingHom (eval31 G) (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 0)))

private theorem eval31Poly_eqToR4 (G : Jet) (P : Equation) :
    eval31Poly G (eqToR4 P) = algebraMap Equation K0 P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k s =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hX : eval31Poly G (eqToR4 Polynomial.X) = algebraMap Equation K0 Polynomial.X := by
      simp [eqToR4, eval31Poly, eval31]
    rw [hX]
    congr 1
    induction s using MvPolynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, add_mul, hs₁, hs₂]
    | monomial m a =>
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]
      have hC : eval31Poly G (eqToR4 (Polynomial.C (MvPolynomial.C a))) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a)) := by
        simp [eqToR4, eval31Poly, eval31]
      rw [hC]; congr 1
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow]
      have hZ0 : eval31Poly G (eqToR4 (Polynomial.C (MvPolynomial.X 0))) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 0)) := by
        simp [eqToR4, eval31Poly]
      have hZ1 : eval31Poly G (eqToR4 (Polynomial.C (MvPolynomial.X 1))) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1)) := by
        simp [eqToR4, eval31Poly, eval31]
      rw [hZ0, hZ1]

private theorem eqToR4_support_bounds (P : Equation) (dy ds : ℕ)
    (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy)
    (hds : ∀ k, (P.coeff k).totalDegree ≤ ds) (i : ℕ) :
    (∀ e ∈ ((eqToR4 P).coeff i).support, e 0 + e 1 + e 2 ≤ dy ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 ≤ ds) ∧
    (i > ds → (eqToR4 P).coeff i = 0) := by
  have hterm (k : ℕ) (m : Fin 2 →₀ ℕ) (a : FX) :
      eqToR4 (Polynomial.monomial k (MvPolynomial.monomial m a)) =
        Polynomial.monomial (m 0)
          (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 3 (m 1)) a) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
    simp only [map_mul, map_pow]
    have hX : eqToR4 Polynomial.X = Polynomial.C (MvPolynomial.X 0) := by simp [eqToR4]
    have hC : eqToR4 (Polynomial.C (MvPolynomial.C a)) = Polynomial.C (MvPolynomial.C a) := by
      simp [eqToR4]
    have hZ0 : eqToR4 (Polynomial.C (MvPolynomial.X 0)) = Polynomial.X := by simp [eqToR4]
    have hZ1 : eqToR4 (Polynomial.C (MvPolynomial.X 1)) = Polynomial.C (MvPolynomial.X 3) := by
      simp [eqToR4]
    rw [hX, hC, hZ0, hZ1, ← Polynomial.C_pow, ← Polynomial.C_pow]
    trans (Polynomial.C (MvPolynomial.C a *
        (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) FX) ^ k *
        MvPolynomial.X 3 ^ m 1) * Polynomial.X ^ m 0)
    · simp only [map_mul]; ring
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      add_zero, zero_add, pow_zero, mul_one]
    ring
  have hexp : eqToR4 P = ∑ k ∈ P.support, ∑ m ∈ (P.coeff k).support,
      Polynomial.monomial (m 0)
        (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 3 (m 1)) ((P.coeff k).coeff m)) := by
    conv_lhs => rw [P.as_sum_support, map_sum]
    apply Finset.sum_congr rfl; intro k _
    conv_lhs => rw [(P.coeff k).as_sum, map_sum (Polynomial.monomial k), map_sum]
    apply Finset.sum_congr rfl; intro m _
    exact hterm k m _
  constructor
  · intro e he
    rw [hexp, Polynomial.finsetSum_coeff] at he
    have hmem : e ∈ (P.support.biUnion fun k => (P.coeff k).support.biUnion fun m =>
        ((Polynomial.monomial (m 0)
          (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 3 (m 1))
            ((P.coeff k).coeff m))).coeff i).support) := by
      have h1 := MvPolynomial.support_sum he
      refine Finset.mem_biUnion.mp h1 |>.elim fun k hk => ?_
      rw [Polynomial.finsetSum_coeff] at hk
      have h2 := MvPolynomial.support_sum hk.2
      obtain ⟨m, hm1, hm2⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_biUnion.mpr ⟨k, hk.1, Finset.mem_biUnion.mpr ⟨m, hm1, hm2⟩⟩
    obtain ⟨k, hk, hrest⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨m, hm, he'⟩ := Finset.mem_biUnion.mp hrest
    by_cases hmi : m 0 = i
    · rw [hmi, Polynomial.coeff_monomial_same] at he'
      have heq : e = Finsupp.single 0 k + Finsupp.single 3 (m 1) := by
        have := MvPolynomial.support_monomial_subset he'
        exact Finset.mem_singleton.mp this
      have hk_le : k ≤ dy := hdy k (Polynomial.mem_support_iff.mp hk)
      have hm1_le : m 1 ≤ ds := (coord_le_totalDegree 1 hm).trans (hds k)
      rw [heq]; simp [hk_le, hm1_le]
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hmi)] at he'; simp at he'
  · intro hi
    rw [hexp, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero; intro k _
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero; intro m hm
    have hm0_le : m 0 ≤ ds := (coord_le_totalDegree 0 hm).trans (hds k)
    have hne : m 0 ≠ i := by omega
    simp [Polynomial.coeff_monomial, hne]


private theorem map_evZ1_eqToR4 (c : ℕ) (P : Equation) :
    (eqToR4 P).map (evZ1 c) = eq1ToR3 (specEqn c P) := by
  have hcomp : (Polynomial.mapRingHom (evZ1 c)).comp eqToR4 = eq1ToR3.comp (specEqn c) := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro a; simp [eqToR4, evZ1, eq1ToR3, specEqn, specSeed, Polynomial.coe_eval₂RingHom]
      · intro j; fin_cases j <;>
          simp [eqToR4, evZ1, eq1ToR3, specEqn, specSeed, Polynomial.coe_eval₂RingHom]
    · simp [eqToR4, evZ1, eq1ToR3, specEqn, specSeed, Polynomial.coe_eval₂RingHom]
  exact RingHom.congr_fun hcomp P

/-- Tight 4-way degenerate classification when `jacDet G = 0`, replacing the cubic `(4s)^3`
generic curve bound with a phantom-constant 1-seed ODE specialization `gSpec c G`. -/
inductive DegenerateCaseTightGen (G : Jet) (a s : ℕ) : Prop
  | zeroSeeds :
      (∀ k, ((G.coeff 0).coeff k).totalDegree = 0) →
      (∀ k, ((G.coeff 1).coeff k).totalDegree = 0) →
      DegenerateCaseTightGen G a s
  | oneSeed (j : Fin 2) :
      (∀ k, ((G.coeff 0).coeff k).degreeOf (1 - j) = 0) →
      (∀ k, ((G.coeff 1).coeff k).degreeOf (1 - j) = 0) →
      DegenerateCaseTightGen G a s
  | tinyCurve (Q₀ : MvPolynomial (Fin 3) FX) :
      Q₀ ≠ 0 →
      Q₀.totalDegree ≤ a →
      1 ≤ Q₀.degreeOf 2 →
      Q₀.degreeOf 2 ≤ 1 →
      evalQ0 G Q₀ = 0 →
      evalQ0 G (MvPolynomial.pderiv 2 Q₀) ≠ 0 →
      DegenerateCaseTightGen G a s
  | phantomOneSeed (c m n : ℕ) (U₀ : Polynomial FX) :
      1 ≤ m → m ≤ s → 1 ≤ n → n ≤ s →
      (gSpec c G).natDegree = m →
      (gSpecDeriv c G).natDegree = n →
      (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).totalDegree ≤ 2 * a * s →
      (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).degreeOf 2 ≤ s →
      evalQ0 G (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n) = 0 →
      (gSpec c G).leadingCoeff.totalDegree ≤ a →
      (gSpec c G).leadingCoeff.degreeOf 2 = 0 →
      evalQ0 G (gSpec c G).leadingCoeff ≠ 0 →
      (gSpecDeriv c G).leadingCoeff.totalDegree ≤ a →
      (gSpecDeriv c G).leadingCoeff.degreeOf 2 ≤ 1 →
      evalQ0 G (gSpecDeriv c G).leadingCoeff ≠ 0 →
      (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).totalDegree ≤ 2 * a * s - a →
      (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).degreeOf 2 = 0 →
      evalQ0 G (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)) ≠ 0 →
      U₀ ≠ 0 →
      U₀.natDegree ≤ (2 * a - 1) * s →
      (∃ a b : Polynomial (MvPolynomial (Fin 3) FX),
        a * eq1ToR3 (specEqn c (G.coeff 0)) + b * eq1ToR3 (specEqn c (G.coeff 1)) =
          Polynomial.C (U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0))) →
      DegenerateCaseTightGen G a s

/-- No nonzero polynomial in `(y₀, y₁)` (independent of `y₂`, total degree `< p`) can vanish
under `evalQ0 G` when `dZ 0 (y1Star G) ≠ 0`. -/
private theorem evalQ0_ne_zero_of_degreeOf2_eq_zero {G : Jet} (hd0 : dZ 0 (y1Star G) ≠ 0)
    {W : MvPolynomial (Fin 3) FX} (hW_ne : W ≠ 0) (hW_d2 : W.degreeOf 2 = 0)
    (hW_tot : W.totalDegree < p) : evalQ0 G W ≠ 0 := by
  classical
  have : CharP FX p := charP_FX
  let P1Prop (d1 : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 3) FX,
    Q ≠ 0 ∧ Q.totalDegree < p ∧ Q.degreeOf 2 = 0 ∧ Q.degreeOf 1 = d1 ∧ evalQ0 G Q = 0
  intro hW_eval
  have hex1 : ∃ d1, P1Prop d1 := ⟨W.degreeOf 1, W, hW_ne, hW_tot, hW_d2, rfl, hW_eval⟩
  let d1min := Nat.find hex1
  obtain ⟨Q, hQ_ne, hQ_tot, hQ_d2, hQ_d1, hQ_eval⟩ := Nat.find_spec hex1
  have hd1_lt : d1min < p := by
    dsimp only [d1min]; rw [← hQ_d1]
    exact (MvPolynomial.degreeOf_le_totalDegree Q 1).trans_lt hQ_tot
  by_cases hd1_0 : d1min = 0
  · let toY0 : MvPolynomial (Fin 3) FX →+* Polynomial FX :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
    have hev : evalQ0 G Q = algebraMap Equation K0 ((toY0 Q).map MvPolynomial.C) := by
      conv_lhs => rw [Q.as_sum, map_sum]
      conv_rhs => rw [Q.as_sum, map_sum, Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl; intro e he
      have he1 : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 he).trans_eq (hQ_d1.trans hd1_0))
      have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 he).trans_eq hQ_d2)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three, he1, he2, pow_zero, pow_zero, mul_one, mul_one]
      simp [evalQ0, toY0]
    rw [hev] at hQ_eval
    have hmap0 : (toY0 Q).map (MvPolynomial.C : FX →+* Seeds) = 0 :=
      IsFractionRing.injective Equation K0 (hQ_eval.trans (map_zero _).symm)
    have htoY0_0 : toY0 Q = 0 :=
      Polynomial.map_eq_zero_iff (MvPolynomial.C_injective (σ := Fin 2) (R := FX)) |>.mp hmap0
    apply hQ_ne; apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_zero]
    by_contra hnz
    have he : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hnz
    have he1 : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 he).trans_eq (hQ_d1.trans hd1_0))
    have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 he).trans_eq hQ_d2)
    have hc : (toY0 Q).coeff (e 0) = Q.coeff e := by
      conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three, he1, he2, pow_zero, pow_zero, mul_one, mul_one]
        simp [toY0]
      · intro d hd hne
        have hd1 : d 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans_eq (hQ_d1.trans hd1_0))
        have hd2 : d 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans_eq hQ_d2)
        have hne0 : d 0 ≠ e 0 := by
          intro h0; apply hne; ext j; fin_cases j <;> simp [h0, hd1, hd2, he1, he2]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three, hd1, hd2, pow_zero, pow_zero, mul_one, mul_one]
        simp [toY0, Polynomial.coeff_C_mul_X_pow, Ne.symm hne0]
      · intro hn; exact (hn he).elim
    rw [htoY0_0, Polynomial.coeff_zero] at hc
    exact hnz hc.symm
  · have hd1_pos : 0 < d1min := Nat.pos_of_ne_zero hd1_0
    let Q' := MvPolynomial.pderiv 1 Q
    have hQ'_ne : Q' ≠ 0 := by
      obtain ⟨e, he, hed1⟩ : ∃ e ∈ Q.support, e 1 = d1min := by
        have hne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
        obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Q.support hne (fun e => e 1)
        exact ⟨e, he, by dsimp only [d1min]; rw [← hQ_d1, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
      intro hz
      have hc := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 1 1)) hz
      simp only [Q', MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
      have hadd : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := by
        ext j; by_cases hj : j = 1
        · subst hj; simp; omega
        · simp [hj]
      have he1 : (e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 = d1min := by simp [hed1]; omega
      have hcast : ((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 : FX) + 1 = (d1min : FX) := by
        calc ((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 : FX) + 1
            = (((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 : ℕ) : FX) := by push_cast; rfl
          _ = (d1min : FX) := congrArg Nat.cast he1
      rw [hadd, hcast] at hc
      have hne_c : (d1min : FX) ≠ 0 := by
        intro h0; have hd := (CharP.cast_eq_zero_iff FX p d1min).mp h0
        have := Nat.le_of_dvd hd1_pos hd; omega
      exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp he) hne_c
    have hQ'_tot : Q'.totalDegree < p := by
      have hle : Q'.totalDegree ≤ Q.totalDegree := by
        apply Finset.sup_le; intro e he
        have hne : Q.coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
        have hb := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
        simp at hb; omega
      exact hle.trans_lt hQ_tot
    have hQ'_d2 : Q'.degreeOf 2 = 0 := by
      rw [degreeOf_eq_zero_iff_support]; intro e he
      have hne : Q.coeff (e + Finsupp.single 1 1) ≠ 0 := by
        intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
      have hb := (le_degreeOf_of_mem_support 2 (MvPolynomial.mem_support_iff.mpr hne)).trans_eq hQ_d2
      simpa using hb
    have hQ'_d1 : Q'.degreeOf 1 < d1min := by
      dsimp only [d1min]; rw [← hQ_d1]; exact degreeOf_pderiv_lt (by omega)
    have hQ'_eval : evalQ0 G Q' = 0 := by
      let lift3 : MvPolynomial (Fin 3) FX →+* MvPolynomial (Fin 4) FX :=
        (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)).toRingHom
      have heval_lift (P : MvPolynomial (Fin 3) FX) : eval31 G (lift3 P) = evalQ0 G P := by
        have hcomp : (eval31 G).comp lift3 = evalQ0 G := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [eval31, evalQ0, lift3]
          · intro j; fin_cases j <;> simp [eval31, evalQ0, lift3]
        exact DFunLike.congr_fun hcomp P
      have h0 := dZ0_eval31 G (lift3 Q)
      rw [heval_lift, hQ_eval, (dZ 0).map_zero] at h0
      have hpd_lift (j : Fin 3) (P : MvPolynomial (Fin 3) FX) :
          MvPolynomial.pderiv (j.castSucc) (lift3 P) = lift3 (MvPolynomial.pderiv j P) := by
        induction P using MvPolynomial.induction_on with
        | C a => simp [lift3]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a k ih =>
          have hx : lift3 (MvPolynomial.X k) = MvPolynomial.X (k.castSucc) := by
            change (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)) (MvPolynomial.X k) = _
            rw [MvPolynomial.rename_X]; fin_cases k <;> rfl
          rw [map_mul, hx, (MvPolynomial.pderiv j.castSucc).leibniz, (MvPolynomial.pderiv j).leibniz,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ih,
            MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hx]
          fin_cases j <;> fin_cases k <;> simp
      have hp1 : MvPolynomial.pderiv (1 : Fin 4) (lift3 Q) = lift3 Q' := hpd_lift 1 Q
      have hp2 : MvPolynomial.pderiv (2 : Fin 4) (lift3 Q) = 0 := by
        rw [show (2 : Fin 4) = Fin.castSucc (2 : Fin 3) from rfl, hpd_lift 2 Q,
          MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hQ_d2, map_zero]
      rw [hp1, hp2, heval_lift, map_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hd0
    exact Nat.find_min hex1 hQ'_d1 ⟨Q', hQ'_ne, hQ'_tot, hQ'_d2, rfl, hQ'_eval⟩

/-- When `jacDet G = 0` and `dZ 0 (y1Star G) ≠ 0`, any `P ∈ FX[y₀, y₁, y₂, z₁]` with
`P.degreeOf 3 < p` and `eval31 G P = 0` vanishes under `evalQ0 G (evZ1 c P)` for EVERY `c : ℕ`! -/
private theorem evalQ0_evZ1_eq_zero {G : Jet} (hjac : jacDet G = 0) (hd0 : dZ 0 (y1Star G) ≠ 0)
    (P : MvPolynomial (Fin 4) FX) (hdeg : P.degreeOf 3 < p) (heval : eval31 G P = 0) (c : ℕ) :
    evalQ0 G (evZ1 c P) = 0 := by
  classical
  have : CharP FX p := charP_FX
  have hpderiv_eval : ∀ Q : MvPolynomial (Fin 4) FX, eval31 G Q = 0 →
      eval31 G (MvPolynomial.pderiv 3 Q) = 0 := by
    intro Q hQ
    have h0 := dZ0_eval31 G Q
    have h1 := dZ1_eval31 G Q
    rw [hQ, (dZ 0).map_zero] at h0
    rw [hQ, (dZ 1).map_zero] at h1
    have hcomb : dZ 0 (y1Star G) * eval31 G (MvPolynomial.pderiv 3 Q) = 0 := by
      have hlin : dZ 0 (y1Star G) * eval31 G (MvPolynomial.pderiv 3 Q) =
          dZ 0 (y1Star G) * (eval31 G (MvPolynomial.pderiv 1 Q) * dZ 1 (y1Star G) +
            eval31 G (MvPolynomial.pderiv 2 Q) * dZ 1 (y2Star G) +
            eval31 G (MvPolynomial.pderiv 3 Q)) -
          dZ 1 (y1Star G) * (eval31 G (MvPolynomial.pderiv 1 Q) * dZ 0 (y1Star G) +
            eval31 G (MvPolynomial.pderiv 2 Q) * dZ 0 (y2Star G)) -
          eval31 G (MvPolynomial.pderiv 2 Q) * jacDet G := by
        unfold jacDet; ring
      rw [hlin, ← h0, ← h1, hjac]; ring
    exact (mul_eq_zero.mp hcomb).resolve_left hd0
  have hpderiv_iter : ∀ k (Q : MvPolynomial (Fin 4) FX), eval31 G Q = 0 →
      eval31 G ((MvPolynomial.pderiv 3)^[k] Q) = 0 := by
    intro k
    induction k with
    | zero => intro Q hQ; exact hQ
    | succ k ih =>
      intro Q hQ
      rw [Function.iterate_succ_apply']
      exact hpderiv_eval _ (ih Q hQ)
  have hiter_coeff : ∀ (k : ℕ) (Q : MvPolynomial (Fin 4) FX) (e : Fin 4 →₀ ℕ),
      ((MvPolynomial.pderiv 3)^[k] Q).coeff e =
        Q.coeff (e + Finsupp.single 3 k) * ((Nat.descFactorial (e 3 + k) k : ℕ) : FX) := by
    intro k
    induction k with
    | zero => intro Q e; simp
    | succ k ih =>
      intro Q e
      rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih]
      have hadd : e + Finsupp.single (3 : Fin 4) 1 + Finsupp.single 3 k =
          e + Finsupp.single 3 (k + 1) := by
        ext j; by_cases hj : j = 3 <;> simp [hj]; omega
      have hval : (e + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 = e 3 + 1 := by simp
      rw [hadd, hval, mul_assoc]
      congr 1
      have hdf : Nat.descFactorial (e 3 + (k + 1)) (k + 1) =
          Nat.descFactorial (e 3 + 1 + k) k * (e 3 + 1) := by
        rw [show e 3 + (k + 1) = (e 3 + 1) + k by omega,
          show e 3 + 1 + k = (e 3 + 1) + k by omega]
        rw [Nat.descFactorial_succ]
        have hsub : (e 3 + 1) + k - k = e 3 + 1 := by omega
        rw [hsub, Nat.mul_comm]
      rw [hdf]
      push_cast; ring
  let lift3 : MvPolynomial (Fin 3) FX →+* MvPolynomial (Fin 4) FX :=
    (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)).toRingHom
  have heval_lift (Q : MvPolynomial (Fin 3) FX) : eval31 G (lift3 Q) = evalQ0 G Q := by
    have hcomp : (eval31 G).comp lift3 = evalQ0 G := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [eval31, evalQ0, lift3]
      · intro j; fin_cases j <;> simp [eval31, evalQ0, lift3]
    exact DFunLike.congr_fun hcomp Q
  have hevZ1_lift (Q : MvPolynomial (Fin 3) FX) : evZ1 c (lift3 Q) = Q := by
    have hcomp : (evZ1 c).comp lift3 = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [evZ1, lift3]
      · intro j; fin_cases j <;> simp [evZ1, lift3]
    exact DFunLike.congr_fun hcomp Q
  -- Strong induction on `d := P.degreeOf 3`
  suffices hmain : ∀ d : ℕ, d < p → ∀ Q : MvPolynomial (Fin 4) FX,
      Q.degreeOf 3 ≤ d → eval31 G Q = 0 → evalQ0 G (evZ1 c Q) = 0 from
    hmain (P.degreeOf 3) hdeg P le_rfl heval
  intro d
  induction d with
  | zero =>
    intro _ Q hQdeg hQeval
    let drop3 : MvPolynomial (Fin 4) FX →+* MvPolynomial (Fin 3) FX :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hlift_drop : lift3 (drop3 Q) = Q := by
      conv_rhs => rw [Q.as_sum]
      conv_lhs => rw [Q.as_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro e he
      have he3 : e 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 he).trans hQdeg)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
        he3, pow_zero, mul_one]
      simp [drop3, lift3]
    rw [← hlift_drop, hevZ1_lift, ← heval_lift, hlift_drop]
    exact hQeval
  | succ d ih =>
    intro hd_lt Q hQdeg hQeval
    -- Extract the degree-(d+1) coefficient in `z₁` via `(pderiv 3)^[d+1] Q`:
    let Qtop := (MvPolynomial.pderiv 3)^[d + 1] Q
    have hQtop_eval : eval31 G Qtop = 0 := hpderiv_iter (d + 1) Q hQeval
    have hQtop_d3 : Qtop.degreeOf 3 = 0 := by
      rw [degreeOf_eq_zero_iff_support]; intro e he
      by_contra hpos
      have hc := hiter_coeff (d + 1) Q e
      have hgt : d + 1 < (e + Finsupp.single (3 : Fin 4) (d + 1)) 3 := by simp; omega
      have hz : Q.coeff (e + Finsupp.single (3 : Fin 4) (d + 1)) = 0 := by
        by_contra hnz
        have := (le_degreeOf_of_mem_support 3 (MvPolynomial.mem_support_iff.mpr hnz)).trans hQdeg
        omega
      rw [hz, zero_mul] at hc
      exact MvPolynomial.mem_support_iff.mp he hc
    let drop3 : MvPolynomial (Fin 4) FX →+* MvPolynomial (Fin 3) FX :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hlift_Qtop : lift3 (drop3 Qtop) = Qtop := by
      conv_rhs => rw [Qtop.as_sum]
      conv_lhs => rw [Qtop.as_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro e he
      have he3 : e 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 he).trans_eq hQtop_d3)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
        he3, pow_zero, mul_one]
      simp [drop3, lift3]
    have hfac_ne : (((d + 1).factorial : ℕ) : FX) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff FX p (d + 1).factorial).mp h0
      have hp_prime : Nat.Prime p := by
        haveI : Fact (Nat.Prime p) := inferInstance
        exact Fact.out
      have := (hp_prime.dvd_factorial).mp hdvd
      omega
    let rd : MvPolynomial (Fin 3) FX := MvPolynomial.C (((d + 1).factorial : FX)⁻¹) * drop3 Qtop
    have hrd_eval : evalQ0 G rd = 0 := by
      dsimp only [rd]
      rw [map_mul, ← heval_lift (drop3 Qtop), hlift_Qtop, hQtop_eval, mul_zero]
    let Q' : MvPolynomial (Fin 4) FX := Q - lift3 rd * MvPolynomial.X 3 ^ (d + 1)
    have hQ'_eval : eval31 G Q' = 0 := by
      dsimp only [Q']
      rw [map_sub, map_mul, heval_lift, hrd_eval, zero_mul, sub_zero]
      exact hQeval
    have hQ'_deg : Q'.degreeOf 3 ≤ d := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
      by_contra hgt
      have he3_le : e 3 ≤ d + 1 := by
        have hmem_sub : e ∈ Q.support ∪ (lift3 rd * MvPolynomial.X 3 ^ (d + 1)).support := by
          by_contra hnot
          simp only [Finset.mem_union, not_or, MvPolynomial.notMem_support_iff] at hnot
          exact MvPolynomial.mem_support_iff.mp he (by
            dsimp only [Q']; rw [MvPolynomial.coeff_sub, hnot.1, hnot.2, sub_self])
        rcases Finset.mem_union.mp hmem_sub with h1 | h2
        · exact (le_degreeOf_of_mem_support 3 h1).trans hQdeg
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
          have hv' : v = Finsupp.single 3 (d + 1) := by
            have hpow : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) FX) ^ (d + 1) =
                MvPolynomial.monomial (Finsupp.single 3 (d + 1)) 1 := by
              rw [MvPolynomial.X_pow_eq_monomial]
            rw [hpow] at hv; exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
          have hu3 : u 3 = 0 := by
            by_contra hne
            have hlt : (lift3 rd).degreeOf 3 = 0 := by
              rw [degreeOf_eq_zero_iff_support]; intro w hw
              have hlift_rd : lift3 rd = MvPolynomial.C (((d + 1).factorial : FX)⁻¹) * Qtop := by
                dsimp only [rd]
                have hC : lift3 (MvPolynomial.C (((d + 1).factorial : FX)⁻¹)) =
                    MvPolynomial.C (((d + 1).factorial : FX)⁻¹) := by simp [lift3]
                rw [map_mul, hC, hlift_Qtop]
              rw [hlift_rd, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hw
              exact Nat.eq_zero_of_le_zero
                ((le_degreeOf_of_mem_support 3 (MvPolynomial.mem_support_iff.mpr
                  (right_ne_zero_of_mul hw))).trans_eq hQtop_d3)
            exact hne (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hu).trans_eq hlt))
          rw [hv']; simp [hu3]
      have he3_eq : e 3 = d + 1 := by omega
      -- Show `Q'.coeff e = 0`!
      apply MvPolynomial.mem_support_iff.mp he
      dsimp only [Q']
      rw [MvPolynomial.coeff_sub]
      have hlift_rd : lift3 rd = MvPolynomial.C (((d + 1).factorial : FX)⁻¹) * Qtop := by
        dsimp only [rd]
        have hC : lift3 (MvPolynomial.C (((d + 1).factorial : FX)⁻¹)) =
            MvPolynomial.C (((d + 1).factorial : FX)⁻¹) := by simp [lift3]
        rw [map_mul, hC, hlift_Qtop]
      rw [hlift_rd, mul_assoc, MvPolynomial.coeff_C_mul]
      let e0 : Fin 4 →₀ ℕ := e - Finsupp.single 3 (d + 1)
      have he_eq : e0 + Finsupp.single 3 (d + 1) = e := by
        ext j; by_cases hj : j = 3
        · subst hj; simp [e0, he3_eq]
        · simp [e0, hj]
      have he0_3 : e0 3 = 0 := by simp [e0, he3_eq]
      have hmul_coeff : (Qtop * MvPolynomial.X 3 ^ (d + 1)).coeff e = Qtop.coeff e0 := by
        have hpow : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) FX) ^ (d + 1) =
            MvPolynomial.monomial (Finsupp.single 3 (d + 1)) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hpow, ← he_eq, MvPolynomial.coeff_mul_monomial, mul_one]
      rw [hmul_coeff, hiter_coeff (d + 1) Q e0, he_eq, he0_3, Nat.zero_add,
        Nat.descFactorial_self]
      rw [mul_comm (Q.coeff e), ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul, sub_self]
    have hih := ih (by omega) Q' hQ'_deg hQ'_eval
    have hQ_eq : Q = Q' + lift3 rd * MvPolynomial.X 3 ^ (d + 1) := by dsimp only [Q']; ring
    rw [hQ_eq, map_add, map_mul, map_pow, hevZ1_lift, map_add, map_mul, hih, hrd_eval,
      zero_mul, add_zero]

/-- Pigeonhole over `{0, ..., p - 1} ⊆ FX`: given a finite list of nonzero polynomials
in `FX[y₀, y₁, y₂, z₁]` whose `z₁`-degrees sum to `< p`, there exists `c : ℕ` with
`evZ1 c P ≠ 0` for every `P` in the list. -/
private theorem exists_nat_evZ1_ne_zero (Ps : List (MvPolynomial (Fin 4) FX))
    (hne : ∀ P ∈ Ps, P ≠ 0) (hsum : (Ps.map (MvPolynomial.degreeOf 3)).sum < p) :
    ∃ c : ℕ, ∀ P ∈ Ps, evZ1 c P ≠ 0 := by
  classical
  have : CharP FX p := charP_FX
  -- For each nonzero `P`, project one fixed `(y₀, y₁, y₂)`-monomial to a nonzero `q : Polynomial FX`.
  have hproj : ∀ P : MvPolynomial (Fin 4) FX, P ≠ 0 →
      ∃ q : Polynomial FX, q ≠ 0 ∧ q.natDegree ≤ P.degreeOf 3 ∧
        ∀ c : ℕ, q.eval (c : FX) ≠ 0 → evZ1 c P ≠ 0 := by
    intro P hP
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP
    let e3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2]
    let q : Polynomial FX := ∑ j ∈ Finset.range (P.degreeOf 3 + 1),
      Polynomial.monomial j (P.coeff (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, j]))
    have hq_coeff (j : ℕ) : q.coeff j =
        if j ≤ P.degreeOf 3 then P.coeff (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, j]) else 0 := by
      dsimp only [q]
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ≤ P.degreeOf 3
      · rw [if_pos hj, Finset.sum_eq_single j]
        · exact Polynomial.coeff_monomial_same _ _
        · intro k _ hne; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)
        · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
      · rw [if_neg hj]
        apply Finset.sum_eq_zero; intro k hk
        have hlt := Finset.mem_range.mp hk
        exact Polynomial.coeff_monomial_of_ne _ (by omega)
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial FX => f.coeff (e 3)) h0
      rw [Polynomial.coeff_zero, hq_coeff, if_pos (le_degreeOf_of_mem_support 3 he)] at hc
      have he_eq : (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, e 3] : Fin 4 →₀ ℕ) = e := by
        ext k; fin_cases k <;> simp
      rw [he_eq] at hc
      exact MvPolynomial.mem_support_iff.mp he hc
    have hq_deg : q.natDegree ≤ P.degreeOf 3 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
      rw [hq_coeff, if_neg (by omega)]
    have hq_ev (c : ℕ) : (evZ1 c P).coeff e3 = q.eval (c : FX) := by
      have hev_term (d : Fin 4 →₀ ℕ) (a : FX) :
          (evZ1 c (MvPolynomial.monomial d a)).coeff e3 =
            if d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 then a * (c : FX) ^ (d 3) else 0 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
        have h0x : evZ1 c (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evZ1]
        have h1x : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        have h2x : evZ1 c (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [evZ1]
        have h3x : evZ1 c (MvPolynomial.X 3) = MvPolynomial.C (c : FX) := by simp [evZ1]
        have hCx : evZ1 c (MvPolynomial.C a) = MvPolynomial.C a := by simp [evZ1]
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          hCx, h0x, h1x, h2x, h3x]
        have hmon : MvPolynomial.C a * (MvPolynomial.X (0 : Fin 3) ^ d 0 * MvPolynomial.X 1 ^ d 1 *
              MvPolynomial.X 2 ^ d 2 * MvPolynomial.C (c : FX) ^ d 3) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2])
              (a * (c : FX) ^ d 3) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
          simp only [map_mul, map_pow]
          have h0 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 0 = d 0 := rfl
          have h1 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 1 = d 1 := rfl
          have h2 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 2 = d 2 := rfl
          rw [h0, h1, h2]; ring
        rw [hmon, MvPolynomial.coeff_monomial]
        have hiff : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) = e3 ↔
            d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
          constructor
          · intro h
            exact ⟨by simpa [e3] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h,
              by simpa [e3] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h,
              by simpa [e3] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h⟩
          · rintro ⟨h0, h1, h2⟩; ext k; fin_cases k <;> simp [e3, h0, h1, h2]
        by_cases h : d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h]
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      simp_rw [hev_term]
      dsimp only [q]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      rw [← Finset.sum_filter]
      let f : ℕ → (Fin 4 →₀ ℕ) := fun j => Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, j]
      have hf_inj : Function.Injective f := fun j₁ j₂ h => by
        simpa [f] using congrArg (fun d : Fin 4 →₀ ℕ => d 3) h
      have hsum_img : ∑ j ∈ Finset.range (P.degreeOf 3 + 1), P.coeff (f j) * (c : FX) ^ j =
          ∑ d ∈ (Finset.range (P.degreeOf 3 + 1)).image f, P.coeff d * (c : FX) ^ (d 3) := by
        rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
        apply Finset.sum_congr rfl; intro j _; simp [f]
      rw [hsum_img]
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        obtain ⟨hd_supp, h0, h1, h2⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_image.mpr ⟨d 3, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_degreeOf_of_mem_support 3 hd_supp)), ?_⟩
        ext k; fin_cases k <;> simp [f, h0, h1, h2]
      · intro d hd hnot
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
        have hns : f j ∉ P.support := fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, by simp [f]⟩)
        rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul]
    exact ⟨q, hq_ne, hq_deg, fun c hne_c h0 => hne_c (by rw [← hq_ev c, h0]; simp)⟩
  have hprod : ∀ L : List (MvPolynomial (Fin 4) FX), (∀ P ∈ L, P ≠ 0) →
      ∃ Q : Polynomial FX, Q ≠ 0 ∧ Q.natDegree ≤ (L.map (MvPolynomial.degreeOf 3)).sum ∧
        ∀ c : ℕ, Q.eval (c : FX) ≠ 0 → ∀ P ∈ L, evZ1 c P ≠ 0 := by
    intro L
    induction L with
    | nil =>
      intro _; exact ⟨1, one_ne_zero, by simp, fun _ _ P hP => by simp at hP⟩
    | cons P L' ih =>
      intro hL
      obtain ⟨q, hq_ne, hq_deg, hq_ev⟩ := hproj P (hL P (by simp))
      obtain ⟨Q', hQ'_ne, hQ'_deg, hQ'_ev⟩ := ih (fun R hR => hL R (by simp [hR]))
      refine ⟨q * Q', mul_ne_zero hq_ne hQ'_ne,
        (Polynomial.natDegree_mul_le).trans (by simp; omega), fun c hc R hR => ?_⟩
      rw [Polynomial.eval_mul] at hc
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact hq_ev c (left_ne_zero_of_mul hc)
      · exact hQ'_ev c (right_ne_zero_of_mul hc) R hR'
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_ev⟩ := hprod Ps hne
  have hQ_lt : Q.natDegree < p := hQ_deg.trans_lt hsum
  let φ : Fin p → FX := fun i => (i.val : FX)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (((j.val - i.val : ℕ) : FX)) = 0 := by
        rw [Nat.cast_sub (le_of_lt hlt)]; exact sub_eq_zero.mpr hij.symm
      have hdvd := (CharP.cast_eq_zero_iff FX p (j.val - i.val)).mp hsub
      have := Nat.le_of_dvd (by omega) hdvd
      have := j.isLt; omega
    · have hsub : (((i.val - j.val : ℕ) : FX)) = 0 := by
        rw [Nat.cast_sub (le_of_lt hgt)]; exact sub_eq_zero.mpr hij
      have hdvd := (CharP.cast_eq_zero_iff FX p (i.val - j.val)).mp hsub
      have := Nat.le_of_dvd (by omega) hdvd
      have := i.isLt; omega
  let Sbad : Finset (Fin p) := Finset.univ.filter (fun i => Q.eval (i.val : FX) = 0)
  have hbad_le : Sbad.card ≤ Q.natDegree := by
    have hcard : Sbad.card = (Sbad.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
    rw [hcard]
    have hsub : Sbad.image φ ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      exact (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
  have hlt_univ : Sbad.card < (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hex : ∃ i : Fin p, i ∉ Sbad := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset (Fin p)) ⊆ Sbad := fun i _ => hall i
    have := Finset.card_le_card this
    omega
  obtain ⟨i, hi⟩ := hex
  have hne_i : Q.eval (i.val : FX) ≠ 0 := fun h0 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
  exact ⟨i.val, hQ_ev i.val hne_i⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- **TIGHT CASE B CLASSIFICATION:**
When `jacDet G = 0` for a prime linear seed `G` with `jetDegree G ≤ 2`, `seedDegree G ≤ s`,
`1 ≤ s`, and `4 * s^2 + 2 * s < p`, `G` falls into `DegenerateCaseTightGen G a s` (`zeroSeeds`,
`oneSeed`, `tinyCurve` of degree `≤ 2`, or `phantomOneSeed` via a constant specialization `z₁ = c`). -/
theorem degenerate_tight_of_jacDet_eq_zero_gen {G : Jet} {a s : ℕ}
    (ha2 : 2 ≤ a) (hs1 : 1 ≤ s) (hs : 4 * s ^ 2 + 2 * a * s < p)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G ≤ a)
    (hseed : seedDegree G ≤ s) (hjac : jacDet G = 0) :
    DegenerateCaseTightGen G a s := by
  classical
  have : CharP FX p := charP_FX
  have : CharP K0 p := charP_K0
  have hs_p : s < p := by nlinarith
  have hseed' : ∀ j k, ((G.coeff j).coeff k).totalDegree ≤ s := (seedDegree_le G s).mp hseed
  have hjet' : ∀ j k, (G.coeff j).coeff k ≠ 0 → k + j ≤ a := (jetDegree_le G a).mp hjet
  by_cases hd0 : dZ 0 (y1Star G) = 0
  · have h0 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 0 hd0
    by_cases hd1 : dZ 1 (y1Star G) = 0
    · have h1 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 1 hd1
      refine DegenerateCaseTightGen.zeroSeeds (fun k => ?_) (fun k => ?_)
      · rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm j; fin_cases j
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq (h0.1 k))
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq (h1.1 k))
      · rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm j; fin_cases j
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq (h0.2 k))
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq (h1.2 k))
    · exact DegenerateCaseTightGen.oneSeed 1 (by simpa using h0.1) (by simpa using h0.2)
  · by_cases hd1 : dZ 1 (y1Star G) = 0
    · have h1 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 1 hd1
      exact DegenerateCaseTightGen.oneSeed 0 (by simpa using h1.1) (by simpa using h1.2)
    · -- Both `dZ 0 (y1Star G) ≠ 0` and `dZ 1 (y1Star G) ≠ 0`!
      have hG1_ne : G.coeff 1 ≠ 0 := by
        rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
      have hG0_ne : G.coeff 0 ≠ 0 := by
        intro h0
        apply hd0
        simp [y1Star, h0]
      let g0 := eqToR4 (G.coeff 0)
      let g1 := eqToR4 (G.coeff 1)
      let gPoly : Polynomial (MvPolynomial (Fin 4) FX) :=
        g0 + g1 * Polynomial.C (MvPolynomial.X 1)
      let g'Poly : Polynomial (MvPolynomial (Fin 4) FX) :=
        eqToR4 (eqDX (G.coeff 0)) +
        eqToR4 (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)) * Polynomial.C (MvPolynomial.X 1) +
        eqToR4 (eqDY0 (G.coeff 1)) * Polynomial.C (MvPolynomial.X 1 ^ 2) +
        Polynomial.C (2 : MvPolynomial (Fin 4) FX) * g1 * Polynomial.C (MvPolynomial.X 2)
      -- Ring isomorphism `Jet ≃+* Polynomial R3` (`R3 = FX[y₀, y₁, z₁]`, outer var `z₀`):
      let R3 := MvPolynomial (Fin 3) FX
      let toR3 : Equation →+* Polynomial R3 :=
        Polynomial.eval₂RingHom
          (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
            (fun j => if j = 0 then Polynomial.X else Polynomial.C (MvPolynomial.X 2)))
          (Polynomial.C (MvPolynomial.X 0))
      let jetToZ0 : Jet →+* Polynomial R3 :=
        Polynomial.eval₂RingHom toR3 (Polynomial.C (MvPolynomial.X 1))
      let z0ToJet : Polynomial R3 →+* Jet :=
        Polynomial.eval₂RingHom
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
            ![Polynomial.C Polynomial.X, Polynomial.X,
              Polynomial.C (Polynomial.C (MvPolynomial.X 1))])
          (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
      have hleft : z0ToJet.comp jetToZ0 = RingHom.id Jet := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · apply MvPolynomial.ringHom_ext
            · intro a; simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
            · intro j; fin_cases j <;>
                simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
          · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
        · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
      have hright : jetToZ0.comp z0ToJet = RingHom.id (Polynomial R3) := by
        apply Polynomial.ringHom_ext'
        · apply MvPolynomial.ringHom_ext
          · intro a; simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
          · intro j; fin_cases j <;>
              simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
        · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
      let eJet : Jet ≃+* Polynomial R3 :=
        { toFun := jetToZ0
          invFun := z0ToJet
          left_inv := RingHom.congr_fun hleft
          right_inv := RingHom.congr_fun hright
          map_mul' := jetToZ0.map_mul
          map_add' := jetToZ0.map_add }
      let insY2 : R3 →+* MvPolynomial (Fin 4) FX :=
        (MvPolynomial.rename (![0, 1, 3] : Fin 3 → Fin 4)).toRingHom
      have hins_inj : Function.Injective insY2 :=
        MvPolynomial.rename_injective _ (fun a b h => by
          fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
      have hmap_hom : (Polynomial.mapRingHom insY2).comp toR3 = eqToR4 := by
        apply Polynomial.ringHom_ext'
        · apply MvPolynomial.ringHom_ext
          · intro a; simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
          · intro j; fin_cases j <;>
              simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
        · simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
      have hmap_eq (P : Equation) : (toR3 P).map insY2 = eqToR4 P :=
        RingHom.congr_fun hmap_hom P
      have hg_eq : gPoly = (eJet G).map insY2 := by
        have hG_eq : G = Polynomial.C (G.coeff 0) + Polynomial.X * Polynomial.C (G.coeff 1) := by
          apply Polynomial.ext; intro k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
              show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have heG : eJet G = jetToZ0 G := rfl
        rw [heG, hG_eq]
        simp only [map_add, map_mul, Polynomial.map_add, Polynomial.map_mul]
        have h0 : jetToZ0 (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0) := by
          simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
        have h1 : jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
          simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
        have hX : jetToZ0 Polynomial.X = Polynomial.C (MvPolynomial.X 1) := by
          simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
        rw [h0, h1, hX, Polynomial.map_C, hmap_eq, hmap_eq]
        have hinsX1 : insY2 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
          change MvPolynomial.rename (![0, 1, 3] : Fin 3 → Fin 4) (MvPolynomial.X 1) = _
          rw [MvPolynomial.rename_X]; rfl
        rw [hinsX1]; dsimp only [gPoly, g0, g1]; ring
      -- `0 < gPoly.natDegree` (since `dZ 0 (y1Star G) ≠ 0`):
      let m := gPoly.natDegree
      have hg_deg_pos : 0 < m := by
        by_contra h0
        have hdeg0 : (eJet G).natDegree = 0 := by
          have : m = (eJet G).natDegree := by
            dsimp only [m]; rw [hg_eq, Polynomial.natDegree_map_eq_of_injective hins_inj]
          omega
        -- Then `eJet G = C r` in `Polynomial R3`, so `G = z0ToJet (C r)` has `eqDZ 0 = 0` on both coeffs!
        have heqC : eJet G = Polynomial.C ((eJet G).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hG_from_C : G = z0ToJet (Polynomial.C ((eJet G).coeff 0)) := by
          rw [← heqC]; exact (eJet.symm_apply_apply G).symm
        have hdz_z0 : ∀ r : R3, eqDZ 0 ((z0ToJet (Polynomial.C r)).coeff 0) = 0 ∧
            eqDZ 0 ((z0ToJet (Polynomial.C r)).coeff 1) = 0 := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C a =>
            have hc : z0ToJet (Polynomial.C (MvPolynomial.C a)) =
                Polynomial.C (Polynomial.C (MvPolynomial.C a)) := by
              simp [z0ToJet, R3, Polynomial.coe_eval₂RingHom]
            rw [hc, Polynomial.coeff_C_zero, Polynomial.coeff_C_ne_zero (by decide : (1 : ℕ) ≠ 0),
              (eqDZ 0).map_zero]
            exact ⟨by rw [eqDZ_C, MvPolynomial.pderiv_C, map_zero], rfl⟩
          | add a b ha hb =>
            rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add]
            exact ⟨by rw [(eqDZ 0).map_add, ha.1, hb.1, add_zero],
              by rw [(eqDZ 0).map_add, ha.2, hb.2, add_zero]⟩
          | mul_X a j ha =>
            rw [map_mul, map_mul]
            have hXj : z0ToJet (Polynomial.C (MvPolynomial.X j)) =
                match j with
                | ⟨0, _⟩ => Polynomial.C Polynomial.X
                | ⟨1, _⟩ => Polynomial.X
                | ⟨2, _⟩ => Polynomial.C (Polynomial.C (MvPolynomial.X 1)) := by
              fin_cases j <;> simp [z0ToJet, R3, Polynomial.coe_eval₂RingHom]
            rw [hXj]
            fin_cases j
            · simp only [Polynomial.coeff_mul_C]
              exact ⟨by rw [(eqDZ 0).leibniz, ha.1, eqDZ_X, mul_zero, mul_zero, add_zero],
                by rw [(eqDZ 0).leibniz, ha.2, eqDZ_X, mul_zero, mul_zero, add_zero]⟩
            · simp only [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero]
              exact ⟨(eqDZ 0).map_zero, ha.1⟩
            · simp only [Polynomial.coeff_mul_C]
              have hX1 : eqDZ 0 (Polynomial.C (MvPolynomial.X 1)) = 0 := by
                rw [eqDZ_C, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]
              exact ⟨by rw [(eqDZ 0).leibniz, ha.1, hX1, mul_zero, mul_zero, add_zero],
                by rw [(eqDZ 0).leibniz, ha.2, hX1, mul_zero, mul_zero, add_zero]⟩
        have hdz := hdz_z0 ((eJet G).coeff 0)
        rw [← hG_from_C] at hdz
        apply hd0
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1_ne
        unfold y1Star
        rw [dZ_div 0 _ _ h1ne, (dZ 0).map_neg, dZ_alg, dZ_alg, hdz.1, hdz.2]
        simp
      -- Degree bounds on `g0, g1, gPoly, g'Poly`:
      have hdx_seed (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
          ((eqDX P).coeff k).totalDegree ≤ s := by
        rw [eqDX_coeff]; apply Finset.sup_le; intro u hu
        have hm : u ∈ (P.coeff k).support := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (by
            rw [Research6966.GenericPhysicalCentre.deriv_coeff,
              MvPolynomial.notMem_support_iff.mp hnot, map_zero])
        exact (MvPolynomial.le_totalDegree hm).trans (hP k)
      have hdy_seed (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
          ((eqDY0 P).coeff k).totalDegree ≤ s := by
        rw [eqDY0_apply, Polynomial.coeff_derivative]; apply Finset.sup_le; intro u hu
        have hm : u ∈ (P.coeff (k + 1)).support := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (by
            rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
              mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
        exact (MvPolynomial.le_totalDegree hm).trans (hP (k + 1))
      have hdx_y (P : Equation) (dy : ℕ) (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy) :
          ∀ k, (eqDX P).coeff k ≠ 0 → k ≤ dy := by
        intro k hk; apply hdy k; intro h0; apply hk; rw [eqDX_coeff, h0, map_zero]
      have hdy_y (P : Equation) (dy : ℕ) (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy) :
          ∀ k, (eqDY0 P).coeff k ≠ 0 → k ≤ dy - 1 := by
        intro k hk
        have h1 : P.coeff (k + 1) ≠ 0 := by
          intro h0; apply hk; rw [eqDY0_apply, Polynomial.coeff_derivative, h0, zero_mul]
        have := hdy (k + 1) h1; omega
      have hg0_deg_le : g0.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        exact (eqToR4_support_bounds (G.coeff 0) a s (fun k hk => by have := hjet' 0 k hk; omega)
          (hseed' 0) i).2 hi
      have hg1_deg_le : g1.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        exact (eqToR4_support_bounds (G.coeff 1) (a - 1) s (fun k hk => by have := hjet' 1 k hk; omega)
          (hseed' 1) i).2 hi
      have hg_deg_le : m ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        dsimp only [gPoly]
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hg0_deg_le.trans_lt hi),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hg1_deg_le.trans_lt hi)]
        simp
      have hg'_deg_le : g'Poly.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        have hsum_seed (k : ℕ) : (((eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).coeff k)).totalDegree ≤ s := by
          rw [Polynomial.coeff_add]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))
        dsimp only [g'Poly, g1]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul,
          (eqToR4_support_bounds (eqDX (G.coeff 0)) (eqDX (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdx_seed _ (hseed' 0)) i).2 hi,
          (eqToR4_support_bounds (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))
            (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) hsum_seed i).2 hi,
          (eqToR4_support_bounds (eqDY0 (G.coeff 1)) (eqDY0 (G.coeff 1)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdy_seed _ (hseed' 1)) i).2 hi,
          (eqToR4_support_bounds (G.coeff 1) (a - 1) s (fun k hk => by have := hjet' 1 k hk; omega)
            (hseed' 1) i).2 hi]
        simp
      -- Support bounds on `g0, g1, gPoly, g'Poly`:
      have hg0_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g0.coeff i).support) :
          e 0 ≤ a ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        have hb := (eqToR4_support_bounds (G.coeff 0) a s (fun k hk => by have := hjet' 0 k hk; omega)
          (hseed' 0) i).1 e he
        omega
      have hg1_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g1.coeff i).support) :
          e 0 ≤ a - 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        have hb := (eqToR4_support_bounds (G.coeff 1) (a - 1) s (fun k hk => by have := hjet' 1 k hk; omega)
          (hseed' 1) i).1 e he
        omega
      have hg_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (gPoly.coeff i).support) :
          e 0 + e 1 + e 2 ≤ a ∧ e 2 = 0 ∧ e 3 ≤ s := by
        dsimp only [gPoly] at he
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_C] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h0 | h1
        · have hb := hg0_supp i e h0; omega
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
          have hv' : v = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hv)
          have hb := hg1_supp i u hu
          rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
          omega
      have hg'_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g'Poly.coeff i).support) :
          e 0 + e 1 + e 2 ≤ a ∧ e 2 ≤ 1 ∧ e 3 ≤ s := by
        dsimp only [g'Poly, g1] at he
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h123 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
            · have hb := (eqToR4_support_bounds _ a s
                (hdx_y _ a (fun k hk => by have := hjet' 0 k hk; omega)) (hdx_seed _ (hseed' 0)) i).1 e h1
              omega
            · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
              have hv' : v = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
                simpa [MvPolynomial.support_X] using hv)
              have hb := (eqToR4_support_bounds _ (a - 1) s
                (fun k hk => by
                  rw [Polynomial.coeff_add] at hk
                  by_cases hA : (eqDX (G.coeff 1)).coeff k ≠ 0
                  · exact hdx_y _ (a - 1) (fun k' hk' => by have := hjet' 1 k' hk'; omega) k hA
                  · push Not at hA; rw [hA, zero_add] at hk
                    exact hdy_y _ a (fun k' hk' => by have := hjet' 0 k' hk'; omega) k hk)
                (fun k => by
                  rw [Polynomial.coeff_add]
                  exact (MvPolynomial.totalDegree_add _ _).trans
                    (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))) i).1 u hu
              rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
              omega
          · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h3)
            have hv' : v = Finsupp.single 1 2 := Finset.mem_singleton.mp (by
              have hsq : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) FX) ^ 2 =
                  MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
                simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
              rw [hsq] at hv; exact MvPolynomial.support_monomial_subset hv)
            have hb := (eqToR4_support_bounds _ (a - 2) s
              (hdy_y _ (a - 1) (fun k hk => by have := hjet' 1 k hk; omega)) (hdy_seed _ (hseed' 1)) i).1 u hu
            rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
            omega
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h4)
          have hv' : v = Finsupp.single 2 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hv)
          have hu' : u ∈ ((eqToR4 (G.coeff 1)).coeff i).support := by
            rw [MvPolynomial.mem_support_iff] at hu ⊢
            intro h0; apply hu
            rw [show (2 : MvPolynomial (Fin 4) FX) = MvPolynomial.C 2 from rfl,
              MvPolynomial.coeff_C_mul, h0, mul_zero]
          have hb := hg1_supp i u hu'
          rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero]
          omega
      -- Helper: `evZ1 c` preserves `(y₀, y₁, y₂)`-weight bounds!
      have hevZ1_supp (c : ℕ) (P : MvPolynomial (Fin 4) FX) (e : Fin 3 →₀ ℕ)
          (he : e ∈ (evZ1 c P).support) :
          ∃ d ∈ P.support, d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
        by_contra hnone
        push Not at hnone
        apply MvPolynomial.mem_support_iff.mp he
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro d hd
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
        have h0x : evZ1 c (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evZ1]
        have h1x : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        have h2x : evZ1 c (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [evZ1]
        have h3x : evZ1 c (MvPolynomial.X 3) = MvPolynomial.C (c : FX) := by simp [evZ1]
        have hCx : evZ1 c (MvPolynomial.C (P.coeff d)) = MvPolynomial.C (P.coeff d) := by simp [evZ1]
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          hCx, h0x, h1x, h2x, h3x]
        have hmon : MvPolynomial.C (P.coeff d) * (MvPolynomial.X (0 : Fin 3) ^ d 0 *
              MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 * MvPolynomial.C (c : FX) ^ d 3) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2])
              (P.coeff d * (c : FX) ^ d 3) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
          simp only [map_mul, map_pow]
          have h0 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 0 = d 0 := rfl
          have h1 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 1 = d 1 := rfl
          have h2 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 2 = d 2 := rfl
          rw [h0, h1, h2]; ring
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        exact hnone d hd
          (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq)
          (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq)
          (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq)
      have hevZ1_gPoly (c : ℕ) : gPoly.map (evZ1 c) = gSpec c G := by
        dsimp only [gPoly, g0, g1, gSpec]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_evZ1_eqToR4]
        have hX1 : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        rw [hX1]
      have hevZ1_g'Poly (c : ℕ) : g'Poly.map (evZ1 c) = gSpecDeriv c G := by
        dsimp only [g'Poly, g1, gSpecDeriv]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_evZ1_eqToR4]
        have hX1 : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        have hX1sq : evZ1 c (MvPolynomial.X 1 ^ 2) = MvPolynomial.X 1 ^ 2 := by simp [evZ1]
        have hX2 : evZ1 c (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [evZ1]
        have h2 : evZ1 c (2 : MvPolynomial (Fin 4) FX) = 2 := map_ofNat _ 2
        rw [hX1, hX1sq, hX2, h2]
      -- `eval31 G R = 0`:
      let n := g'Poly.natDegree
      let R : MvPolynomial (Fin 4) FX := Polynomial.resultant gPoly g'Poly m n
      have hR_vanish : eval31 G R = 0 := by
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1_ne
        have heval_g : eval31Poly G gPoly = 0 := by
          dsimp only [gPoly, g0, g1]
          rw [map_add, map_mul, eval31Poly_eqToR4, eval31Poly_eqToR4]
          have hC1 : eval31Poly G (Polynomial.C (MvPolynomial.X 1)) = y1Star G := by
            simp [eval31Poly, eval31]
          rw [hC1, y1Star]; field_simp [h1ne]; ring
        have heval_g' : eval31Poly G g'Poly = 0 := by
          dsimp only [g'Poly, g1]
          rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
            eval31Poly_eqToR4, eval31Poly_eqToR4, eval31Poly_eqToR4, eval31Poly_eqToR4, map_add]
          have hC1 : eval31Poly G (Polynomial.C (MvPolynomial.X 1)) = y1Star G := by
            simp [eval31Poly, eval31]
          have hC1sq : eval31Poly G (Polynomial.C (MvPolynomial.X 1 ^ 2)) = y1Star G ^ 2 := by
            rw [Polynomial.C_pow, map_pow, hC1]
          have hC2 : eval31Poly G (Polynomial.C (MvPolynomial.X 2)) = y2Star G := by
            simp [eval31Poly, eval31]
          have hCtwo : eval31Poly G (Polynomial.C (2 : MvPolynomial (Fin 4) FX)) = (2 : K0) := by
            simp [eval31Poly, eval31]
          rw [hC1, hC1sq, hC2, hCtwo, y2Star_eq_div G hG1_ne, P2, y1Star, eqDY0_apply, eqDY0_apply]
          simp only [map_sub, map_add, map_mul, map_pow]
          have hrat2 : ∀ (a b da db a' b' : K0), b ≠ 0 → (2 : K0) ≠ 0 →
              da + (db + a') * (-a / b) + b' * (-a / b) ^ 2 +
                2 * b * ((b * a * (a' + db) - b ^ 2 * da - a ^ 2 * b') / (2 * b ^ 3)) = 0 := by
            intro a b da db a' b' hb h2; field_simp [hb, h2]; ring
          exact hrat2 _ _ _ _ _ _ h1ne two_ne_zero_K0
        obtain ⟨a, b, _, _, he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
          gPoly g'Poly le_rfl le_rfl (Or.inl (Nat.ne_of_gt hg_deg_pos))
        have h := congrArg (eval31Poly G) he
        simp only [map_add, map_mul, heval_g, heval_g', mul_zero, add_zero] at h
        simpa [eval31Poly, R] using h.symm
      -- `g'Poly ≠ 0` (since its `y₂`-term is `2 * g1 * X 2` and `G.coeff 1 ≠ 0`):
      have hg'_ne : g'Poly ≠ 0 := by
        intro h0
        have h2ne_FX : (2 : FX) ≠ 0 := by
          intro h; have := (CharP.cast_eq_zero_iff FX p 2).mp h
          have := Nat.le_of_dvd (by decide) this; change p ≤ 2 at this; norm_num [p] at this
        have hg1_ne : g1 ≠ 0 := by
          intro hg10
          have : toR3 (G.coeff 1) = 0 :=
            Polynomial.map_injective insY2 hins_inj (by rw [hmap_eq, Polynomial.map_zero]; exact hg10)
          apply hG1_ne
          have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          have : Polynomial.C (G.coeff 1) = 0 := eJet.injective (by rw [hC1, this, map_zero])
          exact Polynomial.C_eq_zero.mp this
        obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hg1_ne
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hi)
        have hu2 : u 2 = 0 := (hg1_supp i u hu).2.2.1
        -- Coefficient of `u + single 2 1` in `g'Poly.coeff i` is `2 * (g1.coeff i).coeff u ≠ 0`!
        have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin 4) FX) =>
          (f.coeff i).coeff (u + Finsupp.single 2 1)) h0
        dsimp only [g'Poly] at hc
        rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
        have hz1 : ((eqToR4 (eqDX (G.coeff 0))).coeff i).coeff (u + Finsupp.single 2 1) = 0 := by
          by_contra hnz
          have hb := (eqToR4_support_bounds (eqDX (G.coeff 0)) (eqDX (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdx_seed _ (hseed' 0)) i).1
            _ (MvPolynomial.mem_support_iff.mpr hnz)
          simp at hb
        have hz2 : (((eqToR4 (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))) *
            Polynomial.C (MvPolynomial.X 1)).coeff i).coeff (u + Finsupp.single 2 1) = 0 := by
          by_contra hnz
          rw [Polynomial.coeff_mul_C] at hnz
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
            (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
          have hb' : b = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hb)
          have ha2 := (eqToR4_support_bounds (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))
            (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk)
            (fun k => by
              rw [Polynomial.coeff_add]
              exact (MvPolynomial.totalDegree_add _ _).trans
                (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))) i).1 a ha
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hab
          rw [hb'] at h2; simp [ha2.2.2.1] at h2
        have hz3 : (((eqToR4 (eqDY0 (G.coeff 1))) *
            Polynomial.C (MvPolynomial.X 1 ^ 2)).coeff i).coeff (u + Finsupp.single 2 1) = 0 := by
          by_contra hnz
          rw [Polynomial.coeff_mul_C] at hnz
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
            (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
          have hb' : b = Finsupp.single 1 2 := Finset.mem_singleton.mp (by
            have hsq : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) FX) ^ 2 =
                MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
              simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
            rw [hsq] at hb; exact MvPolynomial.support_monomial_subset hb)
          have ha2 := (eqToR4_support_bounds (eqDY0 (G.coeff 1)) (eqDY0 (G.coeff 1)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdy_seed _ (hseed' 1)) i).1 a ha
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hab
          rw [hb'] at h2; simp [ha2.2.2.1] at h2
        rw [hz1, hz2, hz3, zero_add, zero_add, zero_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, MvPolynomial.coeff_mul_X',
          if_pos (by simp), add_tsub_cancel_right,
          show (2 : MvPolynomial (Fin 4) FX) = MvPolynomial.C 2 from rfl,
          MvPolynomial.coeff_C_mul] at hc
        exact mul_ne_zero h2ne_FX (MvPolynomial.mem_support_iff.mp hu) hc
      -- Handle `n = 0` (`g'Poly.natDegree = 0`) via `tinyCurve`!
      by_cases hn0 : n = 0
      · have hR_eq : R = g'Poly.coeff 0 ^ m := by
          dsimp only [R]; rw [hn0, Polynomial.resultant_zero_right_deg]
        have hcoeff0_ne : g'Poly.coeff 0 ≠ 0 := by
          intro h0; apply hg'_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, h0, map_zero]
        have hcoeff0_eval : eval31 G (g'Poly.coeff 0) = 0 := by
          rw [hR_eq, map_pow] at hR_vanish
          exact eq_zero_of_pow_eq_zero hR_vanish
        have hcoeff0_d3 : (g'Poly.coeff 0).degreeOf 3 ≤ s := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
          exact (hg'_supp 0 e he).2.2
        obtain ⟨c, hc⟩ := exists_nat_evZ1_ne_zero [g'Poly.coeff 0]
          (by intro P hP; simp only [List.mem_singleton] at hP; subst hP; exact hcoeff0_ne)
          (by simp; nlinarith)
        let Qt := evZ1 c (g'Poly.coeff 0)
        have hQt_ne : Qt ≠ 0 := hc (g'Poly.coeff 0) (by simp)
        have hQt_tot : Qt.totalDegree ≤ a := by
          apply Finset.sup_le; intro e he
          obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c _ e he
          have hb := (hg'_supp 0 d hd).1
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
        have hQt_d2_le : Qt.degreeOf 2 ≤ 1 := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
          obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c _ e he
          have hb := (hg'_supp 0 d hd).2.1; omega
        have hQt_eval : evalQ0 G Qt = 0 :=
          evalQ0_evZ1_eq_zero hjac hd0 _ (hcoeff0_d3.trans_lt hs_p) hcoeff0_eval c
        have hQt_d2_pos : 1 ≤ Qt.degreeOf 2 := by
          by_contra hlt
          have h0 : Qt.degreeOf 2 = 0 := by omega
          exact evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_ne h0
            (hQt_tot.trans_lt (by nlinarith)) hQt_eval
        have hQt_sep_ne : MvPolynomial.pderiv 2 Qt ≠ 0 := by
          obtain ⟨e, he, he2⟩ : ∃ e ∈ Qt.support, e 2 = 1 := by
            have hne : Qt.support.Nonempty := MvPolynomial.support_nonempty.mpr hQt_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Qt.support hne (fun e => e 2)
            have : Qt.degreeOf 2 = 1 := by omega
            exact ⟨e, he, by rw [← this, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
          intro hz
          have hc' := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 2 1)) hz
          simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc'
          have hadd : e - Finsupp.single 2 1 + Finsupp.single 2 1 = e := by
            ext j; by_cases hj : j = 2
            · subst hj; simp [he2]
            · simp [hj]
          have h0 : (e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 = 0 := by simp [he2]
          rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc'
          exact MvPolynomial.mem_support_iff.mp he hc'
        have hQt_sep_d2 : (MvPolynomial.pderiv 2 Qt).degreeOf 2 = 0 := by
          have := degreeOf_pderiv_lt (by omega : 0 < Qt.degreeOf 2)
          omega
        have hQt_sep_tot : (MvPolynomial.pderiv 2 Qt).totalDegree < p := by
          have hle : (MvPolynomial.pderiv 2 Qt).totalDegree ≤ Qt.totalDegree := by
            apply Finset.sup_le; intro e he
            have hne : Qt.coeff (e + Finsupp.single 2 1) ≠ 0 := by
              intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
            have hb := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
            simp at hb; omega
          exact (hle.trans hQt_tot).trans_lt (by nlinarith)
        exact DegenerateCaseTightGen.tinyCurve Qt hQt_ne hQt_tot hQt_d2_pos hQt_d2_le hQt_eval
          (evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_sep_ne hQt_sep_d2 hQt_sep_tot)
      -- Main case: `1 ≤ n ≤ s`!
      have hn_pos : 1 ≤ n := by omega
      -- Set up `gK3` irreducibility (for `P3 = disc` and `P4 = res(g0, g1)` nonvanishing):
      let K3 := FractionRing R3
      let inc3 : R3 →+* K3 := algebraMap R3 K3
      let g3 : Polynomial R3 := eJet G
      have hg3_irr : Irreducible g3 := (MulEquiv.irreducible_iff eJet).mpr hprime.irreducible
      have hg3_deg : g3.natDegree = m := by
        dsimp only [m]; rw [hg_eq, Polynomial.natDegree_map_eq_of_injective hins_inj]
      have hg3_prim : g3.IsPrimitive := hg3_irr.isPrimitive (by rw [hg3_deg]; omega)
      let gK3 : Polynomial K3 := g3.map inc3
      have hgK3_irr : Irreducible gK3 :=
        hg3_prim.irreducible_iff_irreducible_map_fraction_map.mp hg3_irr
      have hgK3_deg : gK3.natDegree = m := by
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3), hg3_deg]
      have hgK3_not_dvd_1 : ¬ (gK3 ∣ (toR3 (G.coeff 1)).map inc3) := by
        intro hdvd
        obtain ⟨r3, hr3⟩ := hg3_prim.dvd_of_fraction_map_dvd_fraction_map hdvd
        have hG_dvd : G ∣ Polynomial.C (G.coeff 1) := by
          refine ⟨eJet.symm r3, eJet.injective ?_⟩
          rw [map_mul, eJet.apply_symm_apply]
          have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          rw [hC1]; exact hr3
        have hC1_ne : Polynomial.C (G.coeff 1) ≠ 0 := Polynomial.C_ne_zero.mpr hG1_ne
        obtain ⟨u, hu⟩ := hG_dvd
        have hu_ne : u ≠ 0 := fun hz => hC1_ne (by rw [hu, hz, mul_zero])
        have hnd := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hprime.ne_zero hu_ne, hslope] at hnd
        omega
      -- Define the 4 bad polynomials `P1, P2, P3, P4 : MvPolynomial (Fin 4) FX`:
      let P1 := gPoly.leadingCoeff
      let P2 := g'Poly.leadingCoeff
      let P3 := Polynomial.resultant gPoly gPoly.derivative m (m - 1)
      let m0 := g0.natDegree
      let m1 := g1.natDegree
      let P4 := Polynomial.resultant g0 g1 m0 m1
      have hP1_ne : P1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; have : m = 0 := by dsimp only [m]; rw [h0, Polynomial.natDegree_zero]
        omega)
      have hP2_ne : P2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg'_ne
      have hP3_ne : P3 ≠ 0 := by
        -- `gK3` is irreducible of degree `1 ≤ m ≤ s < p`, so `gK3.derivative ≠ 0` and coprime to `gK3`!
        have hm_ne : ((m : ℕ) : K3) ≠ 0 := by
          have hcharK3 : CharP K3 p :=
            charP_of_injective_ringHom (f := inc3.comp (MvPolynomial.C : FX →+* R3))
              ((IsFractionRing.injective R3 K3).comp (MvPolynomial.C_injective (σ := Fin 3) (R := FX))) p
          intro hm0
          have hdvd := (CharP.cast_eq_zero_iff K3 p m).mp hm0
          have := Nat.le_of_dvd hg_deg_pos hdvd; omega
        have hcast_m : ((m - 1 : ℕ) : K3) + 1 = (m : K3) := by
          calc ((m - 1 : ℕ) : K3) + 1 = (((m - 1 + 1 : ℕ) : K3)) := by push_cast; rfl
            _ = (m : K3) := congrArg Nat.cast (by omega)
        have hlc_ne : gK3.coeff m ≠ 0 := by
          rw [← hgK3_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hgK3_irr.ne_zero
        have hgK3_deriv_ne : gK3.derivative ≠ 0 := by
          intro h0
          have hc := congrArg (fun f : Polynomial K3 => f.coeff (m - 1)) h0
          rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
            show m - 1 + 1 = m by omega, hcast_m] at hc
          exact mul_ne_zero hlc_ne hm_ne hc
        have hdeg_deriv : gK3.derivative.natDegree = m - 1 := by
          have hle : gK3.derivative.natDegree ≤ m - 1 := by
            rw [← hgK3_deg]; exact Polynomial.natDegree_derivative_le gK3
          have hge : m - 1 ≤ gK3.derivative.natDegree := by
            apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, hcast_m]
            exact mul_ne_zero hlc_ne hm_ne
          omega
        have hcop : IsCoprime gK3 gK3.derivative := by
          apply hgK3_irr.coprime_iff_not_dvd.mpr
          intro hdvd
          have hle := Polynomial.natDegree_le_of_dvd hdvd hgK3_deriv_ne
          omega
        have hres_ne : Polynomial.resultant gK3 gK3.derivative m (m - 1) ≠ 0 := by
          rw [← hdeg_deriv, ← hgK3_deg]; exact Polynomial.resultant_ne_zero gK3 gK3.derivative hcop
        intro hP30
        apply hres_ne
        have hP3_img : insY2 (Polynomial.resultant g3 g3.derivative m (m - 1)) = P3 := by
          dsimp only [P3]; rw [hg_eq, Polynomial.derivative_map, Polynomial.resultant_map_map]
        have hR3_0 : Polynomial.resultant g3 g3.derivative m (m - 1) = 0 :=
          hins_inj (hP3_img.trans (hP30.trans (map_zero insY2).symm))
        have : Polynomial.resultant gK3 gK3.derivative m (m - 1) =
            inc3 (Polynomial.resultant g3 g3.derivative m (m - 1)) := by
          dsimp only [gK3]; rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
        rw [this, hR3_0, map_zero]
      have hP4_ne : P4 ≠ 0 := by
        let f0 : Polynomial K3 := (toR3 (G.coeff 0)).map inc3
        let f1 : Polynomial K3 := (toR3 (G.coeff 1)).map inc3
        have hf0_ne : f0 ≠ 0 := by
          intro h0
          have ht0 : toR3 (G.coeff 0) = 0 :=
            Polynomial.map_injective inc3 (IsFractionRing.injective R3 K3) (by simpa [f0] using h0)
          apply hG0_ne
          have hC0 : eJet (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0) := by
            change jetToZ0 (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          exact Polynomial.C_eq_zero.mp (eJet.injective (by rw [hC0, ht0, map_zero]))
        have hf1_ne : f1 ≠ 0 := by
          intro h0
          have ht1 : toR3 (G.coeff 1) = 0 :=
            Polynomial.map_injective inc3 (IsFractionRing.injective R3 K3) (by simpa [f1] using h0)
          apply hG1_ne
          have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          exact Polynomial.C_eq_zero.mp (eJet.injective (by rw [hC1, ht1, map_zero]))
        have hcop01 : IsCoprime f0 f1 := by
          apply EuclideanDomain.isCoprime_of_dvd (fun h => hf0_ne h.1)
          intro q hq_nu _ hq0 hq1
          have hgK3_eq : gK3 = f0 + f1 * Polynomial.C (inc3 (MvPolynomial.X 1)) := by
            have hG_eq : G = Polynomial.C (G.coeff 0) + Polynomial.X * Polynomial.C (G.coeff 1) := by
              apply Polynomial.ext; intro k
              match k with
              | 0 => simp
              | 1 => simp
              | k + 2 =>
                simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
                  show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have heG : g3 = toR3 (G.coeff 0) + Polynomial.C (MvPolynomial.X 1) * toR3 (G.coeff 1) := by
              change jetToZ0 G = _
              rw [hG_eq, map_add, map_mul]
              simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
            dsimp only [gK3, f0, f1]
            rw [heG, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
            ring
          have hq_dvd_g : q ∣ gK3 := by
            rw [hgK3_eq]; exact dvd_add hq0 (dvd_mul_of_dvd_left hq1 _)
          rcases hq_dvd_g with ⟨r, hr⟩
          rcases hgK3_irr.isUnit_or_isUnit hr with hu | hu
          · exact hq_nu hu
          · have hg_dvd_q : gK3 ∣ q := ⟨((hu.unit⁻¹ : (Polynomial K3)ˣ) : Polynomial K3), by
              rw [hr, mul_assoc]; simp⟩
            exact hgK3_not_dvd_1 (hg_dvd_q.trans hq1)
        have hm0_eq : f0.natDegree = m0 := by
          dsimp only [f0, m0, g0]
          rw [← hmap_eq, Polynomial.natDegree_map_eq_of_injective hins_inj,
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3)]
        have hm1_eq : f1.natDegree = m1 := by
          dsimp only [f1, m1, g1]
          rw [← hmap_eq, Polynomial.natDegree_map_eq_of_injective hins_inj,
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3)]
        have hres01_ne : Polynomial.resultant f0 f1 m0 m1 ≠ 0 := by
          rw [← hm0_eq, ← hm1_eq]; exact Polynomial.resultant_ne_zero f0 f1 hcop01
        intro hP40
        apply hres01_ne
        have hP4_img : insY2 (Polynomial.resultant (toR3 (G.coeff 0)) (toR3 (G.coeff 1)) m0 m1) = P4 := by
          dsimp only [P4, g0, g1]; rw [← hmap_eq, ← hmap_eq, Polynomial.resultant_map_map]
        have hR3_0 : Polynomial.resultant (toR3 (G.coeff 0)) (toR3 (G.coeff 1)) m0 m1 = 0 :=
          hins_inj (hP4_img.trans (hP40.trans (map_zero insY2).symm))
        have : Polynomial.resultant f0 f1 m0 m1 =
            inc3 (Polynomial.resultant (toR3 (G.coeff 0)) (toR3 (G.coeff 1)) m0 m1) := by
          dsimp only [f0, f1]; rw [Polynomial.resultant_map_map]
        rw [this, hR3_0, map_zero]
      -- Degree bounds in `z₁` (var 3) for `P1, P2, P3, P4`:
      have hP1_d3 : P1.degreeOf 3 ≤ s := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        exact (hg_supp m e he).2.2
      have hP2_d3 : P2.degreeOf 3 ≤ s := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        exact (hg'_supp n e he).2.2
      have hdg_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (gPoly.derivative.coeff i).support) :
          e 0 + e 1 + e 2 ≤ a ∧ e 2 = 0 ∧ e 3 ≤ s := by
        rw [Polynomial.coeff_derivative] at he
        have he' : e ∈ (gPoly.coeff (i + 1)).support := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp he (by
            rw [show ((i : MvPolynomial (Fin 4) FX) + 1) = MvPolynomial.C ((i : FX) + 1) from by simp,
              mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
        exact hg_supp (i + 1) e he'
      have hP3_d3 : P3.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly gPoly.derivative m (m - 1) s s
          (fun i _ e he => (hg_supp i e he).2.2) (fun i _ e he => (hdg_supp i e he).2.2)
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        have hm1 : m - 1 ≤ s := by omega
        exact (hb e he).trans (by nlinarith)
      have hP4_d3 : P4.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w g0 g1 m0 m1 s s
          (fun i _ e he => (hg0_supp i e he).2.2.2) (fun i _ e he => (hg1_supp i e he).2.2.2)
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        have hm1 : m - 1 ≤ s := by omega
        exact (hb e he).trans (by nlinarith)
      -- Pick `c : ℕ` avoiding all 4 bad polynomials `P1, P2, P3, P4`!
      obtain ⟨c, hc⟩ := exists_nat_evZ1_ne_zero [P1, P2, P3, P4]
        (by intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl | rfl | rfl <;> assumption)
        (by simp; nlinarith)
      have hc1 : evZ1 c P1 ≠ 0 := hc P1 (by simp)
      have hc2 : evZ1 c P2 ≠ 0 := hc P2 (by simp)
      have hc3 : evZ1 c P3 ≠ 0 := hc P3 (by simp)
      have hc4 : evZ1 c P4 ≠ 0 := hc P4 (by simp)
      -- Specialization degrees:
      have hgC_deg : (gSpec c G).natDegree = m := by
        rw [← hevZ1_gPoly c]
        exact le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hc1))
      have hgC'_deg : (gSpecDeriv c G).natDegree = n := by
        rw [← hevZ1_g'Poly c]
        exact le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hc2))
      have hlc1_eq : (gSpec c G).leadingCoeff = evZ1 c P1 := by
        rw [Polynomial.leadingCoeff, hgC_deg, ← hevZ1_gPoly c, Polynomial.coeff_map]; rfl
      have hlc2_eq : (gSpecDeriv c G).leadingCoeff = evZ1 c P2 := by
        rw [Polynomial.leadingCoeff, hgC'_deg, ← hevZ1_g'Poly c, Polynomial.coeff_map]; rfl
      -- Degree bounds on `lc1, lc2, Rc, disc`:
      have hlc1_tot : (gSpec c G).leadingCoeff.totalDegree ≤ a := by
        rw [hlc1_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P1 e he
        have hb := (hg_supp m d hd).1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hlc1_d2 : (gSpec c G).leadingCoeff.degreeOf 2 = 0 := by
        rw [hlc1_eq, degreeOf_eq_zero_iff_support]; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c P1 e he
        have hb := (hg_supp m d hd).2.1; omega
      have hlc2_tot : (gSpecDeriv c G).leadingCoeff.totalDegree ≤ a := by
        rw [hlc2_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P2 e he
        have hb := (hg'_supp n d hd).1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hlc2_d2 : (gSpecDeriv c G).leadingCoeff.degreeOf 2 ≤ 1 := by
        rw [hlc2_eq, MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c P2 e he
        have hb := (hg'_supp n d hd).2.1; omega
      -- If `evalQ0 G (gSpecDeriv c G).leadingCoeff = 0`, we immediately get `tinyCurve`!
      by_cases hlc2_ev : evalQ0 G (gSpecDeriv c G).leadingCoeff = 0
      · let Qt := (gSpecDeriv c G).leadingCoeff
        have hQt_ne : Qt ≠ 0 := by dsimp only [Qt]; rw [hlc2_eq]; exact hc2
        have hQt_d2_pos : 1 ≤ Qt.degreeOf 2 := by
          by_contra hlt
          have h0 : Qt.degreeOf 2 = 0 := by omega
          exact evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_ne h0
            (hlc2_tot.trans_lt (by nlinarith)) hlc2_ev
        have hQt_sep_ne : MvPolynomial.pderiv 2 Qt ≠ 0 := by
          obtain ⟨e, he, he2⟩ : ∃ e ∈ Qt.support, e 2 = 1 := by
            have hne : Qt.support.Nonempty := MvPolynomial.support_nonempty.mpr hQt_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Qt.support hne (fun e => e 2)
            have : Qt.degreeOf 2 = 1 := by dsimp only [Qt] at hQt_d2_pos ⊢; omega
            exact ⟨e, he, by rw [← this, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
          intro hz
          have hc' := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 2 1)) hz
          simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc'
          have hadd : e - Finsupp.single 2 1 + Finsupp.single 2 1 = e := by
            ext j; by_cases hj : j = 2
            · subst hj; simp [he2]
            · simp [hj]
          have h0 : (e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 = 0 := by simp [he2]
          rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc'
          exact MvPolynomial.mem_support_iff.mp he hc'
        have hQt_sep_d2 : (MvPolynomial.pderiv 2 Qt).degreeOf 2 = 0 := by
          have := degreeOf_pderiv_lt (by omega : 0 < Qt.degreeOf 2)
          dsimp only [Qt] at this ⊢; omega
        have hQt_sep_tot : (MvPolynomial.pderiv 2 Qt).totalDegree < p := by
          have hle : (MvPolynomial.pderiv 2 Qt).totalDegree ≤ Qt.totalDegree := by
            apply Finset.sup_le; intro e he
            have hne : Qt.coeff (e + Finsupp.single 2 1) ≠ 0 := by
              intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
            have hb := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
            simp at hb; omega
          exact (hle.trans hlc2_tot).trans_lt (by nlinarith)
        exact DegenerateCaseTightGen.tinyCurve Qt hQt_ne hlc2_tot hQt_d2_pos hlc2_d2 hlc2_ev
          (evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_sep_ne hQt_sep_d2 hQt_sep_tot)
      -- Otherwise `evalQ0 G lc2 ≠ 0` → `phantomOneSeed`!
      have hRc_eq : Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n = evZ1 c R := by
        dsimp only [R]; rw [← hevZ1_gPoly c, ← hevZ1_g'Poly c, Polynomial.resultant_map_map]
      have hR_y012 : ∀ e ∈ R.support, e 0 + e 1 + e 2 ≤ 2 * a * s := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 0 + e 1 + e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp; omega }
        have hb := resultant_weight_le w gPoly g'Poly m n a a
          (fun i _ e he => (hg_supp i e he).1) (fun i _ e he => (hg'_supp i e he).1)
        intro e he; exact (hb e he).trans (by nlinarith)
      have hR_d2 : R.degreeOf 2 ≤ s := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly g'Poly m n 0 1
          (fun i _ e he => le_of_eq (hg_supp i e he).2.1) (fun i _ e he => (hg'_supp i e he).2.1)
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun e he => (hb e he).trans (by omega)
      have hR_d3 : R.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly g'Poly m n s s
          (fun i _ e he => (hg_supp i e he).2.2) (fun i _ e he => (hg'_supp i e he).2.2)
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun e he => (hb e he).trans (by nlinarith)
      have hRc_tot : (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).totalDegree ≤ 2 * a * s := by
        rw [hRc_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c R e he
        have hb := hR_y012 d hd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hRc_d2 : (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).degreeOf 2 ≤ s := by
        rw [hRc_eq, MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c R e he
        have hb := (le_degreeOf_of_mem_support 2 hd).trans hR_d2; omega
      have hRc_eval : evalQ0 G (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n) = 0 := by
        rw [hRc_eq]; exact evalQ0_evZ1_eq_zero hjac hd0 R (by nlinarith) hR_vanish c
      have hdisc_eq : Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1) = evZ1 c P3 := by
        dsimp only [P3]; rw [← hevZ1_gPoly c, Polynomial.derivative_map, Polynomial.resultant_map_map]
      have hdisc_tot : (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).totalDegree ≤ 2 * a * s - a := by
        rw [hdisc_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P3 e he
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 0 + e 1 + e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp; omega }
        have hb := resultant_weight_le w gPoly gPoly.derivative m (m - 1) a a
          (fun i _ u hu => (hg_supp i u hu).1) (fun i _ u hu => (hdg_supp i u hu).1) d hd
        change d 0 + d 1 + d 2 ≤ (m - 1) * a + m * a at hb
        have : (m - 1) * a + m * a ≤ 2 * a * s - a := by
          have h1 : (m - 1) * a + a = m * a := by
            rw [show (m - 1) * a + a = ((m - 1) + 1) * a from by ring, Nat.sub_add_cancel hg_deg_pos]
          have h2 : 2 * (m * a) ≤ 2 * a * s := by nlinarith
          omega
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hdisc_d2 : (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).degreeOf 2 = 0 := by
        rw [hdisc_eq, degreeOf_eq_zero_iff_support]; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c P3 e he
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly gPoly.derivative m (m - 1) 0 0
          (fun i _ u hu => le_of_eq (hg_supp i u hu).2.1) (fun i _ u hu => le_of_eq (hdg_supp i u hu).2.1) d hd
        change d 2 ≤ (m - 1) * 0 + m * 0 at hb; omega
      have hlc1_ev_ne : evalQ0 G (gSpec c G).leadingCoeff ≠ 0 :=
        evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 (hlc1_eq.symm ▸ hc1) hlc1_d2
          (hlc1_tot.trans_lt (by nlinarith))
      have hdisc_ev_ne : evalQ0 G (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)) ≠ 0 :=
        evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 (hdisc_eq.symm ▸ hc3) hdisc_d2
          (hdisc_tot.trans_lt (by
            have : 2 * a * s - a ≤ 4 * s ^ 2 + 2 * a * s := by omega
            omega))
      -- Extract univariate `U₀ : Polynomial FX` from `evZ1 c P4`:
      let toY0 : MvPolynomial (Fin 3) FX →+* Polynomial FX :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
      let U₀ : Polynomial FX := toY0 (evZ1 c P4)
      have hP4_only_y0 : ∀ e ∈ (evZ1 c P4).support, e 0 ≤ (2 * a - 1) * s ∧ e 1 = 0 ∧ e 2 = 0 := by
        intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P4 e he
        let w0 : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun u => u 0
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        let w12 : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun u => u 1 + u 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp; omega }
        have hb0 := resultant_weight_le w0 g0 g1 m0 m1 a (a - 1)
          (fun i _ u hu => (hg0_supp i u hu).1) (fun i _ u hu => (hg1_supp i u hu).1) d hd
        have hb12 := resultant_weight_le w12 g0 g1 m0 m1 0 0
          (fun i _ u hu => by have := hg0_supp i u hu; change u 1 + u 2 ≤ 0; omega)
          (fun i _ u hu => by have := hg1_supp i u hu; change u 1 + u 2 ≤ 0; omega) d hd
        change d 0 ≤ m1 * a + m0 * (a - 1) at hb0
        have : m1 * a + m0 * (a - 1) ≤ (2 * a - 1) * s := by
          have h1 : m1 * a ≤ s * a := Nat.mul_le_mul_right a hg1_deg_le
          have h2 : m0 * (a - 1) ≤ s * (a - 1) := Nat.mul_le_mul_right (a - 1) hg0_deg_le
          have h3 : a + (a - 1) = 2 * a - 1 := by omega
          nlinarith
        change d 1 + d 2 ≤ m1 * 0 + m0 * 0 at hb12
        omega
      have hU0_lift : U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0) = evZ1 c P4 := by
        dsimp only [U₀]
        conv_rhs => rw [(evZ1 c P4).as_sum]
        conv_lhs =>
          rw [(evZ1 c P4).as_sum, map_sum, ← Polynomial.coe_eval₂RingHom, map_sum]
        apply Finset.sum_congr rfl; intro e he
        have hb := hP4_only_y0 e he
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
          hb.2.1, hb.2.2, pow_zero, pow_zero, mul_one, mul_one]
        simp [toY0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hU0_ne : U₀ ≠ 0 := fun h0 => hc4 (by rw [← hU0_lift, h0, Polynomial.eval₂_zero])
      have hU0_deg : U₀.natDegree ≤ (2 * a - 1) * s := by
        dsimp only [U₀]
        rw [(evZ1 c P4).as_sum, map_sum]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e he => ?_)
        have hb := hP4_only_y0 e he
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
          hb.2.1, hb.2.2, pow_zero, pow_zero, mul_one, mul_one]
        simp only [map_mul, map_pow, toY0, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero]
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hb.1
      have hU0_comb : ∃ a b : Polynomial (MvPolynomial (Fin 3) FX),
          a * eq1ToR3 (specEqn c (G.coeff 0)) + b * eq1ToR3 (specEqn c (G.coeff 1)) =
            Polynomial.C (U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0)) := by
        rw [hU0_lift]
        by_cases h01 : 0 < m0 ∨ 0 < m1
        · obtain ⟨a4, b4, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
            g0 g1 le_rfl le_rfl (by rcases h01 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
          refine ⟨a4.map (evZ1 c), b4.map (evZ1 c), ?_⟩
          have hbez' : a4 * g0 + b4 * g1 = Polynomial.C P4 := by
            rw [mul_comm a4 g0, mul_comm b4 g1]; exact hbez
          have hm := congrArg (Polynomial.map (evZ1 c)) hbez'
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hm
          rw [show g0.map (evZ1 c) = eq1ToR3 (specEqn c (G.coeff 0)) from map_evZ1_eqToR4 c (G.coeff 0),
            show g1.map (evZ1 c) = eq1ToR3 (specEqn c (G.coeff 1)) from map_evZ1_eqToR4 c (G.coeff 1)] at hm
          exact hm
        · have hm0 : m0 = 0 := by omega
          have hm1 : m1 = 0 := by omega
          have hP4_one : P4 = 1 := by
            dsimp only [P4]; rw [hm0, hm1, Polynomial.resultant_zero_left_deg, pow_zero]
          -- Wait: if `m0 = 0` and `m1 = 0`, then `g0` and `g1` have `z₀`-degree `0`, contradicting `0 < m`!
          exfalso
          have hg_deg0 : m = 0 := by
            apply Nat.eq_zero_of_le_zero
            apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
            dsimp only [gPoly]
            rw [Polynomial.coeff_add, Polynomial.coeff_mul_C,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g0.natDegree < i),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g1.natDegree < i)]
            simp
          omega
      exact DegenerateCaseTightGen.phantomOneSeed c m n U₀ hg_deg_pos hg_deg_le hn_pos hg'_deg_le
        hgC_deg hgC'_deg hRc_tot hRc_d2 hRc_eval hlc1_tot hlc1_d2 hlc1_ev_ne
        hlc2_tot hlc2_d2 hlc2_ev hdisc_tot hdisc_d2 hdisc_ev_ne hU0_ne hU0_deg hU0_comb

end

end Koala6974.Band74U.Order2Small

end Band74U
