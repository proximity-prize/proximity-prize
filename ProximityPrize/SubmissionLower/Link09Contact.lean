import ProximityPrize.SubmissionLower.Link09Pole

-- Jet4_Defs
set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace Koala6978.Jet4
noncomputable section
open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open scoped BigOperators
open scoped Classical in
structure CountMessages (w : K1.I → K1.K) (Γ : Finset K1.K)
    (s : K1.K → Polynomial K1.K) : Prop where
  distinct : Set.InjOn s (Γ : Set K1.K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ 133458
  capacity : ∀ Δ : Finset K1.K, Δ ⊆ Γ → ∀ d : ℕ,
    (∀ i : K1.I, (∃ γ ∈ Δ, (s γ).eval (K1.node i) ≠ w i) →
      (Δ.filter fun γ => (s γ).eval (K1.node i) = w i).card ≤ d) →
    46194 * Δ.card ≤ 82492 * d + 46194
theorem CountMessages.mono {w Γ s} (h : CountMessages w Γ s)
    {C : Finset K1.K} (sub : C ⊆ Γ) : CountMessages w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ),
    fun Δ hΔ => h.capacity Δ (hΔ.trans sub)⟩
end
end Koala6978.Jet4
end
-- Jet4_TaylorChart5
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Koala6978.Jet4.AlgGeo
noncomputable section
open Polynomial MvPolynomial Finset
open Koala6978.Jet4
open scoped BigOperators
def separant5 (f : Row5) : Row5 :=
  MvPolynomial.pderiv (4 : Fin 5) f
def RegularAt5 (f : Row5) (S : Polynomial K1_13.Geom) : Prop :=
  K1_13.atJet (separant5 f) S ≠ 0
def partialFlow5 (U : Row5) : Row5 :=
  coeffDerivRow U +
    ∑ i : Fin 4,
      MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
        MvPolynomial.pderiv i.castSucc U * MvPolynomial.X i.succ
def flowNumerator5 (f U : Row5) : Row5 :=
  separant5 f * partialFlow5 U - MvPolynomial.pderiv (4 : Fin 5) U * partialFlow5 f
def clearedStep5 (f : Row5) (k : ℕ) (U : Row5) : Row5 :=
  separant5 f * flowNumerator5 f U -
    MvPolynomial.C ((2 * k : ℕ) : Polynomial K1_13.Geom) *
      flowNumerator5 f (separant5 f) * U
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
private abbrev constants5 : K1_13.Geom →+* K1_13_6.GenericField :=
  polyToGeneric.comp Polynomial.C
private abbrev center5 : K1_13_6.GenericField :=
  polyToGeneric Polynomial.X
def chartDenom5 (L : ℕ) (f : Row5) : Row5 :=
  separant5 f ^ (2 * L)
def chartNum5 (L : ℕ) (f : Row5) (i : Fin L) : Row5 :=
  if h : i.val < 5 then
    chartDenom5 L f * MvPolynomial.X ⟨i.val, h⟩
  else
    MvPolynomial.C (Polynomial.C (i.val.factorial : K1_13.Geom)⁻¹) *
      (separant5 f ^ (2 * (L - i.val)) * jetNumerator5 f i.val)
def valueCut5 (L : ℕ) (f : Row5) (x a : K1.K) : GeoJets5 :=
  MvPolynomial.C (-constants5 (K1_13.embed a)) * toGenericField5 (chartDenom5 L f) +
    ∑ i : Fin L,
      MvPolynomial.C ((constants5 (K1_13.embed x) - center5) ^ i.val) *
        toGenericField5 (chartNum5 L f i)
end
end Koala6978.Jet4.AlgGeo
end
