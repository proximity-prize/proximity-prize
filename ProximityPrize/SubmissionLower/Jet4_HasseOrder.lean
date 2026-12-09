import ProximityPrize.SubmissionLower.Jet4_Defs
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-!
# Multi-Index Hasse Derivatives, Symbolic Order, and Char-`p`-Safe Total Derivative

Provides the foundational differential-algebraic primitives for Operation Mog-6978 (`JetVariable 4`):
- `multiOrder`: total multi-index order `|α| = ∑ i, α i`.
- `hasseDeriv`: multi-index Hasse derivative `D^α : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R`
  valid in arbitrary characteristic `p`.
- `VanishesTo`: Hasse-derivative vanishing order `∀ |α| < r, D^α Q ∈ P`.
- `exists_proper_hasse_cut` (Lemma 1.4): minimal-order proper cut `D^α Q ∉ P` preserving
  `OrderAtGeo5` (`≥ r - |α|`) and degree (`≤ Q.totalDegree - |α|`).
- `mem_maximalIdeal_pow_of_vanishesTo`: over any `[Field k] [PerfectField k]`, Hasse vanishing
  implies local vanishing `algebraMap Q ∈ m_P^r` in `Localization.AtPrime P`.
- `totalDeriv` (`D_x : K1_13.Row n → K1_13.Row (n + 1)`), `totalDeriv_jet`, and
  `contraction_preserves_height_and_marks` for prolongation steps (`Step 2C` / `Step 3B`).
-/

namespace Koala6978.Jet4.AlgGeo

noncomputable section

open Polynomial MvPolynomial Finset
open Koala6978.Jet4
open scoped BigOperators

/-! ### Multi-Index Order and Hasse Derivatives -/

/-- Total multi-index order `|α| = ∑ i, α i`. -/
def multiOrder {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  α.sum fun _ k => k

@[simp]
theorem multiOrder_zero {n : ℕ} : multiOrder (0 : Fin n →₀ ℕ) = 0 := by
  simp [multiOrder]

theorem multiOrder_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    multiOrder (α + β) = multiOrder α + multiOrder β := by
  classical
  simp only [multiOrder]
  rw [Finsupp.sum_add_index'] <;> simp

theorem multiOrder_eq_sum_univ {n : ℕ} (α : Fin n →₀ ℕ) :
    multiOrder α = ∑ i : Fin n, α i := by
  simp [multiOrder, Finsupp.sum_fintype]

/-- The formal Taylor shift `f(y) ↦ f(y + t)` as an `R`-algebra homomorphism
`R[y₀..y_{n-1}] →ₐ[R] (R[y₀..y_{n-1}])[t₀..t_{n-1}]`. -/
def taylorAlgHom (n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
  MvPolynomial.aeval fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i

/-- Multi-index Hasse derivative `D^α` in arbitrary characteristic. -/
def hasseDeriv {n : ℕ} {R : Type*} [CommSemiring R] (α : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  { toFun := fun P => (taylorAlgHom n R P).coeff α
    map_add' := fun P Q => by simp [map_add]
    map_smul' := fun r P => by
      simp only [RingHom.id_apply, AlgHom.map_smul_of_tower]
      have hsm : r • taylorAlgHom n R P =
          (MvPolynomial.C (σ := Fin n) r) • taylorAlgHom n R P := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hsm, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.C_mul'] }

theorem taylorAlgHom_apply_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    (taylorAlgHom n R P).coeff α = hasseDeriv α P :=
  rfl

theorem hasseDeriv_C {n : ℕ} {R : Type*} [CommSemiring R] (α : Fin n →₀ ℕ) (r : R) :
    hasseDeriv α (MvPolynomial.C r) = if α = 0 then MvPolynomial.C r else 0 := by
  simp only [hasseDeriv, LinearMap.coe_mk, AddHom.coe_mk, taylorAlgHom, MvPolynomial.aeval_C]
  change (MvPolynomial.C (MvPolynomial.C r)).coeff α = _
  rw [MvPolynomial.coeff_C]
  by_cases h : α = 0
  · subst h; simp
  · simp [h, Ne.symm h]

theorem hasseDeriv_zero {n : ℕ} {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin n) R) :
    hasseDeriv 0 P = P := by
  have hev : (MvPolynomial.eval (0 : Fin n → MvPolynomial (Fin n) R)).comp
      (taylorAlgHom n R).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [taylorAlgHom]
    · intro i
      simp [taylorAlgHom]
  have h1 := RingHom.congr_fun hev P
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply] at h1
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h1
  exact h1

private theorem prod_monomial_finset {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

/-- Explicit monomial-coefficient formula for `hasseDeriv α P`:
`(hasseDeriv α P).coeff m = (∏ i, (m i + α i).choose (α i)) * P.coeff (m + α)`. -/
theorem coeff_hasseDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (hasseDeriv α P).coeff m =
      ((∏ i : Fin n, (m i + α i).choose (α i) : ℕ) : R) * P.coeff (m + α) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : taylorAlgHom n R (MvPolynomial.monomial d c) =
        MvPolynomial.C (MvPolynomial.C c) *
          ∏ i : Fin n, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i) ^ d i := by
      rw [MvPolynomial.monomial_eq, map_mul]
      congr 1
      · simp [taylorAlgHom]
      · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        exact Finset.prod_congr rfl fun i _ => by simp [taylorAlgHom]
    have hbin : ∀ i : Fin n,
        (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
          MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^ d i =
        ∑ k ∈ Finset.range (d i + 1),
          MvPolynomial.monomial (Finsupp.single i k)
            (MvPolynomial.monomial (Finsupp.single i (d i - k)) (((d i).choose k : ℕ) : R)) := by
      intro i
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        mul_comm (MvPolynomial.monomial (Finsupp.single i k) _), MvPolynomial.C_mul_monomial,
        mul_one, mul_comm, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial,
        ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial, mul_one]
    have hprod :
        ∏ i : Fin n, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
          MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^ d i =
        ∑ f : ∀ i : Fin n, Fin (d i + 1),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (f i).val)
            (MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i => d i - (f i).val)
              ((∏ i : Fin n, (d i).choose (f i).val : ℕ) : R)) := by
      calc
        ∏ i : Fin n, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
            MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^ d i
          = ∏ i : Fin n, ∑ k : Fin (d i + 1),
              MvPolynomial.monomial (Finsupp.single i k.val)
                (MvPolynomial.monomial (Finsupp.single i (d i - k.val))
                  (((d i).choose k.val : ℕ) : R)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hbin i, Fin.sum_univ_eq_sum_range
              (fun k => MvPolynomial.monomial (Finsupp.single i k)
                (MvPolynomial.monomial (Finsupp.single i (d i - k)) (((d i).choose k : ℕ) : R)))]
        _ = ∑ f : ∀ i : Fin n, Fin (d i + 1),
              ∏ i : Fin n, MvPolynomial.monomial (Finsupp.single i (f i).val)
                (MvPolynomial.monomial (Finsupp.single i (d i - (f i).val))
                  (((d i).choose (f i).val : ℕ) : R)) := Fintype.prod_sum _
        _ = _ := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [prod_monomial_finset, prod_monomial_finset]
            have h1 : (∑ i : Fin n, Finsupp.single i (f i).val) =
                Finsupp.equivFunOnFinite.symm fun i => (f i).val :=
              Finsupp.ext fun i => by simp [Finsupp.single_apply]
            have h2 : (∑ i : Fin n, Finsupp.single i (d i - (f i).val)) =
                Finsupp.equivFunOnFinite.symm fun i => d i - (f i).val := by
              refine Finsupp.ext fun i => ?_
              have hsum_app : (∑ x : Fin n, Finsupp.single x (d x - (f x).val)) i =
                  ∑ x : Fin n, (Finsupp.single x (d x - (f x).val)) i :=
                map_sum (Finsupp.applyAddHom i) _ _
              rw [hsum_app, Finset.sum_eq_single i]
              · simp
              · intro x _ hxi; simp [hxi]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [h1, h2, Nat.cast_prod]
    change ((taylorAlgHom n R (MvPolynomial.monomial d c)).coeff α).coeff m = _
    rw [hmon, hprod, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    by_cases hdm : m + α = d
    · subst hdm
      have hαlt : ∀ i : Fin n, α i < (m + α) i + 1 := fun i => by
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      let f₀ : ∀ i : Fin n, Fin ((m + α) i + 1) := fun i => ⟨α i, hαlt i⟩
      rw [Finset.sum_eq_single f₀]
      · rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        have heq : (Finsupp.equivFunOnFinite.symm fun i => (f₀ i).val) = α := by
          ext i; simp [f₀]
        rw [ite_eq_left heq, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        have heqm : (Finsupp.equivFunOnFinite.symm fun i => (m + α) i - (f₀ i).val) = m := by
          ext i; simp [f₀]
        rw [ite_eq_left heqm, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_comm]
        simp [f₀]
      · intro f _ hf
        rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exfalso
          apply hf
          funext i
          apply Fin.ext
          have hi := congrFun (congrArg DFunLike.coe h) i
          simpa [f₀] using hi
        · simp
      · intro h; exact absurd (Finset.mem_univ f₀) h
    · rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hdm), mul_zero]
      apply Finset.sum_eq_zero
      intro f _
      rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1
      · rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        split_ifs with h2
        · exfalso
          apply hdm
          ext i
          have hi1 : (f i).val = α i := by
            have := congrFun (congrArg DFunLike.coe h1) i
            simpa using this
          have hi2 : d i - (f i).val = m i := by
            have := congrFun (congrArg DFunLike.coe h2) i
            simpa using this
          have hle : (f i).val ≤ d i := Nat.lt_succ_iff.mp (f i).isLt
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
        · rfl
      · simp
  | add P Q ihP ihQ =>
    rw [map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [ihP, ihQ, mul_add]

theorem mem_support_hasseDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    {α : Fin n →₀ ℕ} {P : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hm : m ∈ (hasseDeriv α P).support) : m + α ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hm (by rw [h, mul_zero])

theorem hasseDeriv_totalDegree_le_sub {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    (hasseDeriv α P).totalDegree ≤ P.totalDegree - multiOrder α := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hma := mem_support_hasseDeriv hm
  have hle : multiOrder (m + α) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hma
  rw [multiOrder_add] at hle
  change multiOrder m ≤ P.totalDegree - multiOrder α
  omega

theorem hasseDeriv_totalDegree_le {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    (hasseDeriv α P).totalDegree ≤ P.totalDegree :=
  (hasseDeriv_totalDegree_le_sub α P).trans (Nat.sub_le _ _)

theorem hasseDeriv_map {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map f (hasseDeriv α P) = hasseDeriv α (MvPolynomial.map f P) := by
  ext m
  rw [MvPolynomial.coeff_map, coeff_hasseDeriv, coeff_hasseDeriv,
    MvPolynomial.coeff_map, map_mul, map_natCast]

theorem hasseDeriv_leibniz {n : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin n →₀ ℕ) (P Q : MvPolynomial (Fin n) R) :
    hasseDeriv α (P * Q) =
      ∑ xy ∈ Finset.antidiagonal α, hasseDeriv xy.1 P * hasseDeriv xy.2 Q := by
  change (taylorAlgHom n R (P * Q)).coeff α = _
  rw [map_mul, MvPolynomial.coeff_mul]
  rfl

/-! ### Compatibility with Taylor Shifts and `OrderAtGeo5` -/

/-- Shifting a polynomial by `x : Fin n → R` commutes with `hasseDeriv α`. -/
def shiftPoly {n : ℕ} {R : Type*} [CommSemiring R] (x : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (x i)

theorem shiftPoly_hasseDeriv {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    shiftPoly x (hasseDeriv α P) = hasseDeriv α (shiftPoly x P) := by
  let lhs : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
    (MvPolynomial.mapAlgHom (shiftPoly x)).comp (taylorAlgHom n R)
  let rhs : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
    (taylorAlgHom n R).comp (shiftPoly x)
  have heq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lhs, rhs, shiftPoly, taylorAlgHom, add_comm, add_left_comm]
  have h1 := congrArg (fun φ => (φ P).coeff α) heq
  simpa [lhs, rhs, hasseDeriv, MvPolynomial.coeff_map] using h1

theorem shiftJetGeo5_eq_shiftPoly (Q : GeoJets5) (S : Polynomial K1_13.Geom) :
    shiftJetGeo5 Q S = shiftPoly (jetPoint5 S) Q :=
  rfl

theorem orderAtGeo5_hasseDeriv {Q : GeoJets5} {S : Polynomial K1_13.Geom} {r : ℕ}
    (hQ : OrderAtGeo5 Q S r) (α : Fin 5 →₀ ℕ) :
    OrderAtGeo5 (hasseDeriv α Q) S (r - multiOrder α) := by
  intro m hm
  rw [shiftJetGeo5_eq_shiftPoly, shiftPoly_hasseDeriv] at hm
  have hma := mem_support_hasseDeriv hm
  have hle : r ≤ multiOrder (m + α) := hQ (m + α) hma
  rw [multiOrder_add] at hle
  change r - multiOrder α ≤ multiOrder m
  omega

theorem evalGeneric5_hasseDeriv_eq_zero {Q : GeoJets5} {S : Polynomial K1_13.Geom} {r : ℕ}
    (hQ : OrderAtGeo5 Q S r) {α : Fin 5 →₀ ℕ} (hα : multiOrder α < r) :
    evalGeneric5 S (hasseDeriv α Q) = 0 := by
  have hord := orderAtGeo5_hasseDeriv hQ α
  have h0 : (0 : Fin 5 →₀ ℕ) ∉ (shiftJetGeo5 (hasseDeriv α Q) S).support := by
    intro hm
    have hle := hord 0 hm
    change r - multiOrder α ≤ multiOrder (0 : Fin 5 →₀ ℕ) at hle
    rw [multiOrder_zero] at hle
    omega
  have hcoeff0 : (shiftJetGeo5 (hasseDeriv α Q) S).coeff 0 = 0 :=
    MvPolynomial.notMem_support_iff.mp h0
  have heval : evalGeneric5 S (hasseDeriv α Q) = (shiftJetGeo5 (hasseDeriv α Q) S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, shiftJetGeo5_eq_shiftPoly]
    have hc : (MvPolynomial.eval (0 : Fin 5 → K1_13_6.GenericField)).comp
        (shiftPoly (jetPoint5 S)).toRingHom = evalGeneric5 S := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shiftPoly, evalGeneric5]
      · intro i; simp [shiftPoly, evalGeneric5]
    exact (RingHom.congr_fun hc (hasseDeriv α Q)).symm
  rw [heval, hcoeff0]

theorem orderAt_hasseDeriv {n : ℕ} {P : K1_13.Row n} {S : Polynomial K1_13.Geom} {r : ℕ}
    (hP : K1_13.OrderAt P S r) (α : Fin n →₀ ℕ) :
    K1_13.OrderAt (hasseDeriv α P) S (r - multiOrder α) := by
  intro m hm
  change m ∈ (shiftPoly (K1_13.jet S) (hasseDeriv α P)).support at hm
  rw [shiftPoly_hasseDeriv] at hm
  have hma := mem_support_hasseDeriv hm
  have hle : r ≤ multiOrder (m + α) := hP (m + α) hma
  rw [multiOrder_add] at hle
  change r - multiOrder α ≤ multiOrder m
  omega

/-! ### `VanishesTo` and Lemma 1.4 (`exists_proper_hasse_cut`) -/

/-- Symbolic vanishing order `Q ∈ P^{(r)}` via Hasse derivatives (`∀ |α| < r, D^α Q ∈ P`). -/
def VanishesTo {n : ℕ} {k : Type*} [CommSemiring k]
    (P : Ideal (MvPolynomial (Fin n) k)) (Q : MvPolynomial (Fin n) k) (r : ℕ) : Prop :=
  ∀ α : Fin n →₀ ℕ, α.sum (fun _ c => c) < r → hasseDeriv α Q ∈ P

theorem vanishesTo_mono {n : ℕ} {k : Type*} [CommSemiring k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (h : VanishesTo P Q r₂) : VanishesTo P Q r₁ :=
  fun α hα => h α (lt_of_lt_of_le hα hle)

theorem vanishesTo_mul {n : ℕ} {k : Type*} [CommSemiring k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q₁ Q₂ : MvPolynomial (Fin n) k} {r₁ r₂ : ℕ}
    (h₁ : VanishesTo P Q₁ r₁) (h₂ : VanishesTo P Q₂ r₂) :
    VanishesTo P (Q₁ * Q₂) (r₁ + r₂) := by
  classical
  intro α hα
  rw [hasseDeriv_leibniz]
  refine P.sum_mem fun xy hxy => ?_
  have hsum : multiOrder xy.1 + multiOrder xy.2 = multiOrder α := by
    rw [← multiOrder_add, Finset.mem_antidiagonal.mp hxy]
  change multiOrder α < r₁ + r₂ at hα
  by_cases hlt : multiOrder xy.1 < r₁
  · exact P.mul_mem_right _ (h₁ xy.1 hlt)
  · have h2 : xy.2.sum (fun _ c => c) < r₂ := by
      change multiOrder xy.2 < r₂
      omega
    exact P.mul_mem_left _ (h₂ xy.2 h2)

theorem vanishesTo_pow {n : ℕ} {k : Type*} [CommSemiring k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {r : ℕ}
    (h : VanishesTo P Q r) (m : ℕ) : VanishesTo P (Q ^ m) (m * r) := by
  induction m with
  | zero =>
    intro α hα
    omega
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact vanishesTo_mul ih h

/-- Lemma 1.4: Proper cut by Hasse derivative `D^α Q ∉ P` with `|α| < r` and
`totalDegree (D^α Q) ≤ totalDegree Q`. -/
theorem exists_proper_hasse_cut {n : ℕ} {k : Type*} [CommSemiring k]
    {P : Ideal (MvPolynomial (Fin n) k)} (_hP : P.IsPrime)
    {Q : MvPolynomial (Fin n) k} {r : ℕ} (hnot : ¬ VanishesTo P Q r) :
    ∃ (α : Fin n →₀ ℕ), α.sum (fun _ c => c) < r ∧
      hasseDeriv α Q ∉ P ∧ (hasseDeriv α Q).totalDegree ≤ Q.totalDegree := by
  classical
  unfold VanishesTo at hnot
  push Not at hnot
  obtain ⟨α, hα, hmem⟩ := hnot
  exact ⟨α, hα, hmem, hasseDeriv_totalDegree_le α Q⟩

/-- Minimal-order version of Lemma 1.4: picks `α` of minimal order `s = |α| < r`
so `D^α Q ∉ P`, `D^β Q ∈ P` for all `|β| < s`, and `totalDegree (D^α Q) ≤ Q.totalDegree - s`. -/
theorem exists_minimal_proper_hasse_cut {n : ℕ} {k : Type*} [CommSemiring k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {r : ℕ}
    (hnot : ¬ VanishesTo P Q r) :
    ∃ (α : Fin n →₀ ℕ),
      multiOrder α < r ∧
      hasseDeriv α Q ∉ P ∧
      VanishesTo P Q (multiOrder α) ∧
      (hasseDeriv α Q).totalDegree ≤ Q.totalDegree - multiOrder α := by
  classical
  have hex : ∃ s : ℕ, ∃ α : Fin n →₀ ℕ, multiOrder α = s ∧ s < r ∧ hasseDeriv α Q ∉ P := by
    unfold VanishesTo at hnot
    push Not at hnot
    obtain ⟨α, hα, hmem⟩ := hnot
    exact ⟨multiOrder α, α, rfl, hα, hmem⟩
  let s := Nat.find hex
  obtain ⟨α, hαs, hsr, hmem⟩ := Nat.find_spec hex
  refine ⟨α, hαs ▸ hsr, hmem, ?_, hasseDeriv_totalDegree_le_sub α Q⟩
  intro β hβ
  by_contra hβmem
  have hlt : multiOrder β < s := by
    change β.sum (fun _ c => c) < Nat.find hex
    rwa [← hαs]
  exact Nat.find_min hex hlt ⟨β, rfl, hlt.trans hsr, hβmem⟩

/-- Combined Lemma 1.4 for `GeoJets5`: produces `D^α Q ∉ P` preserving `OrderAtGeo5 ≥ r - |α|`. -/
theorem exists_proper_hasse_cut_order5
    {P : Ideal GeoJets5} (_hP : P.IsPrime) {Q : GeoJets5} {r : ℕ}
    (hnot : ¬ VanishesTo P Q r) :
    ∃ (α : Fin 5 →₀ ℕ), multiOrder α < r ∧
      hasseDeriv α Q ∉ P ∧
      (hasseDeriv α Q).totalDegree ≤ Q.totalDegree - multiOrder α ∧
      ∀ S : Polynomial K1_13.Geom, OrderAtGeo5 Q S r →
        OrderAtGeo5 (hasseDeriv α Q) S (r - multiOrder α) := by
  obtain ⟨α, hα, hmem, _, hdeg⟩ := exists_minimal_proper_hasse_cut hnot
  exact ⟨α, hα, hmem, hdeg, fun S hS => orderAtGeo5_hasseDeriv hS α⟩

/-! ### Local Vanishing (`m_P^r`) from Hasse Vanishing over Perfect Fields -/

private theorem increment_prod_eq_zero {n : ℕ} {B : Type*} [CommRing B]
    {J : Ideal B} {d : ℕ} (hJ : J ^ d = ⊥) {t : Fin n → B} (ht : ∀ i, t i ∈ J)
    (α : Fin n →₀ ℕ) (hα : d ≤ multiOrder α) : (α.prod fun i c => t i ^ c) = 0 := by
  classical
  apply Ideal.mem_bot.mp
  rw [← hJ]
  apply Ideal.pow_le_pow_right hα
  have hp := Ideal.prod_mem_prod (s := α.support)
    (I := fun i => J ^ α i) (x := fun i => t i ^ α i)
    (fun i _ => Ideal.pow_mem_pow (ht i) (α i))
  rw [Finset.prod_pow_eq_pow_sum] at hp
  exact hp

private theorem eval_eq_zero_of_hasse {K B C : Type*} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [Algebra.FormallySmooth K C] {n : ℕ}
    (φ : MvPolynomial (Fin n) K →ₐ[K] B) (ρ : B →ₐ[K] C) (hρ : Function.Surjective ρ)
    (F : MvPolynomial (Fin n) K) (d : ℕ) (hJ : RingHom.ker ρ.toRingHom ^ d = ⊥)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → ρ (φ (hasseDeriv α F)) = 0) :
    φ F = 0 := by
  classical
  let J := RingHom.ker ρ.toRingHom
  have hnil : IsNilpotent J := ⟨d, hJ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K C) ρ hρ hnil
  have hs (x : C) : ρ (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K C) ρ hρ hnil x
  let r := ρ.comp φ
  let t (i : Fin n) : B := φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i : Fin n) : t i ∈ J := by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub, hs]
    exact sub_self _
  let ev : MvPolynomial (Fin n) (MvPolynomial (Fin n) K) →+* B :=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval : ev.comp (taylorAlgHom n K).toRingHom = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (taylorAlgHom n K (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc : taylorAlgHom n K (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simp [taylorAlgHom]
      rw [htc]
      simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, r.commutes, s.commutes, φ.commutes]
    · intro i
      simp [ev, taylorAlgHom, t]
  have hzero : ev (taylorAlgHom n K F) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (taylorAlgHom n K F), map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he : ev (MvPolynomial.monomial α ((taylorAlgHom n K F).coeff α)) =
        s (r ((taylorAlgHom n K F).coeff α)) * (α.prod fun i c => t i ^ c) :=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα : multiOrder α < d
    · have hr : r (hasseDeriv α F) = 0 := h α hα
      rw [taylorAlgHom_apply_coeff, hr, map_zero, zero_mul]
    · rw [increment_prod_eq_zero hJ ht α (le_of_not_gt hα), mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero

private theorem local_mem_pow_of_hasse {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    {n : ℕ} (loc : MvPolynomial (Fin n) k →ₐ[k] A) (F : MvPolynomial (Fin n) k) (d : ℕ)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → loc (hasseDeriv α F) ∈ IsLocalRing.maximalIdeal A) :
    loc F ∈ IsLocalRing.maximalIdeal A ^ d := by
  by_cases hd : d = 0
  · simp [hd, Ideal.one_eq_top]
  let m := IsLocalRing.maximalIdeal A
  have hm : m ^ d ≤ m := Ideal.pow_le_self hd
  let ρ : (A ⧸ m ^ d) →ₐ[k] IsLocalRing.ResidueField A := Ideal.Quotient.factorₐ k hm
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hm
  have hJ : RingHom.ker ρ.toRingHom ^ d = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  let φ := (Ideal.Quotient.mkₐ k (m ^ d)).comp loc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine eval_eq_zero_of_hasse φ ρ hρ F d hJ fun α hα => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)

/-- Over a perfect field `k` (such as `K1_13_6.GeoField`), Hasse-derivative vanishing
`VanishesTo P F d` implies `algebraMap F ∈ maximalIdeal (Localization.AtPrime P) ^ d`. -/
theorem mem_maximalIdeal_pow_of_vanishesTo {k : Type*} [Field k] [PerfectField k] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) k)} [P.IsPrime] {F : MvPolynomial (Fin n) k} {d : ℕ}
    (h : VanishesTo P F d) :
    algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) F ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ d := by
  let L := Localization.AtPrime P
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) k) L :=
    .of_isLocalization L P.primeCompl
  have : Algebra.EssFiniteType k L := .comp k (MvPolynomial (Fin n) k) L
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField L) := by
    change Algebra.EssFiniteType k (L ⧸ IsLocalRing.maximalIdeal L)
    infer_instance
  let loc : MvPolynomial (Fin n) k →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  refine local_mem_pow_of_hasse loc F d fun α hα => ?_
  change algebraMap (MvPolynomial (Fin n) k) L (hasseDeriv α F) ∈ IsLocalRing.maximalIdeal L
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
  exact Ideal.mem_map_of_mem _ (h α hα)

/-! ### Char-`p`-Safe Total Derivative `D_x : Row n → Row (n + 1)` and Contraction -/

/-- Canonical embedding `Row n →+* Row (n + 1)` via `Fin.castSucc`. -/
def liftRow {n : ℕ} : K1_13.Row n →+* K1_13.Row (n + 1) :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

/-- Coefficient-wise `x`-derivative on `Row n`. -/
def coeffDerivRow {n : ℕ} (P : K1_13.Row n) : K1_13.Row n :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).derivative

theorem coeff_coeffDerivRow {n : ℕ} (P : K1_13.Row n) (m : Fin n →₀ ℕ) :
    (coeffDerivRow P).coeff m = (P.coeff m).derivative := by
  classical
  unfold coeffDerivRow
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      rw [MvPolynomial.coeff_monomial, ite_eq_right hb]
    · intro h; exact absurd hm h
  · have hz : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hz, Polynomial.derivative_zero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = m) => hm (h ▸ hb))]

theorem coeffDerivRow_add {n : ℕ} (P Q : K1_13.Row n) :
    coeffDerivRow (P + Q) = coeffDerivRow P + coeffDerivRow Q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_coeffDerivRow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Polynomial.derivative_add]

theorem coeffDerivRow_mul {n : ℕ} (P Q : K1_13.Row n) :
    coeffDerivRow (P * Q) = coeffDerivRow P * Q + P * coeffDerivRow Q := by
  classical
  apply MvPolynomial.ext
  intro m
  simp only [coeff_coeffDerivRow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_mul, Polynomial.derivative_sum, Polynomial.derivative_mul,
    Finset.sum_add_distrib]

theorem coeffDerivRow_C {n : ℕ} (c : Polynomial K1_13.Geom) :
    coeffDerivRow (MvPolynomial.C c : K1_13.Row n) = MvPolynomial.C c.derivative := by
  ext m
  rw [coeff_coeffDerivRow, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

theorem coeffDerivRow_X {n : ℕ} (i : Fin n) :
    coeffDerivRow (MvPolynomial.X i : K1_13.Row n) = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_coeffDerivRow, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs <;> simp

/-- Char-`p`-safe total `x`-derivative `D_x : Row n → Row (n + 1)`:
`D_x(P) = ∂_x P + ∑_{i : Fin n} (i + 1) * (∂_{y_i} P) * y_{i+1}`. -/
def totalDeriv {n : ℕ} (P : K1_13.Row n) : K1_13.Row (n + 1) :=
  liftRow (coeffDerivRow P) +
    ∑ i : Fin n,
      MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
        liftRow (MvPolynomial.pderiv i P) * MvPolynomial.X i.succ

theorem totalDeriv_add {n : ℕ} (P Q : K1_13.Row n) :
    totalDeriv (P + Q) = totalDeriv P + totalDeriv Q := by
  unfold totalDeriv
  rw [coeffDerivRow_add, map_add]
  have hsum :
      (∑ i : Fin n,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i (P + Q)) * MvPolynomial.X i.succ) =
      (∑ i : Fin n,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i P) * MvPolynomial.X i.succ) +
      (∑ i : Fin n,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i Q) * MvPolynomial.X i.succ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add]
    ring
  rw [hsum]
  ring

theorem totalDeriv_mul {n : ℕ} (P Q : K1_13.Row n) :
    totalDeriv (P * Q) = totalDeriv P * liftRow Q + liftRow P * totalDeriv Q := by
  unfold totalDeriv
  rw [coeffDerivRow_mul, map_add, map_mul, map_mul]
  have hsum :
      (∑ i : Fin n,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i (P * Q)) * MvPolynomial.X i.succ) =
      (∑ i : Fin n,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i P) * MvPolynomial.X i.succ) * liftRow Q +
      liftRow P * (∑ i : Fin n,
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i Q) * MvPolynomial.X i.succ) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  rw [hsum]
  ring

theorem totalDeriv_C {n : ℕ} (c : Polynomial K1_13.Geom) :
    totalDeriv (MvPolynomial.C c : K1_13.Row n) = MvPolynomial.C c.derivative := by
  unfold totalDeriv
  rw [coeffDerivRow_C, liftRow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
    MvPolynomial.pderiv_C, map_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem totalDeriv_X {n : ℕ} (i : Fin n) :
    totalDeriv (MvPolynomial.X i : K1_13.Row n) =
      MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) * MvPolynomial.X i.succ := by
  classical
  unfold totalDeriv
  rw [coeffDerivRow_X, map_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [liftRow]
  · intro j _ hji
    simp [MvPolynomial.pderiv_X, hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Derivative of a univariate Hasse derivative: `(S^{[k]})' = (k + 1) * S^{[k+1]}` in all chars. -/
theorem derivative_hasseDeriv_poly (k : ℕ) (S : Polynomial K1_13.Geom) :
    (Polynomial.hasseDeriv k S).derivative =
      ((k + 1 : ℕ) : Polynomial K1_13.Geom) * Polynomial.hasseDeriv (k + 1) S := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.hasseDeriv_coeff,
    Polynomial.coeff_natCast_mul, Polynomial.hasseDeriv_coeff]
  have hcomb : (m + 1 + k).choose k * (m + 1) = (k + 1) * (m + (k + 1)).choose (k + 1) := by
    have h1 : m + 1 + k = m + (k + 1) := by omega
    rw [h1]
    have h4 := Nat.choose_succ_right_eq (m + (k + 1)) k
    have h3 : m + (k + 1) - k = m + 1 := by omega
    rw [h3] at h4
    linarith
  have hcast : ((m + 1 + k).choose k : K1_13.Geom) * ((m : K1_13.Geom) + 1) =
      ((k + 1 : ℕ) : K1_13.Geom) * ((m + (k + 1)).choose (k + 1) : K1_13.Geom) := by
    have h0 := congrArg (Nat.cast (R := K1_13.Geom)) hcomb
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h0
  have hidx : m + 1 + k = m + (k + 1) := by omega
  rw [mul_right_comm, hcast, mul_assoc, hidx]

theorem atJet_liftRow {n : ℕ} (P : K1_13.Row n) (S : Polynomial K1_13.Geom) :
    K1_13.atJet (liftRow P) S = K1_13.atJet P S := by
  unfold K1_13.atJet liftRow
  change MvPolynomial.eval (K1_13.jet S) (MvPolynomial.rename Fin.castSucc P) = _
  rw [MvPolynomial.eval_rename]
  rfl

/-- Evaluation of `D_x(P)` at the `(n+1)`-jet equals the `x`-derivative of `P` at the `n`-jet. -/
theorem totalDeriv_jet {n : ℕ} (P : K1_13.Row n) (S : Polynomial K1_13.Geom) :
    K1_13.atJet (totalDeriv P) S = (K1_13.atJet P S).derivative := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [totalDeriv_C]
    simp [K1_13.atJet]
  | add P Q ihP ihQ =>
    rw [totalDeriv_add]
    simp only [K1_13.atJet, map_add] at ihP ihQ ⊢
    rw [ihP, ihQ]
  | mul_X P i ih =>
    rw [totalDeriv_mul, totalDeriv_X]
    change MvPolynomial.eval (K1_13.jet S)
      (totalDeriv P * liftRow (MvPolynomial.X i) +
        liftRow P * (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          MvPolynomial.X i.succ)) =
      (MvPolynomial.eval (K1_13.jet S) (P * MvPolynomial.X i)).derivative
    simp only [map_add, map_mul, Polynomial.derivative_mul]
    rw [show MvPolynomial.eval (K1_13.jet S) (totalDeriv P) = (K1_13.atJet P S).derivative from ih]
    rw [show MvPolynomial.eval (K1_13.jet S) (liftRow P) = K1_13.atJet P S from atJet_liftRow P S]
    have hXi : MvPolynomial.eval (K1_13.jet S) (liftRow (MvPolynomial.X i)) = K1_13.jet S i := by
      have h1 := atJet_liftRow (MvPolynomial.X i) S
      simpa [K1_13.atJet] using h1
    rw [hXi]
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
    change (K1_13.atJet P S).derivative * K1_13.jet S i +
        K1_13.atJet P S * (((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          Polynomial.hasseDeriv (i.val + 1) S) =
      (K1_13.atJet P S).derivative * K1_13.jet S i +
        K1_13.atJet P S * (Polynomial.hasseDeriv i.val S).derivative
    rw [derivative_hasseDeriv_poly]

theorem totalDeriv_atJet_eq_zero {n : ℕ} {P : K1_13.Row n} {S : Polynomial K1_13.Geom}
    (h : K1_13.atJet P S = 0) : K1_13.atJet (totalDeriv P) S = 0 := by
  rw [totalDeriv_jet, h, Polynomial.derivative_zero]

theorem totalDegree_coeffDerivRow_le {n : ℕ} (P : K1_13.Row n) :
    (coeffDerivRow P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hmP : m ∈ P.support := by
    by_contra h
    have hz : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp h
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [coeff_coeffDerivRow, hz, derivative_zero])
  exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hmP

theorem totalDegree_totalDeriv_le {n : ℕ} (P : K1_13.Row n) :
    (totalDeriv P).totalDegree ≤ P.totalDegree := by
  classical
  unfold totalDeriv
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_rename_le Fin.castSucc (coeffDerivRow P)).trans
      (totalDegree_coeffDerivRow_le P)
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    have hmul := MvPolynomial.totalDegree_mul
      (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
        liftRow (MvPolynomial.pderiv i P))
      (MvPolynomial.X i.succ)
    by_cases hp : MvPolynomial.pderiv i P = 0
    · simp [hp]
    · have hle : (MvPolynomial.pderiv i P).totalDegree + 1 ≤ P.totalDegree := by
        rw [MvPolynomial.totalDegree]
        have hne : (MvPolynomial.pderiv i P).support.Nonempty :=
          MvPolynomial.support_nonempty.mpr hp
        obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ e => e)
        rw [hsup]
        have hm' : m + Finsupp.single i 1 ∈ P.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_pderiv] at hm
          intro hc
          exact hm (by rw [hc, zero_mul])
        have hleP : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
          Finset.le_sup (f := fun s => s.sum fun _ e => e) hm'
        have hadd : (m + Finsupp.single i 1).sum (fun _ e => e) =
            m.sum (fun _ e => e) + 1 := by
          rw [← multiOrder, multiOrder_add]
          simp [multiOrder]
        omega
      have hC : (MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial K1_13.Geom) *
          liftRow (MvPolynomial.pderiv i P)).totalDegree ≤ (MvPolynomial.pderiv i P).totalDegree := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact MvPolynomial.totalDegree_rename_le Fin.castSucc (MvPolynomial.pderiv i P)
      rw [MvPolynomial.totalDegree_X] at hmul
      omega

/-! ### Contraction Preserves Height and Jet Marks (`Step 2C` / `Step 3B`) -/

/-- Equivalence `k[y₀..y_n] ≃ₐ[k] (k[y₀..y_{n-1}])[y_n]` sending `rename Fin.castSucc f ↦ C f`. -/
private def splitLastEquiv (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  ((MvPolynomial.renameEquiv k (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1))).trans
    (MvPolynomial.finSuccEquiv k n)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.renameEquiv k (Fin.revPerm : Fin n ≃ Fin n)))

private theorem splitLastEquiv_rename_castSucc {n : ℕ} {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin n) k) :
    splitLastEquiv k n (MvPolynomial.rename Fin.castSucc f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    apply congrArg (Polynomial.C p * ·)
    have h1 : MvPolynomial.renameEquiv k (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1))
        (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) = MvPolynomial.X (Fin.rev i).succ := by
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.rename_X,
        Fin.revPerm_apply, Fin.rev_castSucc]
    have h2 : MvPolynomial.finSuccEquiv k n (MvPolynomial.X (Fin.rev i).succ) =
        Polynomial.C (MvPolynomial.X (Fin.rev i)) :=
      MvPolynomial.finSuccEquiv_X_succ
    have h3 : Polynomial.mapAlgEquiv (MvPolynomial.renameEquiv k (Fin.revPerm : Fin n ≃ Fin n))
        (Polynomial.C (MvPolynomial.X (Fin.rev i))) = Polynomial.C (MvPolynomial.X i) := by
      change Polynomial.map (MvPolynomial.renameEquiv k (Fin.revPerm : Fin n ≃ Fin n)).toRingHom
        (Polynomial.C (MvPolynomial.X (Fin.rev i))) = Polynomial.C (MvPolynomial.X i)
      rw [Polynomial.map_C]
      change Polynomial.C (MvPolynomial.rename Fin.revPerm (MvPolynomial.X (Fin.rev i))) = _
      rw [MvPolynomial.rename_X, Fin.revPerm_apply, Fin.rev_rev]
    unfold splitLastEquiv
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, h2, h3]

/-- Prime extension along `rename Fin.castSucc : k[y₀..y_{n-1}] → k[y₀..y_n]` preserves primality. -/
theorem map_rename_castSucc_isPrime {n : ℕ} {k : Type*} [CommRing k]
    (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime] :
    (Q.map (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom).IsPrime := by
  let e := splitLastEquiv k n
  let φ : MvPolynomial (Fin (n + 1)) k →+* Polynomial (MvPolynomial (Fin n) k ⧸ Q) :=
    (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp e.toRingHom
  have hker : RingHom.ker φ = Q.map (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom := by
    apply le_antisymm
    · intro g hg
      have hcoeff : ∀ d, (e g).coeff d ∈ Q := fun d => by
        have h0 := congrArg (fun p => p.coeff d) (RingHom.mem_ker.mp hg)
        simpa [φ, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using h0
      rw [← e.symm_apply_apply g, (e g).as_sum_range_C_mul_X_pow, map_sum]
      refine Ideal.sum_mem _ fun d _ => ?_
      rw [map_mul]
      apply Ideal.mul_mem_right
      have hC : e.symm (Polynomial.C ((e g).coeff d)) =
          MvPolynomial.rename Fin.castSucc ((e g).coeff d) := by
        apply e.injective
        rw [e.apply_symm_apply, splitLastEquiv_rename_castSucc]
      rw [hC]
      exact Ideal.mem_map_of_mem _ (hcoeff d)
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change Polynomial.map (Ideal.Quotient.mk Q) (e (MvPolynomial.rename Fin.castSucc f)) = 0
      rw [splitLastEquiv_rename_castSucc, Polynomial.map_C,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  rw [← hker]
  exact RingHom.ker_isPrime φ

theorem comap_map_rename_castSucc {n : ℕ} {k : Type*} [CommRing k]
    (Q : Ideal (MvPolynomial (Fin n) k)) :
    (Q.map (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom).comap
      (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom = Q := by
  let e := splitLastEquiv k n
  let ev0 : MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin n) k :=
    (Polynomial.evalRingHom 0).comp e.toRingHom
  have hleft : ∀ f, ev0 (MvPolynomial.rename Fin.castSucc f) = f := fun f => by
    simp [ev0, e, splitLastEquiv_rename_castSucc]
  apply le_antisymm
  · intro f hf
    have hmem : ev0 (MvPolynomial.rename Fin.castSucc f) ∈
        (Q.map (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom).map ev0 :=
      Ideal.mem_map_of_mem ev0 hf
    have hmap : (Q.map (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom).map ev0 = Q := by
      rw [Ideal.map_map]
      have hcomp_id : ev0.comp (MvPolynomial.rename (R := k) Fin.castSucc).toRingHom =
          RingHom.id _ := RingHom.ext hleft
      rw [hcomp_id, Ideal.map_id]
    rw [hleft, hmap] at hmem
    exact hmem
  · exact Ideal.le_comap_map

/-- Contraction `P ∩ k[y₀..y_{n-1}]` preserves primality, never increases ideal height,
and preserves vanishing at every `(n+1)`-jet point projected to its first `n` coordinates. -/
theorem contraction_preserves_height_and_marks {n : ℕ} {k : Type*} [CommRing k]
    (P : Ideal (MvPolynomial (Fin (n + 1)) k)) [P.IsPrime] :
    let ι : MvPolynomial (Fin n) k →+* MvPolynomial (Fin (n + 1)) k :=
      (MvPolynomial.rename Fin.castSucc).toRingHom
    let I := P.comap ι
    I.IsPrime ∧
      I.height ≤ P.height ∧
      ∀ (x : Fin (n + 1) → k),
        (∀ g ∈ P, MvPolynomial.eval x g = 0) →
        (∀ f ∈ I, MvPolynomial.eval (fun i => x i.castSucc) f = 0) := by
  intro ι I
  have hI : I.IsPrime := Ideal.IsPrime.comap ι
  refine ⟨hI, ?_, ?_⟩
  · rw [PrimeSpectrum.height_eq_orderHeight ⟨I, hI⟩,
      PrimeSpectrum.height_eq_orderHeight ⟨P, ‹P.IsPrime›⟩]
    let f : PrimeSpectrum (MvPolynomial (Fin n) k) →
        PrimeSpectrum (MvPolynomial (Fin (n + 1)) k) :=
      fun Q => ⟨Q.asIdeal.map ι, @map_rename_castSucc_isPrime n k _ Q.asIdeal Q.isPrime⟩
    have hf_strict : StrictMono f := by
      intro Q₁ Q₂ hlt
      change Q₁.asIdeal.map ι < Q₂.asIdeal.map ι
      refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
      apply PrimeSpectrum.ext
      have hc := congrArg (Ideal.comap ι) heq
      dsimp only [ι] at hc
      simpa only [comap_map_rename_castSucc] using hc
    have htop : f ⟨I, hI⟩ ≤ ⟨P, ‹P.IsPrime›⟩ := by
      change I.map ι ≤ P
      exact Ideal.map_le_iff_le_comap.mpr le_rfl
    exact (Order.height_le_height_apply_of_strictMono f hf_strict ⟨I, hI⟩).trans
      (Order.height_mono htop)
  · intro x hx f hf
    have h1 := hx (ι f) hf
    change MvPolynomial.eval x (MvPolynomial.rename Fin.castSucc f) = 0 at h1
    rwa [MvPolynomial.eval_rename] at h1

end

end Koala6978.Jet4.AlgGeo
