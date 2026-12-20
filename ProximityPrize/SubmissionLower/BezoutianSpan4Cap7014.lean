import ProximityPrize.SubmissionLower.BezoutianSpan7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Four-Cap Bezoutian Spanning Theorem (`BezoutianSpan4Cap7014.lean`)

Upgrades `BezoutianSpan7000.lean` to 4-cap clipped jet supports
`Cap4_3 d t u w = {e | e 2 ≤ u ∧ e 1 + e 2 ≤ t ∧ e 1 + 2 * e 2 ≤ w ∧ e 0 + e 1 + e 2 ≤ d}`
(definitionally equal to `Koala7014.Bezout4Cap.Support4Cap3 d t u w`):

If `m ⊆ E[X₀, X₁, X₂]` is a maximal ideal whose residue field `A = E[X₀, X₁, X₂] ⧸ m` is a
finite separable extension of `E`, and `P₀, P₁, P₂ ∈ E[X₀, X₁, X₂]` have 4-cap supports summing
to at most `L0 + (3, 2, 1, 3)` and isolate `m` as a minimal prime of `Ideal.span {P₀, P₁, P₂}`,
then the monomials in `Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2` span `A` over `E`.

Reuses the Koszul syzygy determinant identity, telescoping divided differences `divDiff`,
`bezoutian`, minimal-prime localization witness, top-coefficient extraction `extractTopCoeff`,
and Dedekind linear independence directly from `BezoutianSpan7000`.
-/

namespace BezoutianSpan4Cap7014

noncomputable section

open scoped BigOperators Classical
open MvPolynomial BezoutianSpan7000

/-- Four-cap clipped jet monomial support in `Fin 3` (`0 = Y, 1 = Z, 2 = E`),
definitionally equal to `Koala7014.Bezout4Cap.Support4Cap3 d t u w`. -/
def Cap4_3 (d t u w : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {e | e 2 ≤ u ∧ e 1 + e 2 ≤ t ∧ e 1 + 2 * e 2 ≤ w ∧ e 0 + e 1 + e 2 ≤ d}

section SupportBounds

variable {K : Type*} [CommRing K]

private lemma support_C_mul_X_pow_subset {A : Type*} [CommRing A] (c : A) (e₀ e₁ e₂ : ℕ) :
    ∀ α ∈ (C c * (X (0 : Fin 3) ^ e₀ * X 1 ^ e₁ * X 2 ^ e₂ : MvPolynomial (Fin 3) A)).support,
      α 0 = e₀ ∧ α 1 = e₁ ∧ α 2 = e₂ := by
  intro α hα
  have hmon : (C c * (X (0 : Fin 3) ^ e₀ * X 1 ^ e₁ * X 2 ^ e₂ : MvPolynomial (Fin 3) A)) =
      monomial (Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂) c := by
    rw [X, X, X, monomial_pow, monomial_pow, monomial_pow,
      monomial_mul_monomial, monomial_mul_monomial, C_mul_monomial]
    simp [Finsupp.smul_single]
  rw [hmon] at hα
  have heq : α = Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂ :=
    Finset.mem_singleton.mp (support_monomial_subset hα)
  rw [heq]; simp

private lemma support_C_eq_zero {A : Type*} [CommRing A] {c : A} {β : Fin 3 →₀ ℕ}
    (hβ : β ∈ (C c : MvPolynomial (Fin 3) A).support) : β = 0 := by
  rw [C_apply] at hβ
  exact Finset.mem_singleton.mp (support_monomial_subset hβ)

lemma support4_divDiff_0 {P : MvPolynomial (Fin 3) K} {d t u w : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Cap4_3 d t u w) {α : Fin 3 →₀ ℕ} (hα : α ∈ (divDiff P 0).support) :
    1 ≤ d ∧ α ∈ Cap4_3 (d - 1) 0 0 0 := by
  unfold divDiff at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαm' : α ∈ (monomDivDiff (K := K) m 0).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (support_sum hαm')
  have hk_lt : k < m 0 := Finset.mem_range.mp hk
  have hterm : C (X 0 ^ (m 0 - 1 - k) * X 1 ^ m 1 * X 2 ^ m 2 : MvPolynomial (Fin 3) K) *
      (X (0 : Fin 3) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)) ^ k =
      C (X 0 ^ (m 0 - 1 - k) * X 1 ^ m 1 * X 2 ^ m 2) * (X 0 ^ k * X 1 ^ 0 * X 2 ^ 0) := by
    simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2⟩ := support_C_mul_X_pow_subset _ k 0 0 α hαk
  have hm_cap := hP m hm
  refine ⟨by have := hm_cap.2.2.2; omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · have := hm_cap.2.2.2; omega

lemma support4_divDiff_1 {P : MvPolynomial (Fin 3) K} {d t u w : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Cap4_3 d t u w) {α : Fin 3 →₀ ℕ} (hα : α ∈ (divDiff P 1).support) :
    1 ≤ d ∧ 1 ≤ t ∧ 1 ≤ w ∧ α ∈ Cap4_3 (d - 1) (t - 1) 0 (w - 1) := by
  unfold divDiff at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαm' : α ∈ (monomDivDiff (K := K) m 1).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (support_sum hαm')
  have hk_lt : k < m 1 := Finset.mem_range.mp hk
  have hterm : C (X 1 ^ (m 1 - 1 - k) * X 2 ^ m 2 : MvPolynomial (Fin 3) K) *
      ((X (0 : Fin 3) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)) ^ m 0 * X 1 ^ k) =
      C (X 1 ^ (m 1 - 1 - k) * X 2 ^ m 2) * (X 0 ^ m 0 * X 1 ^ k * X 2 ^ 0) := by
    simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2⟩ := support_C_mul_X_pow_subset _ (m 0) k 0 α hαk
  have hm_cap := hP m hm
  refine ⟨by have := hm_cap.2.2.2; omega, by have := hm_cap.2.1; omega,
    by have := hm_cap.2.2.1; omega, ?_, ?_, ?_, ?_⟩
  · omega
  · have := hm_cap.2.1; omega
  · have := hm_cap.2.2.1; omega
  · have := hm_cap.2.2.2; omega

lemma support4_divDiff_2 {P : MvPolynomial (Fin 3) K} {d t u w : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Cap4_3 d t u w) {α : Fin 3 →₀ ℕ} (hα : α ∈ (divDiff P 2).support) :
    1 ≤ d ∧ 1 ≤ t ∧ 1 ≤ u ∧ 2 ≤ w ∧ α ∈ Cap4_3 (d - 1) (t - 1) (u - 1) (w - 2) := by
  unfold divDiff at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαm' : α ∈ (monomDivDiff (K := K) m 2).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (support_sum hαm')
  have hk_lt : k < m 2 := Finset.mem_range.mp hk
  obtain ⟨h0, h1, h2⟩ := support_C_mul_X_pow_subset _ (m 0) (m 1) k α hαk
  have hm_cap := hP m hm
  refine ⟨by have := hm_cap.2.2.2; omega, by have := hm_cap.2.1; omega,
    by have := hm_cap.1; omega, by have := hm_cap.2.2.1; omega, ?_, ?_, ?_, ?_⟩
  · have := hm_cap.1; omega
  · have := hm_cap.2.1; omega
  · have := hm_cap.2.2.1; omega
  · have := hm_cap.2.2.2; omega

/-- Every `X'`-monomial in the `3 × 3` Bezoutian `bezoutian Q` lies in
`Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2` when the 4-cap supports of `Q 0, Q 1, Q 2` sum to at most
`L0 + (3, 2, 1, 3)`. -/
lemma support4_bezoutian {L0 : ℕ × ℕ × ℕ × ℕ} {s : Fin 3 → ℕ × ℕ × ℕ × ℕ}
    {Q : Fin 3 → MvPolynomial (Fin 3) K}
    (hs1 : (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3)
    (hs2 : (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2)
    (hs3 : (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1 ≤ L0.2.2.1 + 1)
    (hs4 : (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2 ≤ L0.2.2.2 + 3)
    (hQ : ∀ i, ∀ m ∈ (Q i).support, m ∈ Cap4_3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2) :
    ∀ α ∈ (bezoutian Q).support, α ∈ Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 := by
  intro α hα
  have hdet_eq : bezoutian Q = ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 3, divDiff (Q (σ i)) i := by
    unfold bezoutian; exact Matrix.det_apply (Matrix.of fun i j => divDiff (Q i) j)
  rw [hdet_eq] at hα
  obtain ⟨σ, _, hασ⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαprod : α ∈ (∏ i : Fin 3, divDiff (Q (σ i)) i).support := by
    have hsmul : (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin 3, divDiff (Q (σ i)) i) =
        C ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) K) *
          (∏ i : Fin 3, divDiff (Q (σ i)) i) := by
      rw [zsmul_eq_mul, map_intCast]
    rw [hsmul] at hασ
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hασ)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  rw [Fin.prod_univ_three] at hαprod
  obtain ⟨α01, hα01, α2, hα2, hadd2⟩ := Finset.mem_add.mp (support_mul _ _ hαprod)
  obtain ⟨α0, hα0, α1, hα1, hadd1⟩ := Finset.mem_add.mp (support_mul _ _ hα01)
  have hα_eq : α = α0 + α1 + α2 := by rw [← hadd2, ← hadd1]
  obtain ⟨hd0, hcap0⟩ := support4_divDiff_0 (hQ (σ 0)) hα0
  obtain ⟨hd1, ht1, hw1, hcap1⟩ := support4_divDiff_1 (hQ (σ 1)) hα1
  obtain ⟨hd2, ht2, hu2, hw2, hcap2⟩ := support4_divDiff_2 (hQ (σ 2)) hα2
  have hsum1 : (s (σ 0)).1 + (s (σ 1)).1 + (s (σ 2)).1 = (s 0).1 + (s 1).1 + (s 2).1 := by
    have := Equiv.sum_comp σ (fun i => (s i).1)
    simpa [Fin.sum_univ_three] using this
  have hsum2 : (s (σ 0)).2.1 + (s (σ 1)).2.1 + (s (σ 2)).2.1 =
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 := by
    have := Equiv.sum_comp σ (fun i => (s i).2.1)
    simpa [Fin.sum_univ_three] using this
  have hsum3 : (s (σ 0)).2.2.1 + (s (σ 1)).2.2.1 + (s (σ 2)).2.2.1 =
      (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1 := by
    have := Equiv.sum_comp σ (fun i => (s i).2.2.1)
    simpa [Fin.sum_univ_three] using this
  have hsum4 : (s (σ 0)).2.2.2 + (s (σ 1)).2.2.2 + (s (σ 2)).2.2.2 =
      (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2 := by
    have := Equiv.sum_comp σ (fun i => (s i).2.2.2)
    simpa [Fin.sum_univ_three] using this
  rw [hα_eq]
  simp only [Cap4_3, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply] at hcap0 hcap1 hcap2 ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

end SupportBounds

section MainTheorem

/-- **Main Four-Cap Bezoutian Spanning Theorem:**
If `m ⊆ E[X₀, X₁, X₂]` is a maximal ideal whose residue field `A = E[X₀, X₁, X₂] ⧸ m` is finite
separable over `E`, and `P₀, P₁, P₂ ∈ E[X₀, X₁, X₂]` have 4-cap supports summing to at most
`L0 + (3, 2, 1, 3)` and isolate `m` as a minimal prime of `Ideal.span {P₀, P₁, P₂}`, then the
images of the monomials in `Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2` span `A` over `E`. -/
theorem support4Cap3_spans_of_isMinimalPrime {E : Type*} [Field E]
    (m : Ideal (MvPolynomial (Fin 3) E)) [m.IsMaximal]
    [Module.Finite E (MvPolynomial (Fin 3) E ⧸ m)]
    [Algebra.IsSeparable E (MvPolynomial (Fin 3) E ⧸ m)]
    (L0 : ℕ × ℕ × ℕ × ℕ) (s : Fin 3 → ℕ × ℕ × ℕ × ℕ)
    (P : Fin 3 → MvPolynomial (Fin 3) E)
    (hs1 : (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3)
    (hs2 : (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2)
    (hs3 : (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1 ≤ L0.2.2.1 + 1)
    (hs4 : (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2 ≤ L0.2.2.2 + 3)
    (hP : ∀ i, ∀ α ∈ (P i).support, α ∈ Cap4_3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2)
    (hmin : (Ideal.span ({P 0, P 1, P 2} : Set (MvPolynomial (Fin 3) E))).IsMinimalPrime m) :
    Submodule.span E
      ((fun α => Ideal.Quotient.mk m (monomial α (1 : E))) ''
        Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2) = ⊤ := by
  let A := MvPolynomial (Fin 3) E ⧸ m
  let : Field A := Ideal.Quotient.field m
  let S : Submodule E A :=
    Submodule.span E ((fun α => Ideal.Quotient.mk m (monomial α (1 : E))) ''
      Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)
  by_contra hS_ne_top
  -- Build a nonzero `E`-linear functional `ℓ : A →ₗ[E] E` vanishing on `S`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hW_ne_bot : W ≠ ⊥ := fun hbot =>
    hS_ne_top (by simpa [hbot] using hW.codisjoint.eq_top)
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let bW := Module.Basis.ofVectorSpace E W
  have hw₀_repr_ne : ∃ j, bW.repr ⟨w₀, hw₀_mem⟩ j ≠ 0 := by
    by_contra h; push Not at h
    have h0 : (⟨w₀, hw₀_mem⟩ : W) = 0 :=
      bW.repr.injective (Finsupp.ext fun j => by simpa using h j)
    exact hw₀_ne (congr_arg Subtype.val h0)
  obtain ⟨j₀, hj₀⟩ := hw₀_repr_ne
  let projW : A →ₗ[E] W := W.projectionOnto S hW.symm
  let ℓ : A →ₗ[E] E := ((Finsupp.lapply j₀).comp bW.repr.toLinearMap).comp projW
  have hℓ_S : ∀ x ∈ S, ℓ x = 0 := fun x hx => by
    change (bW.repr (W.projectionOnto S hW.symm x)) j₀ = 0
    have h0 : W.projectionOnto S hW.symm x = 0 :=
      Submodule.projectionOnto_apply_right hW.symm ⟨x, hx⟩
    rw [h0, map_zero, Finsupp.zero_apply]
  have hℓ_ne : ℓ w₀ ≠ 0 := by
    change (bW.repr (W.projectionOnto S hW.symm (⟨w₀, hw₀_mem⟩ : W))) j₀ ≠ 0
    have h1 : W.projectionOnto S hW.symm (⟨w₀, hw₀_mem⟩ : W) = ⟨w₀, hw₀_mem⟩ :=
      Submodule.projectionOnto_apply_left hW.symm ⟨w₀, hw₀_mem⟩
    rw [h1]
    exact hj₀
  -- Decompose `algebraMap E K ∘ ℓ` in terms of the `d` distinct `E`-embeddings `σ : Fin d → (A →ₐ[E] K)`.
  let K := AlgebraicClosure E
  let d := Module.finrank E A
  obtain ⟨σ, hσ_inj, hσ_decomp⟩ := exists_algHom_decomp (E := E) (A := A)
  obtain ⟨c, hc⟩ := hσ_decomp ℓ
  have hex_c : ∃ i₀ : Fin d, c i₀ ≠ 0 := by
    by_contra h; push Not at h
    have h0 : algebraMap E K (ℓ w₀) = 0 := by
      rw [hc w₀]; exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]
    exact hℓ_ne ((map_eq_zero_iff (algebraMap E K) (algebraMap E K).injective).mp h0)
  obtain ⟨i₀, hi₀⟩ := hex_c
  let φ : MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) K := MvPolynomial.map (algebraMap E K)
  let Q : Fin 3 → MvPolynomial (Fin 3) K := fun l => φ (P l)
  have hQ_supp : ∀ l, ∀ α ∈ (Q l).support,
      α ∈ Cap4_3 (s l).1 (s l).2.1 (s l).2.2.1 (s l).2.2.2 := fun l α hα =>
    hP l α (MvPolynomial.support_map_subset (algebraMap E K) (P l) hα)
  let a : Fin d → (Fin 3 → K) := fun i j => σ i (Ideal.Quotient.mk m (X j))
  have ha_inj : Function.Injective a := fun i j hij => by
    apply hσ_inj
    refine AlgHom.ext fun x => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C r =>
      change σ i (algebraMap E A r) = σ j (algebraMap E A r)
      rw [AlgHom.commutes, AlgHom.commutes]
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X f k hf =>
      simp only [map_mul, hf]
      have hk : σ i (Ideal.Quotient.mk m (X k)) = σ j (Ideal.Quotient.mk m (X k)) :=
        congr_fun hij k
      rw [hk]
  have ha_mon : ∀ (i : Fin d) (α : Fin 3 →₀ ℕ),
      σ i (Ideal.Quotient.mk m (monomial α (1 : E))) = eval (a i) (monomial α (1 : K)) := fun i α => by
    rw [monomial_eq, map_one, one_mul, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp [a, map_pow]
  have hQ_zero : ∀ (i : Fin d) (l : Fin 3), eval (a i) (Q l) = 0 := fun i l => by
    have hev : eval (a i) (φ (P l)) = σ i (Ideal.Quotient.mk m (P l)) := by
      induction (P l) using MvPolynomial.induction_on with
      | C r =>
        rw [map_C, eval_C]
        change algebraMap E K r = σ i (algebraMap E A r)
        rw [AlgHom.commutes]
      | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X f k hf => simp [map_mul, φ, map_X, eval_X, a, hf]
    rw [hev]
    have hPl_m : P l ∈ m := hmin.1.2 (Ideal.subset_span (by fin_cases l <;> simp))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hPl_m, map_zero]
  -- Apply local minimal-prime power witness at `a i₀`.
  have hmin_K := isMinimalPrime_eval_ker_of_isMinimalPrime m P hmin (σ i₀)
  obtain ⟨N, sw, C_mat, hN, hsw_ne, hC_eq⟩ := minimal_prime_local_power Q (a i₀) hmin_K
  let B := bezoutian Q
  have hB_supp := support4_bezoutian hs1 hs2 hs3 hs4 hQ_supp
  -- Define `Ψ : R_K →ₗ[K] K` by `h ↦ extractTopCoeff (a i₀) N (C_mat.det * h)`.
  let Ψ : MvPolynomial (Fin 3) K →ₗ[K] K :=
    (extractTopCoeff (a i₀) N).comp (LinearMap.mulLeft K C_mat.det)
  have hΨ_eval : ∀ i : Fin d,
      Ψ (eval (fun k => C (a i k)) B) = if i = i₀ then (eval (a i₀) sw) ^ 3 else 0 := by
    intro i
    let D_mat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
      Matrix.of fun l j => eval (fun k => C (a i k)) (divDiff (Q l) j)
    let A_mat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) := C_mat * D_mat
    have hdet_eq : C_mat.det * eval (fun k => C (a i k)) B = A_mat.det := by
      rw [eval_bezoutian]
      exact (Matrix.det_mul C_mat D_mat).symm
    change extractTopCoeff (a i₀) N (C_mat.det * eval (fun k => C (a i k)) B) = _
    rw [hdet_eq]
    have hA_mulVec : ∀ r : Fin 3,
        ∑ j : Fin 3, A_mat r j * (X j - C (a i j)) = sw * (X r - C (a i₀ r)) ^ N := fun r => by
      simp_rw [A_mat, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin 3,
          ∑ j : Fin 3, C_mat r l * D_mat l j * (X j - C (a i j)) = C_mat r l * Q l := fun l => by
        have hid := eval_divDiff_identity (Q l) (a i)
        rw [hQ_zero i l, map_zero, sub_zero] at hid
        calc ∑ j : Fin 3, C_mat r l * D_mat l j * (X j - C (a i j))
            = C_mat r l * ∑ j : Fin 3, (X j - C (a i j)) * D_mat l j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = C_mat r l * Q l := by
              rw [show (∑ j : Fin 3, (X j - C (a i j)) * D_mat l j) = Q l from hid]
      simp_rw [hinner]
      exact (hC_eq r).symm
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      let y : Fin 3 → MvPolynomial (Fin 3) K := fun j => X j - C (a i j)
      let M₂ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
        Matrix.diagonal (fun j => sw * y j ^ (N - 1))
      have hM₂_mul : ∀ r : Fin 3,
          ∑ j : Fin 3, M₂ r j * y j = sw * y r ^ N := fun r => by
        rw [Finset.sum_eq_single r]
        · simp only [M₂, Matrix.diagonal_apply_eq]
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
        · intro j _ hjr; simp [M₂, Matrix.diagonal_apply_ne _ hjr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      have hdiff_mem := det_sub_det_mem_span_of_mulVec_eq (a i) A_mat M₂
        (fun r => (hA_mulVec r).trans (hM₂_mul r).symm)
      have hspan_le : Ideal.span ({∑ j : Fin 3, M₂ 0 j * y j, ∑ j : Fin 3, M₂ 1 j * y j,
          ∑ j : Fin 3, M₂ 2 j * y j} : Set (MvPolynomial (Fin 3) K)) ≤
          Ideal.span ({y 0 ^ N, y 1 ^ N, y 2 ^ N} : Set (MvPolynomial (Fin 3) K)) := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl | rfl)
        · rw [hM₂_mul 0]; exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
        · rw [hM₂_mul 1]; exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
        · rw [hM₂_mul 2]; exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
      have hdiff0 : extractTopCoeff (a i) N (A_mat.det - M₂.det) = 0 :=
        extractTopCoeff_eq_zero_of_mem_J (a i) hN (hspan_le hdiff_mem)
      have hM₂_det : M₂.det = sw ^ 3 * (y 0 * y 1 * y 2) ^ (N - 1) := by
        rw [Matrix.det_diagonal, Fin.prod_univ_three, mul_pow, mul_pow]; ring
      have heq_ext : extractTopCoeff (a i) N A_mat.det = extractTopCoeff (a i) N M₂.det :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hdiff0)
      rw [heq_ext, hM₂_det]
      exact extractTopCoeff_s_pow_mul (a i) sw
    · rw [ite_eq_right hi]
      have hne : a i ≠ a i₀ := fun h => hi (ha_inj h)
      exact extractTopCoeff_eq_zero_of_mem_J (a i₀) hN
        (det_mem_J_of_ne (a i₀) (a i) hne A_mat sw hA_mulVec)
  -- Swap the finite sum over `B.support ⊆ Cap4_3 L0` and `i : Fin d`: contradiction!
  have hsum_zero : ∑ α ∈ B.support,
      Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hmemS : Ideal.Quotient.mk m (monomial α (1 : E)) ∈ S :=
      Submodule.subset_span ⟨α, hB_supp α hα, rfl⟩
    rw [hℓ_S _ hmemS, map_zero, mul_zero]
  have hsum_nonzero : ∑ α ∈ B.support,
      Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) =
      c i₀ * (eval (a i₀) sw) ^ 3 := by
    have hexpand : ∀ α ∈ B.support,
        Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) =
        ∑ i : Fin d, c i * (Ψ (B.coeff α) * eval (a i) (monomial α (1 : K))) := fun α _ => by
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha_mon i α]; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hinner : ∀ i : Fin d,
        ∑ α ∈ B.support, c i * (Ψ (B.coeff α) * eval (a i) (monomial α (1 : K))) =
        c i * Ψ (eval (fun k => C (a i k)) B) := fun i => by
      rw [← Finset.mul_sum]
      congr 1
      conv_rhs => rw [B.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hev : eval (fun k => C (a i k)) (monomial α (B.coeff α)) =
          (eval (a i) (monomial α (1 : K))) • (B.coeff α) := by
        rw [eval_monomial, eval_monomial, one_mul, Algebra.smul_def, mul_comm]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        refine Finset.prod_congr rfl fun j _ => by rw [map_pow]; rfl
      rw [hev, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hinner, hΨ_eval]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii₀; simp [hii₀]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  rw [hsum_zero] at hsum_nonzero
  exact mul_ne_zero hi₀ (pow_ne_zero 3 hsw_ne) hsum_nonzero.symm

end MainTheorem

end
end BezoutianSpan4Cap7014
