import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
set_option Elab.async false

-- merged module P64FoundTrunc
section Merged_P64FoundTrunc
set_option Elab.async false

/-!
# Shared polynomial foundations: orders of bivariates, inverses modulo `X ^ s`

Bivariates are `Polynomial (Polynomial K)` with the outer variable `V` and the inner variable `U`
(the line coordinates of `P64LineOrder.lineShift`, with `K = F[Z]` or its fraction field).

* `OrdAtLeast k f`: every coefficient of `U^a V^b` with `a + b < k` vanishes.
  `ordAtLeast_mul` is the superadditivity of the order over any commutative semiring (the
  additive version over a domain is `P64LineOrder.tord_mul`).
* `mono a b = U^a V^b`, `coeff_mono`.
* `exists_mul_sub_one_X_pow_dvd`: a polynomial with unit constant term is a unit modulo `X ^ s`
  (Newton iteration).
* `exists_eq_lift_add_U_mul`: `f = f(0, V) + U·f₁`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Found

open Polynomial

section Order

variable {K : Type*} [CommSemiring K]

/-- The order (least total degree of a monomial `U^a V^b`) of `f` is at least `k`. -/
def OrdAtLeast (k : ℕ) (f : Polynomial (Polynomial K)) : Prop :=
  ∀ a b, a + b < k → (f.coeff b).coeff a = 0

lemma ordAtLeast_zero_left (f : Polynomial (Polynomial K)) : OrdAtLeast 0 f :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)


lemma OrdAtLeast.mono {k l : ℕ} {f : Polynomial (Polynomial K)} (h : OrdAtLeast k f)
    (hlk : l ≤ k) : OrdAtLeast l f :=
  fun a b hab => h a b (by omega)

lemma OrdAtLeast.add {k : ℕ} {f g : Polynomial (Polynomial K)} (hf : OrdAtLeast k f)
    (hg : OrdAtLeast k g) : OrdAtLeast k (f + g) := by
  intro a b hab
  simp [hf a b hab, hg a b hab]

/-- Superadditivity of the order. -/
theorem ordAtLeast_mul {k l : ℕ} {f g : Polynomial (Polynomial K)} (hf : OrdAtLeast k f)
    (hg : OrdAtLeast l g) : OrdAtLeast (k + l) (f * g) := by
  intro a b hab
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun aa haa => ?_
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij haa
  by_cases h1 : aa.1 + ij.1 < k
  · rw [hf _ _ h1, zero_mul]
  · rw [hg _ _ (by omega), mul_zero]

/-- `U ^ s = C (X ^ s)` has order at least `s`. -/
lemma ordAtLeast_U_pow (s : ℕ) : OrdAtLeast s (C (X ^ s) : Polynomial (Polynomial K)) := by
  intro a b hab
  rw [coeff_C]
  split_ifs with hb
  · rw [coeff_X_pow]
    split_ifs <;> first | rfl | omega
  · rfl

/-- `V ^ s = X ^ s` has order at least `s`. -/
lemma ordAtLeast_V_pow (s : ℕ) : OrdAtLeast s (X ^ s : Polynomial (Polynomial K)) := by
  intro a b hab
  rw [coeff_X_pow]
  split_ifs with hb
  · subst hb
    rw [coeff_one]
    split_ifs <;> first | rfl | omega
  · rfl

/-- The monomial `U^a V^b`. -/
noncomputable def mono (a b : ℕ) : Polynomial (Polynomial K) := monomial b (monomial a 1)

lemma coeff_mono (a b a' b' : ℕ) :
    ((mono (K := K) a b).coeff b').coeff a' = if a = a' ∧ b = b' then 1 else 0 := by
  unfold mono
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rw [coeff_monomial, Finsupp.single_apply]; simp [h2.1]
  · rw [coeff_monomial, Finsupp.single_apply]
    exact if_neg (fun h => h2 ⟨h, h1⟩)
  · exact absurd h2.2 h1
  · rfl


end Order

section Inverse

variable {K : Type*} [CommRing K]

lemma newton_step {p w : K[X]} {s : ℕ} (h : X ^ s ∣ w * p - 1) :
    X ^ (2 * s) ∣ (w * (2 - w * p)) * p - 1 := by
  obtain ⟨q, hq⟩ := h
  refine ⟨-(q ^ 2), ?_⟩
  have : (w * (2 - w * p)) * p - 1 = -((w * p - 1) ^ 2) := by ring
  rw [this, hq]
  ring

/-- A polynomial with unit constant term is a unit modulo `X ^ s`. -/
theorem exists_mul_sub_one_X_pow_dvd {p : K[X]} (hp : IsUnit (p.coeff 0)) (s : ℕ) :
    ∃ w : K[X], X ^ s ∣ w * p - 1 := by
  obtain ⟨u, hu⟩ := hp
  have base : X ^ 1 ∣ C (↑u⁻¹ : K) * p - 1 := by
    rw [pow_one, X_dvd_iff, coeff_sub, coeff_C_mul, Polynomial.coeff_one_zero, ← hu]
    simp
  have key : ∀ k : ℕ, ∃ w : K[X], X ^ (2 ^ k) ∣ w * p - 1 := by
    intro k
    induction k with
    | zero => exact ⟨_, by simpa using base⟩
    | succ k ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨w * (2 - w * p), ?_⟩
        rw [pow_succ, mul_comm]
        exact newton_step hw
  obtain ⟨w, hw⟩ := key s
  exact ⟨w, (pow_dvd_pow X (Nat.lt_two_pow_self).le).trans hw⟩

end Inverse

section Split

variable {K : Type*} [CommRing K]

/-- `f(0, V)` lifted back to a bivariate (constant in `U`). -/
noncomputable def atU0 (f : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  f.map ((C : K →+* K[X]).comp (constantCoeff (R := K)))

lemma coeff_atU0 (f : Polynomial (Polynomial K)) (b : ℕ) :
    (atU0 f).coeff b = C ((f.coeff b).coeff 0) := by
  simp [atU0, coeff_map]

/-- `f = f(0, V) + U·f₁`. -/
theorem exists_eq_atU0_add_U_mul (f : Polynomial (Polynomial K)) :
    ∃ f₁ : Polynomial (Polynomial K), f = atU0 f + C X * f₁ := by
  have hd : C X ∣ f - atU0 f := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_atU0]
    exact X_dvd_sub_C
  obtain ⟨f₁, hf₁⟩ := hd
  exact ⟨f₁, by rw [← hf₁]; ring⟩

end Split

end P64Found
end ProximityPrize.SubmissionBinaryLower

end Merged_P64FoundTrunc

-- merged module P64C7WS
section Merged_P64C7WS
set_option Elab.async false

/-!
# Lemma WS (dlt.md section 2): `V`-degrees below `ν` span modulo `(U^s, V^s, R)`

In line coordinates `S = R(x_i + U, y_i(Z) + V, Z)` over a field `K` (dlt.md uses `K = F(Z)`),
with `S(0, V) = V^ν · R''(V)` and `R''(0)` a unit. Every bivariate is congruent modulo
`J = (U^s, V^s, S)` to one supported on `U^a V^b` with `a < s` and `b < min(ν, s)`.

Proof: `V^ν ≡ -U·w·S₁ (mod J)` where `w R'' ≡ 1 (mod V^s)` and `S = S(0, V) + U·S₁`, then
descending induction on the `U`-exponent.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7

open Polynomial P64Found

variable {K : Type*} [CommRing K]

/-- The ideal `(U^s, V^s, S)`. -/
noncomputable def boxIdeal (s : ℕ) (S : Polynomial (Polynomial K)) : Ideal (Polynomial (Polynomial K)) :=
  Ideal.span {C (X ^ s), X ^ s, S}

/-- `g` is supported on `U^a V^b` with `a < s` and `b < t`. -/
def InBox (s t : ℕ) (g : Polynomial (Polynomial K)) : Prop :=
  ∀ a b, (s ≤ a ∨ t ≤ b) → (g.coeff b).coeff a = 0

lemma inBox_zero (s t : ℕ) : InBox s t (0 : Polynomial (Polynomial K)) := by
  intro a b _
  simp

lemma InBox.add {s t : ℕ} {f g : Polynomial (Polynomial K)} (hf : InBox s t f)
    (hg : InBox s t g) : InBox s t (f + g) := by
  intro a b h
  simp [hf a b h, hg a b h]

lemma U_pow_mem (s : ℕ) (S : Polynomial (Polynomial K)) : C (X ^ s) ∈ boxIdeal s S :=
  Ideal.subset_span (by simp)

lemma V_pow_mem (s : ℕ) (S : Polynomial (Polynomial K)) :
    (X ^ s : Polynomial (Polynomial K)) ∈ boxIdeal s S :=
  Ideal.subset_span (by simp)

lemma S_mem (s : ℕ) (S : Polynomial (Polynomial K)) : S ∈ boxIdeal s S :=
  Ideal.subset_span (by simp)

lemma U_pow_mul_mem (s : ℕ) (S : Polynomial (Polynomial K)) {a : ℕ} (ha : s ≤ a)
    (f : Polynomial (Polynomial K)) : C (X ^ a) * f ∈ boxIdeal s S := by
  have : (C (X ^ a) : Polynomial (Polynomial K)) = C (X ^ s) * C (X ^ (a - s)) := by
    rw [← C_mul, ← pow_add, Nat.add_sub_cancel' ha]
  rw [this, mul_assoc]
  exact Ideal.mul_mem_right _ _ (U_pow_mem s S)

lemma atU0_eq_map (f : Polynomial (Polynomial K)) :
    atU0 f = (f.map (constantCoeff (R := K))).map C := by
  simp [atU0, Polynomial.map_map]

/-- `V^t ≡ -U·B (mod J)` with `t = min(ν, s)`. -/
lemma exists_V_pow_add_U_mul_mem (s ν : ℕ) (S : Polynomial (Polynomial K)) (R'' : K[X])
    (hS0 : S.map (constantCoeff (R := K)) = X ^ ν * R'') (hu : IsUnit (R''.coeff 0)) :
    ∃ B, (X ^ min ν s : Polynomial (Polynomial K)) + C X * B ∈ boxIdeal s S := by
  by_cases hνs : ν ≤ s
  · rw [min_eq_left hνs]
    obtain ⟨w, q, hq⟩ := exists_mul_sub_one_X_pow_dvd hu s
    obtain ⟨S₁, hS₁⟩ := exists_eq_atU0_add_U_mul S
    refine ⟨(w.map C) * S₁, ?_⟩
    -- X^ν = X^ν (1 - w R'') + w X^ν R'' and w X^ν R'' = w·S(0,V) = w (S - U S₁)
    have hlift : atU0 S = (X ^ ν : Polynomial (Polynomial K)) * R''.map C := by
      rw [atU0_eq_map, hS0, Polynomial.map_mul, Polynomial.map_pow, map_X]
    have key : (X ^ ν : Polynomial (Polynomial K)) + C X * ((w.map C) * S₁) =
        -(X ^ ν * q.map C * X ^ s) + (w.map C) * S := by
      have hwq : (w.map C) * (R''.map C) - 1 = (X ^ s * q).map C := by
        rw [← hq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one]
      have hX : ((X : K[X]) ^ s * q).map C = (X ^ s : Polynomial (Polynomial K)) * q.map C := by
        rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
      rw [hX] at hwq
      have hS' : S = (X ^ ν : Polynomial (Polynomial K)) * R''.map C + C X * S₁ := by
        rw [← hlift]; exact hS₁
      rw [hS']
      linear_combination (-(X ^ ν : Polynomial (Polynomial K))) * hwq
    rw [key]
    exact add_mem (neg_mem (Ideal.mul_mem_left _ _ (V_pow_mem s S)))
      (Ideal.mul_mem_left _ _ (S_mem s S))
  · rw [min_eq_right (by omega)]
    exact ⟨0, by simpa using V_pow_mem s S⟩

/-- Lemma WS. -/
theorem exists_inBox_sub_mem [Nontrivial K] (s ν : ℕ) (S : Polynomial (Polynomial K)) (R'' : K[X])
    (hS0 : S.map (constantCoeff (R := K)) = X ^ ν * R'') (hu : IsUnit (R''.coeff 0))
    (f : Polynomial (Polynomial K)) :
    ∃ g, InBox s (min ν s) g ∧ f - g ∈ boxIdeal s S := by
  obtain ⟨B, hB⟩ := exists_V_pow_add_U_mul_mem s ν S R'' hS0 hu
  set t := min ν s
  have main : ∀ k a (f : Polynomial (Polynomial K)), s ≤ a + k →
      ∃ g, InBox s t g ∧ C (X ^ a) * f - g ∈ boxIdeal s S := by
    intro k
    induction k with
    | zero =>
        intro a f ha
        exact ⟨0, inBox_zero s t, by rw [sub_zero]; exact U_pow_mul_mem s S (by omega) f⟩
    | succ k ih =>
        intro a f ha
        by_cases hsa : s ≤ a
        · exact ⟨0, inBox_zero s t, by rw [sub_zero]; exact U_pow_mul_mem s S hsa f⟩
        obtain ⟨f₁, hf₁⟩ := exists_eq_atU0_add_U_mul f
        set f0 := f.map (constantCoeff (R := K))
        set lo := (f0 %ₘ X ^ t).map (C : K →+* K[X])
        set hi := (f0 /ₘ X ^ t).map (C : K →+* K[X])
        have hsplit : atU0 f = lo + X ^ t * hi := by
          have h0 := modByMonic_add_div f0 (X ^ t)
          rw [atU0_eq_map]
          change f0.map C = _
          conv_lhs => rw [← h0]
          simp [lo, hi, Polynomial.map_add, Polynomial.map_mul]
        obtain ⟨g', hg', hmem⟩ := ih (a + 1) (f₁ - B * hi) (by omega)
        refine ⟨C (X ^ a) * lo + g', ?_, ?_⟩
        · refine InBox.add ?_ hg'
          intro a' b hab
          rw [coeff_C_mul]
          have hlo : lo.coeff b = C ((f0 %ₘ X ^ t).coeff b) := by simp [lo, coeff_map]
          rw [hlo, mul_comm, coeff_C_mul, coeff_X_pow]
          rcases hab with hab | hab
          · have : a' ≠ a := by
              intro h; subst h
              omega
            simp [this]
          · have hdeg : ((f0 %ₘ X ^ t)).coeff b = 0 := by
              apply coeff_eq_zero_of_degree_lt
              calc (f0 %ₘ X ^ t).degree < (X ^ t : K[X]).degree :=
                    degree_modByMonic_lt _ (monic_X_pow t)
                _ ≤ t := degree_X_pow_le t
                _ ≤ b := by exact_mod_cast hab
            simp [hdeg]
        · have e : C (X ^ a) * f - (C (X ^ a) * lo + g') =
              (C (X ^ (a + 1)) * (f₁ - B * hi) - g') +
                C (X ^ a) * hi * (X ^ t + C X * B) := by
            rw [hf₁, hsplit, pow_succ, C_mul]
            ring
          rw [e]
          exact add_mem hmem (Ideal.mul_mem_left _ _ hB)
  obtain ⟨g, hg, hmem⟩ := main s 0 f (by omega)
  exact ⟨g, hg, by simpa using hmem⟩

end P64C7
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7WS

-- merged module P64C7HS
section Merged_P64C7HS
set_option Elab.async false

/-!
# Lemma HS and the basis extraction of Theorem DLT (dlt.md section 2)

Over a field `K`, with `S` of order at least `μ` and `S(0, V) = V^ν R''(V)`, `R''(0) ≠ 0`:

* `finrank_range_tri_ge` (Lemma HS): the monomials `U^a V^b` with `a + b < s` span a subspace of
  `K[U, V] / (U^s, V^s, S)` of dimension at least `|tri s| - |tri (s - μ)|`
  `= s(s+1)/2 - (s-μ)(s-μ+1)/2 = λ_s`. Only superadditivity of the order is used: an element of the
  ideal of total degree `< s` is the truncation of `G·S`, which depends only on `G` below `s - μ`.
* `exists_indep_monomials` (Lemmas WS + HS): a set `Λ` of exponents `(a, b)` with `a < s`,
  `b < min(ν, s)`, `|Λ| ≥ λ_s`, whose monomials are linearly independent modulo the ideal.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7

open Polynomial P64Found Module

variable {K : Type*} [Field K]

/-- Exponents `(a, b)` with `a + b < k`. -/
def tri (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n)

lemma mem_tri {k : ℕ} {p : ℕ × ℕ} : p ∈ tri k ↔ p.1 + p.2 < k := by
  simp [tri]

lemma card_tri (k : ℕ) : (tri k).card = k * (k + 1) / 2 := by
  rw [tri, Finset.card_biUnion]
  · simp only [Finset.Nat.card_antidiagonal]
    have h := Finset.sum_range_succ' (fun i => i) k
    simp only [add_zero] at h
    rw [← h, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    exact hij (hp.symm.trans hq)

/-- Coefficients of a combination of monomials indexed by a finset. -/
lemma coeff_sum_mono (T : Finset (ℕ × ℕ)) (c : T → K) (a b : ℕ) :
    ((∑ q : T, c q • mono (K := K) q.1.1 q.1.2).coeff b).coeff a =
      if h : (a, b) ∈ T then c ⟨(a, b), h⟩ else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  simp only [Polynomial.coeff_smul, smul_eq_mul, coeff_mono]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(a, b), h⟩]
    · simp
    · intro q hq
      have : ¬(q.1.1 = a ∧ q.1.2 = b) := by
        rintro ⟨h1, h2⟩
        apply hq
        ext <;> simp [h1, h2]
      simp [this]
  · refine Finset.sum_eq_zero fun q _ => ?_
    have : ¬(q.1.1 = a ∧ q.1.2 = b) := by
      rintro ⟨h1, h2⟩
      apply h
      have : q.1 = (a, b) := Prod.ext h1 h2
      exact this ▸ q.2
    simp [this]

/-- Combination of monomials indexed by `T`. -/
noncomputable def comb (T : Finset (ℕ × ℕ)) : (T → K) →ₗ[K] Polynomial (Polynomial K) :=
  Fintype.linearCombination K (fun q : T => mono (K := K) q.1.1 q.1.2)

lemma comb_apply (T : Finset (ℕ × ℕ)) (c : T → K) :
    comb T c = ∑ q : T, c q • mono (K := K) q.1.1 q.1.2 := rfl

/-- Coefficient extraction on `T`. -/
noncomputable def extr (T : Finset (ℕ × ℕ)) : Polynomial (Polynomial K) →ₗ[K] (T → K) where
  toFun f q := (f.coeff q.1.2).coeff q.1.1
  map_add' f g := by ext q; simp
  map_smul' c f := by ext q; simp [Polynomial.coeff_smul]

/-- A polynomial supported on `T` is the combination of its coefficients. -/
lemma eq_comb_extr {T : Finset (ℕ × ℕ)} {g : Polynomial (Polynomial K)}
    (hg : ∀ a b, (a, b) ∉ T → (g.coeff b).coeff a = 0) : comb T (extr T g) = g := by
  ext b a
  rw [comb_apply, coeff_sum_mono]
  split_ifs with h
  · rfl
  · exact (hg a b h).symm

section Quot

variable (s μ : ℕ) (S : Polynomial (Polynomial K))

/-- The class map of the monomials of `tri s` to `K[U, V] / (U^s, V^s, S)`. -/
noncomputable def psi : (tri s → K) →ₗ[K] (Polynomial (Polynomial K) ⧸ boxIdeal s S) :=
  (Ideal.Quotient.mkₐ K (boxIdeal s S)).toLinearMap ∘ₗ comb (tri s)

/-- Coefficients below `s` of `S·G`, for `G` supported on `tri (s - μ)`. -/
noncomputable def theta : (tri (s - μ) → K) →ₗ[K] (tri s → K) :=
  extr (tri s) ∘ₗ LinearMap.mulLeft K S ∘ₗ comb (tri (s - μ))

lemma ker_psi_le (hS : OrdAtLeast μ S) : LinearMap.ker (psi s S) ≤ LinearMap.range (theta s μ S) := by
  intro c hc
  rw [LinearMap.mem_ker, psi, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, boxIdeal] at hc
  obtain ⟨A, z, hz, hAz⟩ := Ideal.mem_span_insert.mp hc
  obtain ⟨B, z', hz', hBz⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨G, hG⟩ := Ideal.mem_span_singleton'.mp hz'
  refine ⟨extr (tri (s - μ)) G, ?_⟩
  ext q
  have hq := mem_tri.mp q.2
  -- the truncation of G agrees with G below s - μ
  have hdiff : OrdAtLeast (s - μ) (G - comb (tri (s - μ)) (extr (tri (s - μ)) G)) := by
    intro a b hab
    rw [coeff_sub, coeff_sub, comb_apply, coeff_sum_mono, dif_pos (mem_tri.mpr hab)]
    simp [extr]
  have h0 := ordAtLeast_mul hdiff hS
  have hA := ordAtLeast_mul (ordAtLeast_zero_left A) (ordAtLeast_U_pow (K := K) s)
  have hB := ordAtLeast_mul (ordAtLeast_zero_left B) (ordAtLeast_V_pow (K := K) s)
  have hc' : c q = ((comb (tri s) c).coeff q.1.2).coeff q.1.1 := by
    rw [comb_apply, coeff_sum_mono, dif_pos (by simpa using q.2)]
  rw [hc', hAz, hBz, ← hG]
  simp only [theta, extr, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.mulLeft_apply]
  have e1 := hA q.1.1 q.1.2 (by omega)
  have e2 := hB q.1.1 q.1.2 (by omega)
  have e3 := h0 q.1.1 q.1.2 (by omega)
  rw [sub_mul, coeff_sub, coeff_sub, sub_eq_zero] at e3
  rw [coeff_add, coeff_add, coeff_add, coeff_add, e1, e2, zero_add, zero_add, e3, mul_comm]
  rfl

/-- Lemma HS: the classes of `tri s` span at least `λ_s` dimensions. -/
theorem finrank_range_psi_ge (hS : OrdAtLeast μ S) :
    (tri s).card - (tri (s - μ)).card ≤ finrank K (LinearMap.range (psi s S)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (psi s S)
  have h2 : finrank K (LinearMap.ker (psi s S)) ≤ (tri (s - μ)).card := by
    calc finrank K (LinearMap.ker (psi s S))
        ≤ finrank K (LinearMap.range (theta s μ S)) := Submodule.finrank_mono (ker_psi_le s μ S hS)
      _ ≤ finrank K (tri (s - μ) → K) := LinearMap.finrank_range_le _
      _ = (tri (s - μ)).card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  omega

end Quot

/-- Lemmas WS and HS: a set `Λ` of at least `λ_s` exponents `(a, b)` with `a < s`, `b < min(ν, s)`
whose monomials are linearly independent modulo `(U^s, V^s, S)`. -/
theorem exists_indep_monomials (s μ ν : ℕ) (S : Polynomial (Polynomial K)) (R'' : K[X])
    (hS : OrdAtLeast μ S) (hS0 : S.map (constantCoeff (R := K)) = X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) :
    ∃ Λ : Finset (ℕ × ℕ), (∀ p ∈ Λ, p.1 < s ∧ p.2 < min ν s) ∧
      (tri s).card - (tri (s - μ)).card ≤ Λ.card ∧
      ∀ c : ℕ × ℕ → K, (∑ p ∈ Λ, c p • mono (K := K) p.1 p.2) ∈ boxIdeal s S →
        ∀ p ∈ Λ, c p = 0 := by
  classical
  set t := min ν s
  set box := Finset.range s ×ˢ Finset.range t
  set Q := Polynomial (Polynomial K) ⧸ boxIdeal s S
  let mk := (Ideal.Quotient.mkₐ K (boxIdeal s S)).toLinearMap
  let v : box → Q := fun q => mk (mono q.1.1 q.1.2)
  -- the box monomials span the quotient (Lemma WS)
  have hspan : LinearMap.range (psi s S) ≤ Submodule.span K (Set.range v) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨g, hg, hmem⟩ := exists_inBox_sub_mem s ν S R'' hS0 (isUnit_iff_ne_zero.mpr hu)
      (comb (tri s) c)
    have hgc : g = comb box (extr box g) := by
      refine (eq_comb_extr fun a b hab => hg a b ?_).symm
      simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hab
      exact hab
    have : psi s S c = mk g := by
      simp only [psi, mk, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.mpr hmem
    rw [this, hgc, comb_apply, map_sum]
    exact Submodule.sum_mem _ fun q _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have : Module.Finite K (Submodule.span K (Set.range v)) :=
    Module.Finite.span_of_finite K (Set.finite_range v)
  have hdim := (finrank_range_psi_ge s μ S hS).trans (Submodule.finrank_mono hspan)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K v
  letI : Fintype κ := Fintype.ofInjective a ha
  have hcard := finrank_span_eq_card hli
  rw [hsp] at hcard
  have hinj : Function.Injective (fun k => (a k : ℕ × ℕ)) := Subtype.val_injective.comp ha
  refine ⟨Finset.univ.image (fun k => (a k : ℕ × ℕ)), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    have := (a k).2
    simp only [box, Finset.mem_product, Finset.mem_range] at this
    exact this
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← hcard]
    exact hdim
  · intro c hc p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.sum_image (fun x _ y _ h => hinj h)] at hc
    have h0 : ∑ k' : κ, c (a k' : ℕ × ℕ) • (v ∘ a) k' = 0 := by
      have h1 : mk (∑ k' : κ, c (a k' : ℕ × ℕ) • mono (K := K) (a k' : ℕ × ℕ).1 (a k').1.2) = 0 := by
        show Ideal.Quotient.mkₐ K _ _ = 0
        rw [Ideal.Quotient.mkₐ_eq_mk]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hc
      rw [map_sum] at h1
      simp only [map_smul] at h1
      exact h1
    exact Fintype.linearIndependent_iff.mp hli _ h0 k

end P64C7
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7HS
