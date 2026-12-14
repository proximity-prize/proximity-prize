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
import ProximityPrize.SubmissionBinaryLower.GroupOfExceptionalSupport
import Mathlib.RingTheory.Polynomial.Basic

-- Source unit P64C7HS.lean
section UnitOfP64C7HS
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
end UnitOfP64C7HS

-- Source unit P64C7Truncation.lean
section UnitOfP64C7Truncation
set_option Elab.async false

/-!
# Truncated multiples for the bounded-pole count

Projection to a finite exponent set is linear. If the set covers all terms
below normal degree `s` in `U`, the discarded part is divisible by `U^s`.
Primality of `U` then makes truncation of `S*G` injective on bounded cofactors.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Truncation

open Polynomial P64Found

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

noncomputable def U : Tri := Polynomial.C (Polynomial.X : Polynomial (Polynomial F))

noncomputable def cut (T : Finset (ℕ × ℕ × ℕ)) : Tri →ₗ[F] Tri :=
  (comb3 T).comp (extr3 T)

lemma c3_cut (T : Finset (ℕ × ℕ × ℕ)) (R : Tri) (a b l : ℕ) :
    c3 (cut T R) a b l = if (a, b, l) ∈ T then c3 R a b l else 0 := by
  classical
  rw [cut, LinearMap.comp_apply, c3_comb3]
  split_ifs <;> rfl

lemma cut_mem (T : Finset (ℕ × ℕ × ℕ)) (R : Tri) : cut T R ∈ supp T :=
  comb3_mem_supp T (extr3 T R)

lemma U_pow_dvd_iff (s : ℕ) (R : Tri) :
    U ^ s ∣ R ↔ ∀ a b, a < s → (R.coeff b).coeff a = 0 := by
  rw [U, ← Polynomial.C_pow, Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h a b ha
    exact Polynomial.X_pow_dvd_iff.mp (h b) a ha
  · intro h b
    exact Polynomial.X_pow_dvd_iff.mpr (fun a ha => h a b ha)

lemma eq_zero_of_U_pow_dvd (s : ℕ) (T : Finset (ℕ × ℕ × ℕ)) (R : Tri)
    (hT : ∀ p ∈ T, p.1 < s) (hR : R ∈ supp T) (hd : U ^ s ∣ R) : R = 0 := by
  ext b a l
  by_cases ha : a < s
  · have hz := (U_pow_dvd_iff s R).mp hd a b ha
    simp [hz]
  · exact hR a b l (fun hp => ha (hT _ hp))

lemma U_pow_dvd_sub_cut (s : ℕ) (T : Finset (ℕ × ℕ × ℕ)) (R : Tri)
    (hcover : ∀ a b l, a < s → c3 R a b l ≠ 0 → (a, b, l) ∈ T) :
    U ^ s ∣ R - cut T R := by
  classical
  apply (U_pow_dvd_iff s _).mpr
  intro a b ha
  ext l
  change c3 (R - cut T R) a b l = 0
  have hc : c3 (R - cut T R) a b l = c3 R a b l - c3 (cut T R) a b l := by
    simp [c3]
  rw [hc, c3_cut]
  by_cases hp : (a, b, l) ∈ T
  · simp [hp]
  · have hz : c3 R a b l = 0 := by
      by_contra hn
      exact hp (hcover a b l ha hn)
    simp [hp, hz]

lemma prime_U : Prime (U : Tri) :=
  Polynomial.prime_C_iff.mpr Polynomial.prime_X

lemma not_U_dvd (S : Tri)
    (hS : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0) : ¬ U ∣ S := by
  intro hd
  apply hS
  refine Polynomial.ext_iff.2 fun b => ?_
  have hb := (Polynomial.C_dvd_iff_dvd_coeff _ S).mp hd b
  have hz := Polynomial.X_dvd_iff.mp hb
  simpa using hz

noncomputable def multipleMap (S : Tri) (BT MT : Finset (ℕ × ℕ × ℕ)) :
    supp (F := F) MT →ₗ[F] supp (F := F) BT :=
  LinearMap.codRestrict (supp BT)
    ((cut BT).comp ((LinearMap.mulLeft F S).comp (supp MT).subtype))
    (fun G => cut_mem BT (S * G.1))

lemma multipleMap_val (S : Tri) (BT MT : Finset (ℕ × ℕ × ℕ)) (G : supp (F := F) MT) :
    (multipleMap S BT MT G).1 = cut BT (S * G.1) := rfl

theorem multipleMap_injective (S : Tri) (s : ℕ) (BT MT : Finset (ℕ × ℕ × ℕ))
    (hS : S.map (Polynomial.constantCoeff (R := Polynomial F)) ≠ 0)
    (hMT : ∀ p ∈ MT, p.1 < s)
    (hcover : ∀ G ∈ supp (F := F) MT, ∀ a b l,
      a < s → c3 (S * G) a b l ≠ 0 → (a, b, l) ∈ BT) :
    Function.Injective (multipleMap S BT MT) := by
  apply (injective_iff_map_eq_zero (multipleMap S BT MT)).mpr
  intro G hG
  apply Subtype.ext
  have hc : cut BT (S * G.1) = 0 := congrArg Subtype.val hG
  have hd := U_pow_dvd_sub_cut s BT (S * G.1) (hcover G.1 G.2)
  rw [hc, sub_zero] at hd
  have hdiv : U ^ s ∣ G.1 := prime_U.pow_dvd_of_dvd_mul_left s (not_U_dvd S hS) hd
  exact eq_zero_of_U_pow_dvd s MT G.1 hMT G.2 hdiv

noncomputable def residualIdeal (s : ℕ) (S : Tri) : Ideal Tri :=
  Ideal.span {U ^ s, S}

lemma residual_U_mem (s : ℕ) (S : Tri) : U ^ s ∈ residualIdeal s S :=
  Ideal.subset_span (by simp)

lemma residual_S_mem (s : ℕ) (S : Tri) : S ∈ residualIdeal s S :=
  Ideal.subset_span (by simp)

theorem multipleMap_mem (S : Tri) (s : ℕ) (BT MT : Finset (ℕ × ℕ × ℕ))
    (hcover : ∀ G ∈ supp (F := F) MT, ∀ a b l,
      a < s → c3 (S * G) a b l ≠ 0 → (a, b, l) ∈ BT) (G : supp (F := F) MT) :
    (multipleMap S BT MT G).1 ∈ residualIdeal s S := by
  have hs : S * G.1 ∈ residualIdeal s S := Ideal.mul_mem_right _ _ (residual_S_mem s S)
  obtain ⟨Q, hQ⟩ := U_pow_dvd_sub_cut s BT (S * G.1) (hcover G.1 G.2)
  have hd : S * G.1 - cut BT (S * G.1) ∈ residualIdeal s S := by
    rw [hQ]
    exact Ideal.mul_mem_right _ _ (residual_U_mem s S)
  have h := sub_mem hs hd
  simpa only [multipleMap_val, sub_sub_cancel] using h

end P64C7Truncation
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C7Truncation

-- Source unit P64C6Theta.lean
section UnitOfP64C6Theta
set_option Elab.async false

-- merged module P64C6Flow
section Merged_P64C6Flow
set_option Elab.async false

/-!
# The flow series along a bad curve, division-free (class 6, Lemma HD)

hb.md Theorem BE runs elem.md Lemma HD along a bad curve `C_z`. Here the flow series is built
over `B⟦t⟧` (`B = F[X]` in use) without the fraction field of `F[X, Y, Z]/(R)`: after the
substitution `V = s·φ`, `W = s²·t` (`s = R_Y(X, P_z, z)`) the equation of the curve becomes
`φ + g(φ, t) = 0` with `g` polynomial (`red_spec`), solved modulo `t^(m+1)` by iteration
(`iter`), with uniqueness (`eq_mod_of_residual`).

Orders at `x_i` and degrees in `X` are both handled by an abstract `Grading` (an `ℤ`-indexed
multiplicative family of additive subsets) and linear coefficient profiles `Prof`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Flow

open PowerSeries

/-- An `ℤ`-indexed multiplicative family of additive subsets of `B`. -/
structure Grading (B : Type*) [CommRing B] where
  mem : ℤ → B → Prop
  zero_mem : ∀ n, mem n 0
  add_mem : ∀ {n : ℤ} {x y : B}, mem n x → mem n y → mem n (x + y)
  neg_mem : ∀ {n : ℤ} {x : B}, mem n x → mem n (-x)
  mul_mem : ∀ {n m : ℤ} {x y : B}, mem n x → mem m y → mem (n + m) (x * y)
  one_mem : mem 0 1

variable {B : Type*} [CommRing B]

namespace Grading

variable (G : Grading B)

lemma congr_mem {n m : ℤ} {x : B} (h : n = m) (hx : G.mem n x) : G.mem m x := h ▸ hx

lemma sum_mem {ι : Type*} (s : Finset ι) {n : ℤ} (f : ι → B) (h : ∀ i ∈ s, G.mem n (f i)) :
    G.mem n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.zero_mem n
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact G.add_mem (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma pow_mem {n : ℤ} {x : B} (hx : G.mem n x) (k : ℕ) : G.mem (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using G.one_mem
  | succ k ih =>
      rw [pow_succ]
      exact G.congr_mem (by push_cast; ring) (G.mul_mem ih hx)

/-- The grading by divisibility by powers of `π`. -/
def ord (π : B) : Grading B where
  mem n x := π ^ n.toNat ∣ x
  zero_mem _ := dvd_zero _
  add_mem h h' := dvd_add h h'
  neg_mem h := (dvd_neg).mpr h
  mul_mem {n m x y} h h' := by
    refine dvd_trans ?_ (mul_dvd_mul h h')
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  one_mem := by simp



end Grading

/-- The grading by `X`-degree on `K[X]`: `mem n p` iff `p = 0` or `natDegree p ≤ n`. -/
def degGrading (K : Type*) [Field K] : Grading (Polynomial K) where
  mem n p := p = 0 ∨ (p.natDegree : ℤ) ≤ n
  zero_mem _ := Or.inl rfl
  add_mem {n x y} hx hy := by
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · simp at hxy
      · simpa using hy
    rcases hy with rfl | hy
    · simpa using hx
    have := Polynomial.natDegree_add_le x y
    omega
  neg_mem {n x} hx := by
    rcases hx with rfl | hx
    · simp
    · right; simpa using hx
  mul_mem {n m x y} hx hy := by
    rcases hx with rfl | hx
    · simp
    rcases hy with rfl | hy
    · simp
    right
    have := Polynomial.natDegree_mul_le (p := x) (q := y)
    push_cast
    omega
  one_mem := Or.inr (by simp)


/-- Linear coefficient profile: `coeff k g ∈ G (α + β·k)` for all `k`. -/
def Prof (G : Grading B) (α β : ℤ) (g : B⟦X⟧) : Prop := ∀ k : ℕ, G.mem (α + β * k) (coeff k g)

namespace Prof

variable {G : Grading B} {α α' β : ℤ} {g g' : B⟦X⟧}

lemma congr (h : α = α') (hg : Prof G α β g) : Prof G α' β g := h ▸ hg

lemma zero : Prof G α β 0 := fun k => by simpa using G.zero_mem _

lemma add (hg : Prof G α β g) (hg' : Prof G α β g') : Prof G α β (g + g') := fun k => by
  simpa using G.add_mem (hg k) (hg' k)

lemma neg (hg : Prof G α β g) : Prof G α β (-g) := fun k => by
  simpa using G.neg_mem (hg k)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → B⟦X⟧) (h : ∀ i ∈ s, Prof G α β (f i)) :
    Prof G α β (∑ i ∈ s, f i) := fun k => by
  rw [map_sum]
  exact G.sum_mem s _ fun i hi => h i hi k

lemma mul (hg : Prof G α β g) (hg' : Prof G α' β g') : Prof G (α + α') β (g * g') := fun k => by
  rw [coeff_mul]
  refine G.sum_mem _ _ fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  refine G.congr_mem ?_ (G.mul_mem (hg p.1) (hg' p.2))
  rw [← hp']
  push_cast
  ring

lemma pow (hg : Prof G α β g) (n : ℕ) : Prof G (n * α) β (g ^ n) := by
  induction n with
  | zero =>
      intro k
      rw [pow_zero, coeff_one]
      split_ifs with hk
      · subst hk; simpa using G.one_mem
      · exact G.zero_mem _
  | succ n ih =>
      rw [pow_succ]
      exact (ih.mul hg).congr (by push_cast; ring)

lemma C_mem {c : B} {γ : ℤ} (hc : G.mem γ c) : Prof G γ β (C c) := fun k => by
  rw [coeff_C]
  split_ifs with hk
  · subst hk; simpa using hc
  · exact G.zero_mem _

lemma X_mem : Prof G (-β) β (X : B⟦X⟧) := fun k => by
  rw [coeff_X]
  split_ifs with hk
  · subst hk; simpa using G.one_mem
  · exact G.zero_mem _

end Prof

/-! ### Bivariate evaluation -/

/-- `g(x, y)` for `g ∈ B[W][V]` (outer `V`, inner `W`). -/
noncomputable def Ev (x y : B⟦X⟧) : Polynomial (Polynomial B) →+* B⟦X⟧ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C y) x

lemma Ev_apply (x y : B⟦X⟧) (g : Polynomial (Polynomial B)) :
    Ev x y g = g.eval₂ (Polynomial.eval₂RingHom C y) x := rfl

lemma Ev_eq_sum (x y : B⟦X⟧) (g : Polynomial (Polynomial B)) (N : ℕ) (hN : g.natDegree < N) :
    Ev x y g = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range ((g.coeff a).natDegree + 1),
      C ((g.coeff a).coeff b) * y ^ b * x ^ a := by
  rw [Ev_apply, Polynomial.eval₂_eq_sum_range' _ hN]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]

lemma Ev_monomial (x y : B⟦X⟧) (a b : ℕ) (c : B) :
    Ev x y (Polynomial.monomial a (Polynomial.monomial b c)) = C c * y ^ b * x ^ a := by
  simp [Ev_apply, Polynomial.eval₂_monomial]

/-- Profiles through bivariate evaluation. -/
theorem prof_Ev {G : Grading B} {αx αy β γ : ℤ} {x y : B⟦X⟧} (hx : Prof G αx β x)
    (hy : Prof G αy β y) (g : Polynomial (Polynomial B))
    (hg : ∀ a b : ℕ, G.mem (γ - a * αx - b * αy) ((g.coeff a).coeff b)) :
    Prof G γ β (Ev x y g) := by
  rw [Ev_eq_sum x y g (g.natDegree + 1) (Nat.lt_succ_self _)]
  refine Prof.sum _ _ fun a _ => Prof.sum _ _ fun b _ => ?_
  exact (((Prof.C_mem (hg a b)).mul (hy.pow b)).mul (hx.pow a)).congr (by ring)

lemma constantCoeff_Ev (x y : B⟦X⟧) (g : Polynomial (Polynomial B)) (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) : constantCoeff (Ev x y g) = (g.coeff 0).coeff 0 := by
  rw [Ev_eq_sum x y g (g.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [map_mul, map_pow, hy, zero_pow hb]
    · intro h; simp at h
  · intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [map_mul, map_pow, hx, zero_pow ha]
  · intro h; simp at h

lemma constantCoeff_eval₂_C (q : Polynomial B) (y : B⟦X⟧) (hy : constantCoeff y = 0) :
    constantCoeff (q.eval₂ C y) = q.coeff 0 := by
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [map_mul, map_pow, hy, zero_pow hb]
  · intro h; simp at h

/-! ### Reduction `f(s·V, s²·W) = s²·(V + g(V, W))` -/

/-- Coefficients of the reduced polynomial. -/
noncomputable def redCoeff (f : Polynomial (Polynomial B)) (s : B) (a b : ℕ) : B :=
  if 2 ≤ a + 2 * b then (f.coeff a).coeff b * s ^ (a + 2 * b - 2) else 0

/-- The reduced polynomial `g` with `f(sV, s²W) = s²(V + g(V, W))`. -/
noncomputable def red (f : Polynomial (Polynomial B)) (s : B) : Polynomial (Polynomial B) :=
  ∑ a ∈ Finset.range (f.natDegree + 2), ∑ b ∈ Finset.range ((f.coeff a).natDegree + 1),
    Polynomial.monomial a (Polynomial.monomial b (redCoeff f s a b))

lemma coeff_red (f : Polynomial (Polynomial B)) (s : B) (a b : ℕ) :
    ((red f s).coeff a).coeff b = redCoeff f s a b := by
  classical
  simp only [red, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  simp only [apply_ite (fun p : Polynomial B => p.coeff b), Polynomial.coeff_monomial, Finsupp.single_apply,
    Polynomial.coeff_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with ha hb
  · rfl
  · have : (f.coeff a).coeff b = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [redCoeff, this]
  · have : f.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [redCoeff, this]

lemma red_coeff_zero_zero (f : Polynomial (Polynomial B)) (s : B) :
    ((red f s).coeff 0).coeff 0 = 0 := by
  simp [coeff_red, redCoeff]

lemma red_coeff_one_zero (f : Polynomial (Polynomial B)) (s : B) :
    ((red f s).coeff 1).coeff 0 = 0 := by
  simp [coeff_red, redCoeff]

theorem red_spec (f : Polynomial (Polynomial B)) (s : B) (h00 : (f.coeff 0).coeff 0 = 0)
    (h10 : (f.coeff 1).coeff 0 = s) (x y : B⟦X⟧) :
    Ev (C s * x) (C (s ^ 2) * y) f = C (s ^ 2) * (x + Ev x y (red f s)) := by
  classical
  rw [Ev_eq_sum _ _ f (f.natDegree + 2) (by omega)]
  have hred : Ev x y (red f s) = ∑ a ∈ Finset.range (f.natDegree + 2),
      ∑ b ∈ Finset.range ((f.coeff a).natDegree + 1), C (redCoeff f s a b) * y ^ b * x ^ a := by
    simp only [red, map_sum, Ev_monomial]
  rw [hred]
  have hterm : ∀ a b, C ((f.coeff a).coeff b) * (C (s ^ 2) * y) ^ b * (C s * x) ^ a =
      C (s ^ 2) * (C (redCoeff f s a b) * y ^ b * x ^ a) +
        (if a = 1 ∧ b = 0 then C (s ^ 2) * x else 0) := by
    intro a b
    by_cases h2 : 2 ≤ a + 2 * b
    · have hne : ¬ (a = 1 ∧ b = 0) := by omega
      rw [if_neg hne, add_zero, redCoeff, if_pos h2, mul_pow, mul_pow, ← map_pow, ← map_pow,
        ← pow_mul]
      have : s ^ (2 * b) * s ^ a = s ^ 2 * s ^ (a + 2 * b - 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc C ((f.coeff a).coeff b) * (C (s ^ (2 * b)) * y ^ b) * (C (s ^ a) * x ^ a)
          = C ((f.coeff a).coeff b * (s ^ (2 * b) * s ^ a)) * y ^ b * x ^ a := by
            simp only [map_mul]; ring
        _ = _ := by rw [this]; simp only [map_mul]; ring
    · rw [redCoeff, if_neg h2]
      rcases (by omega : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [h00]
      · simp only [h10, pow_two, map_mul, map_zero, mul_zero, zero_add, true_and, if_true,
          pow_zero, pow_one, mul_one]
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, add_comm]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; simp at h

/-! ### Contraction, iteration and uniqueness -/

/-- One step of the Taylor estimate: if `x ≡ x' (mod t^k)`, `k ≥ 1`, both without constant
term, and `g` has no `V`-linear term at `t⁰`, then `g(x, y) ≡ g(x', y) (mod t^(k+1))`. -/
theorem contract (g : Polynomial (Polynomial B)) (hg : ((g.coeff 1).coeff 0) = 0) (y : B⟦X⟧)
    (hy : constantCoeff y = 0) {k : ℕ} (hk : 1 ≤ k) {x x' : B⟦X⟧} (hx' : constantCoeff x' = 0)
    (hxx : (X : B⟦X⟧) ^ k ∣ x - x') : (X : B⟦X⟧) ^ (k + 1) ∣ Ev x y g - Ev x' y g := by
  set Gp : Polynomial B⟦X⟧ := g.map (Polynomial.eval₂RingHom C y) with hGp
  have hev : ∀ u, Ev u y g = Gp.eval u := fun u => by
    rw [Ev_apply, hGp, Polynomial.eval_map]
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion Gp x' (x - x')
  rw [hev, hev, show x = x' + (x - x') by ring, hc]
  have hd : (X : B⟦X⟧) ∣ Gp.derivative.eval x' := by
    rw [X_dvd_iff]
    have h1 : constantCoeff (Gp.derivative.eval x') =
        (Gp.derivative.map constantCoeff).eval (constantCoeff x') := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [h1, hx', ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_derivative]
    simp only [hGp, Polynomial.coeff_map, Polynomial.coe_eval₂RingHom]
    rw [map_mul, constantCoeff_eval₂_C _ _ hy, hg, zero_mul]
  obtain ⟨d, hd⟩ := hd
  obtain ⟨e, he⟩ := hxx
  refine ⟨d * e + c * e ^ 2 * X ^ (k - 1), ?_⟩
  rw [hd, he]
  have : (X : B⟦X⟧) ^ (2 * k) = X ^ (k + 1) * X ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  calc Gp.eval x' + X * d * (X ^ k * e) + c * (X ^ k * e) ^ 2 - Gp.eval x'
      = X ^ (k + 1) * (d * e) + c * e ^ 2 * X ^ (2 * k) := by ring
    _ = _ := by rw [this]; ring

/-- The iterates `φ₀ = 0`, `φ_{m+1} = -g(φ_m, t)`. -/
noncomputable def iter (g : Polynomial (Polynomial B)) : ℕ → B⟦X⟧
  | 0 => 0
  | m + 1 => -Ev (iter g m) X g

variable (g : Polynomial (Polynomial B)) (h00 : (g.coeff 0).coeff 0 = 0)
  (h10 : (g.coeff 1).coeff 0 = 0)
include h00

lemma constantCoeff_iter (m : ℕ) : constantCoeff (iter g m) = 0 := by
  cases m with
  | zero => simp [iter]
  | succ m =>
      rw [iter, map_neg, constantCoeff_Ev (iter g m) X g (constantCoeff_iter m) (by simp), h00, neg_zero]

include h10

lemma iter_succ_sub (m : ℕ) : (X : B⟦X⟧) ^ (m + 1) ∣ iter g (m + 1) - iter g m := by
  induction m with
  | zero =>
      rw [zero_add, pow_one, X_dvd_iff, iter, iter, sub_zero, map_neg,
        constantCoeff_Ev (iter g 0) X g (by simp [iter]) (by simp), h00, neg_zero]
  | succ m ih =>
      have := contract g h10 X (by simp) (by omega) (constantCoeff_iter g h00 m) ih
      rw [show iter g (m + 1 + 1) - iter g (m + 1) =
        -(Ev (iter g (m + 1)) X g - Ev (iter g m) X g) by simp only [iter]; ring]
      exact (dvd_neg).mpr this

/-- The iterate solves `φ + g(φ, t) ≡ 0 (mod t^(m+1))`. -/
lemma iter_residual (m : ℕ) : (X : B⟦X⟧) ^ (m + 1) ∣ iter g m + Ev (iter g m) X g := by
  have := iter_succ_sub g h00 h10 m
  rw [show iter g m + Ev (iter g m) X g = -(iter g (m + 1) - iter g m) by simp only [iter]; ring]
  exact (dvd_neg).mpr this

omit h00 in
/-- **Uniqueness**: two solutions of `φ + g(φ, t) ≡ 0 (mod t^(m+1))` without constant term agree
modulo `t^(m+1)`. -/
theorem eq_mod_of_residual (m : ℕ) {x x' : B⟦X⟧} (hx : constantCoeff x = 0)
    (hx' : constantCoeff x' = 0) (hr : (X : B⟦X⟧) ^ (m + 1) ∣ x + Ev x X g)
    (hr' : (X : B⟦X⟧) ^ (m + 1) ∣ x' + Ev x' X g) : (X : B⟦X⟧) ^ (m + 1) ∣ x - x' := by
  have key : ∀ k, 1 ≤ k → k ≤ m + 1 → (X : B⟦X⟧) ^ k ∣ x - x' := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [zero_add, pow_one, X_dvd_iff, map_sub, hx, hx', sub_zero]
        have hc := contract g h10 X (by simp) hk hx' (ih hk (by omega))
        have h1 : (X : B⟦X⟧) ^ (k + 1) ∣ x + Ev x X g :=
          dvd_trans (pow_dvd_pow _ hkm) hr
        have h2 : (X : B⟦X⟧) ^ (k + 1) ∣ x' + Ev x' X g :=
          dvd_trans (pow_dvd_pow _ hkm) hr'
        have := dvd_sub (dvd_sub h1 h2) hc
        rwa [show x + Ev x X g - (x' + Ev x' X g) - (Ev x X g - Ev x' X g) = x - x' by ring]
          at this
  exact key (m + 1) (by omega) le_rfl

omit h00 h10 in
/-- Profiles of the iterates. -/
theorem prof_iter {G : Grading B} {α β : ℤ}
    (hg : ∀ a b : ℕ, G.mem (α - a * α + b * β) ((g.coeff a).coeff b)) (m : ℕ) :
    Prof G α β (iter g m) := by
  induction m with
  | zero => exact Prof.zero
  | succ m ih =>
      refine (prof_Ev ih Prof.X_mem g fun a b => ?_).neg
      exact G.congr_mem (by ring) (hg a b)

end P64C6Flow
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Flow

-- merged module P64C6Theta
section Merged_P64C6Theta
set_option Elab.async false

/-!
# Finite flow evaluation and its coefficient profiles

The same calculation controls degree in `F[X]` and divisibility by powers of
`X - xᵢ`. No inversion of the derivative `s` is used.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Theta

open PowerSeries P64C6Flow

variable {B : Type*} [CommRing B]

noncomputable def flow (f : Polynomial (Polynomial B)) (s : B) (m : ℕ) : B⟦X⟧ :=
  C s * iter (red f s) m

noncomputable def parameter (s : B) : B⟦X⟧ := C (s ^ 2) * X

/-- Evaluate a polynomial in the displacement coordinates along the finite flow. -/
noncomputable def jet (f : Polynomial (Polynomial B)) (s : B) (m : ℕ) :
    Polynomial (Polynomial B) →+* B⟦X⟧ := Ev (flow f s m) (parameter s)

lemma constantCoeff_flow (f : Polynomial (Polynomial B)) (s : B) (m : ℕ) :
    constantCoeff (flow f s m) = 0 := by
  simp [flow, constantCoeff_iter _ (red_coeff_zero_zero f s)]

lemma constantCoeff_parameter (s : B) : constantCoeff (parameter s) = 0 := by
  simp [parameter]

lemma constantCoeff_jet (f H : Polynomial (Polynomial B)) (s : B) (m : ℕ) :
    constantCoeff (jet f s m H) = (H.coeff 0).coeff 0 :=
  constantCoeff_Ev _ _ H (constantCoeff_flow f s m) (constantCoeff_parameter s)

/-- The defining equation vanishes to the requested truncation order. -/
theorem X_pow_dvd_jet_self (f : Polynomial (Polynomial B)) (s : B) (m : ℕ)
    (h00 : (f.coeff 0).coeff 0 = 0) (h10 : (f.coeff 1).coeff 0 = s) :
    (X : B⟦X⟧) ^ (m + 1) ∣ jet f s m f := by
  change X ^ (m + 1) ∣ Ev (C s * iter (red f s) m) (C (s ^ 2) * X) f
  rw [red_spec f s h00 h10]
  exact dvd_mul_of_dvd_right
    (iter_residual _ (red_coeff_zero_zero f s) (red_coeff_one_zero f s) m) _


/-- The normalization `f(sV,s²W)/s²` preserves the required linear profile. -/
lemma red_profile {G : Grading B} {u v : ℤ} {f : Polynomial (Polynomial B)} {s : B}
    (hs : G.mem v s)
    (hf : ∀ a b : ℕ, G.mem (u + v - a * u) ((f.coeff a).coeff b)) (a b : ℕ) :
    G.mem ((u - v) - a * (u - v) + b * (2 * v)) (((red f s).coeff a).coeff b) := by
  rw [coeff_red, redCoeff]
  split_ifs with h
  · refine G.congr_mem ?_ (G.mul_mem (hf a b) (G.pow_mem hs (a + 2 * b - 2)))
    rw [Nat.cast_sub h]
    push_cast
    ring
  · exact G.zero_mem _

lemma prof_flow {G : Grading B} {u v : ℤ} {f : Polynomial (Polynomial B)} {s : B}
    (hs : G.mem v s)
    (hf : ∀ a b : ℕ, G.mem (u + v - a * u) ((f.coeff a).coeff b)) (m : ℕ) :
    Prof G u (2 * v) (flow f s m) := by
  exact ((Prof.C_mem hs).mul (prof_iter (red f s) (red_profile hs hf) m)).congr (by ring)

lemma prof_parameter {G : Grading B} {v : ℤ} {s : B} (hs : G.mem v s) :
    Prof G 0 (2 * v) (parameter s) := by
  exact ((Prof.C_mem (G.pow_mem hs 2)).mul Prof.X_mem).congr (by ring)

/-- Degree and order bounds for every coefficient of the finite flow evaluation. -/
theorem prof_jet {G : Grading B} {u v W : ℤ} {f H : Polynomial (Polynomial B)} {s : B}
    (hs : G.mem v s)
    (hf : ∀ a b : ℕ, G.mem (u + v - a * u) ((f.coeff a).coeff b))
    (hH : ∀ a b : ℕ, G.mem (W - a * u) ((H.coeff a).coeff b)) (m : ℕ) :
    Prof G W (2 * v) (jet f s m H) := by
  refine prof_Ev (prof_flow hs hf m) (prof_parameter hs) H fun a b => ?_
  simpa using hH a b

end P64C6Theta
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Theta
end UnitOfP64C6Theta
