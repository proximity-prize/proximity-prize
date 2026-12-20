import ProximityPrize.SubmissionLower.Anchor25QLocal

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Index-2 Scalar Dichotomy (`thm:index2`) for KoalaBear 70.14 Bits (`Anchor25QIndex2.lean`)

Formalizes Theorem `thm:index2` (local order + marked-root pole order + global dichotomy)
for any primitive moving equation `θ` with `(r, h) = (2, 1)`:
- `index2A θ`: coefficient of `E` (`X 2`), `(Z, E)`-free of `Y`-degree `≤ d - 1`
- `index2C θ`: coefficient of `Z^2` (`X 1 ^ 2`), `(Z, E)`-free of `Y`-degree `≤ d - 2`
- `index2F i θ := hasseY i (index2A θ) + hasseY (i - 1) (index2C θ)` (`i ∈ {1, 2}`)
- `psiIndex2 v i := max (v - i - 1) (min 2 (v - i))`

Proves over any field `F`:
1. Ordinary-node local vanishing: `t^(psiIndex2 v i) ∣ forward2Gen (X - α) (C w) (index2F i θ)`
   and `t^(v - 1) ∣ forward2Gen (X - α) (C w) (index2A θ)`.
2. Unmatched vanishing when `index2F i θ = 0`, `d ≤ i + 3`, `i + 2 ≤ v`, and `((i + 2).choose i : L) ≠ 0`:
   `(X - α) ∣ evalAt2 (index2A θ) z S` for EVERY `(z, S)` (even unmatched shifts!).
3. Marked-root pole vanishing: `t^(ν - e) ∣ forward2Gen ((X - α)^e) lift (index2A θ)` and
   `t^(ν - (i + 1) * e) ∣ forward2Gen ((X - α)^e) lift (index2F i θ)`.
-/

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL MarkResidues)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul
  coeffAt2 evalSeedAt evalAt2)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient LocalJet localShear localCenter)
open Koala7000.Plucker (jetMon3 forward2Gen singleLift)
open scoped Polynomial BigOperators

/-- Local order function `ψ(v - i) = max(0, v - i - 1, min(2, v - i))` in `ℕ`. -/
def psiIndex2 (v i : ℕ) : ℕ :=
  max (v - i - 1) (min 2 (v - i))

/-! ### 1. Local Jet Algebra (`LocalJet F`) for Theorem `thm:index2`(a) -/

section LocalAlg

variable {F : Type} [Field F]

/-- Extract the `(Z^b * E^c)` slice of `P : LocalJet F` as a `(Z, E)`-free element of `LocalJet F`. -/
def sliceLocal (b c : ℕ) (P : LocalJet F) : LocalJet F :=
  ∑ m ∈ P.support.filter (fun m => m 1 = b ∧ m 2 = c),
    MvPolynomial.monomial (jetMon3 (m 0) 0 0) (P.coeff m)

/-- `q`-Hasse derivative `∂_q^{[k]}` on `LocalJet F` (acting on `X 0`). -/
def hasseQ (k : ℕ) (Q : LocalJet F) : LocalJet F :=
  ∑ m ∈ Q.support.filter (fun m => k ≤ m 0),
    MvPolynomial.monomial (jetMon3 (m 0 - k) (m 1) (m 2))
      (Polynomial.C (((m 0).choose k : ℕ) : F) * Q.coeff m)

def localIndex2A (P : LocalJet F) : LocalJet F := sliceLocal 0 1 P
def localIndex2C (P : LocalJet F) : LocalJet F := sliceLocal 2 0 P
def localIndex2F (i : ℕ) (P : LocalJet F) : LocalJet F :=
  hasseQ i (localIndex2A P) + hasseQ (i - 1) (localIndex2C P)

private lemma jetMon3_0 (a b c : ℕ) : jetMon3 a b c 0 = a := rfl
private lemma jetMon3_1 (a b c : ℕ) : jetMon3 a b c 1 = b := rfl
private lemma jetMon3_2 (a b c : ℕ) : jetMon3 a b c 2 = c := rfl

private lemma jetMon3_eq_iff (a1 b1 c1 a2 b2 c2 : ℕ) :
    jetMon3 a1 b1 c1 = jetMon3 a2 b2 c2 ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  constructor
  · intro h
    exact ⟨by simpa [jetMon3] using congrArg (fun f => f 0) h,
           by simpa [jetMon3] using congrArg (fun f => f 1) h,
           by simpa [jetMon3] using congrArg (fun f => f 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma jetMon3_eta (m : Fin 3 →₀ ℕ) : jetMon3 (m 0) (m 1) (m 2) = m := by
  ext j; fin_cases j <;> simp [jetMon3]

lemma coeff_sliceLocal (b c : ℕ) (P : LocalJet F) (e : Fin 3 →₀ ℕ) :
    (sliceLocal b c P).coeff e =
      if e 1 = 0 ∧ e 2 = 0 then P.coeff (jetMon3 (e 0) b c) else 0 := by
  classical
  unfold sliceLocal
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e 1 = 0 ∧ e 2 = 0
  · rw [if_pos he]
    set m0 : Fin 3 →₀ ℕ := jetMon3 (e 0) b c
    have hm0_eq : jetMon3 (m0 0) 0 0 = e := by
      ext j; fin_cases j
      · simp [m0, jetMon3]
      · simp [jetMon3, he.1]
      · simp [jetMon3, he.2]
    by_cases hmem : m0 ∈ P.support.filter (fun m => m 1 = b ∧ m 2 = c)
    · rw [Finset.sum_eq_single m0]
      · rw [if_pos hm0_eq]
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        rw [if_neg]
        intro heq
        apply hne
        have h0 : m 0 = e 0 := by simpa [jetMon3] using congrArg (fun f => f 0) heq
        ext j; fin_cases j
        · simp [m0, jetMon3, h0]
        · simp [m0, jetMon3, hm.2.1]
        · simp [m0, jetMon3, hm.2.2]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hnz
        exact hmem (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hnz, by simp [m0, jetMon3_1, jetMon3_2]⟩)
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        rw [if_neg]
        intro heq
        have h0 : m 0 = e 0 := by simpa [jetMon3_0] using congrArg (fun f => f 0) heq
        have hmeq : m = m0 := by
          ext j; fin_cases j
          · simp [m0, jetMon3_0, h0]
          · simp [m0, jetMon3_1, hm'.2.1]
          · simp [m0, jetMon3_2, hm'.2.2]
        exact hmem (hmeq ▸ hm)
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro heq
    apply he
    exact ⟨by simpa [jetMon3] using (congrArg (fun f => f 1) heq).symm,
           by simpa [jetMon3] using (congrArg (fun f => f 2) heq).symm⟩

lemma sliceLocal_ZE_free (b c : ℕ) (P : LocalJet F) {m : Fin 3 →₀ ℕ}
    (hm : m ∈ (sliceLocal b c P).support) : m 1 = 0 ∧ m 2 = 0 := by
  rw [MvPolynomial.mem_support_iff, coeff_sliceLocal] at hm
  by_contra hnot
  exact hm (if_neg hnot)

lemma coeff_hasseQ (k : ℕ) (Q : LocalJet F) (e : Fin 3 →₀ ℕ) :
    (hasseQ k Q).coeff e =
      Polynomial.C (((e 0 + k).choose k : ℕ) : F) * Q.coeff (jetMon3 (e 0 + k) (e 1) (e 2)) := by
  classical
  unfold hasseQ
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  set m0 : Fin 3 →₀ ℕ := jetMon3 (e 0 + k) (e 1) (e 2)
  have hm0_eq : jetMon3 (m0 0 - k) (m0 1) (m0 2) = e := by
    ext j; fin_cases j <;> simp [m0, jetMon3]
  by_cases hmem : m0 ∈ Q.support.filter (fun m => k ≤ m 0)
  · rw [Finset.sum_eq_single m0]
    · rw [if_pos hm0_eq]; simp [m0, jetMon3]
    · intro m hm hne
      rw [Finset.mem_filter] at hm
      rw [if_neg]
      intro heq
      apply hne
      have h0 : m 0 - k = e 0 := by simpa [jetMon3] using congrArg (fun f => f 0) heq
      have h1 : m 1 = e 1 := by simpa [jetMon3] using congrArg (fun f => f 1) heq
      have h2 : m 2 = e 2 := by simpa [jetMon3] using congrArg (fun f => f 2) heq
      ext j; fin_cases j
      · simp [m0, jetMon3]; omega
      · simp [m0, jetMon3, h1]
      · simp [m0, jetMon3, h2]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, not_and, not_not] at hmem
      have h0 : Q.coeff m0 = 0 := by
        by_contra hnz
        exact hmem hnz (by simp [m0, jetMon3])
      rw [h0, mul_zero]
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      rw [if_neg]
      intro heq
      have h0 : m 0 - k = e 0 := by simpa [jetMon3_0] using congrArg (fun f => f 0) heq
      have h1 : m 1 = e 1 := by simpa [jetMon3_1] using congrArg (fun f => f 1) heq
      have h2 : m 2 = e 2 := by simpa [jetMon3_2] using congrArg (fun f => f 2) heq
      have hmeq : m = m0 := by
        ext j; fin_cases j
        · simp [m0, jetMon3_0]; have := hm'.2; omega
        · simp [m0, jetMon3_1, h1]
        · simp [m0, jetMon3_2, h2]
      exact hmem (hmeq ▸ hm)

lemma hasseQ_add (k : ℕ) (P Q : LocalJet F) : hasseQ k (P + Q) = hasseQ k P + hasseQ k Q := by
  apply MvPolynomial.ext; intro e
  rw [MvPolynomial.coeff_add, coeff_hasseQ, coeff_hasseQ, coeff_hasseQ, MvPolynomial.coeff_add, mul_add]

lemma hasseQ_C_mul (k : ℕ) (p : Polynomial F) (Q : LocalJet F) :
    hasseQ k (MvPolynomial.C p * Q) = MvPolynomial.C p * hasseQ k Q := by
  apply MvPolynomial.ext; intro e
  rw [MvPolynomial.coeff_C_mul, coeff_hasseQ, coeff_hasseQ, MvPolynomial.coeff_C_mul]
  ring

lemma hasseQ_ZE_free (k : ℕ) {Q : LocalJet F} (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
    ∀ m ∈ (hasseQ k Q).support, m 1 = 0 ∧ m 2 = 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_hasseQ] at hm
  have hnz := right_ne_zero_of_mul hm
  have hmem := hQ _ (MvPolynomial.mem_support_iff.mpr hnz)
  simpa [jetMon3] using hmem

lemma decomp_index2 {P : LocalJet F}
    (hP : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1) :
    P = sliceLocal 0 0 P + sliceLocal 1 0 P * MvPolynomial.X 1 +
      sliceLocal 2 0 P * MvPolynomial.X 1 ^ 2 + sliceLocal 0 1 P * MvPolynomial.X 2 := by
  apply MvPolynomial.ext; intro e
  have hmul1 (Q : LocalJet F) (u : Fin 3 →₀ ℕ) : (Q * MvPolynomial.X 1).coeff u =
      if 1 ≤ u 1 then Q.coeff (jetMon3 (u 0) (u 1 - 1) (u 2)) else 0 := by
    rw [MvPolynomial.coeff_mul_X']
    split_ifs with h1 h2 h2
    · congr 1; ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
    · exfalso; rw [Finsupp.mem_support_iff] at h1; omega
    · exfalso; rw [Finsupp.mem_support_iff] at h1; omega
    · rfl
  have hmul2 (Q : LocalJet F) (u : Fin 3 →₀ ℕ) : (Q * MvPolynomial.X 1 ^ 2).coeff u =
      if 2 ≤ u 1 then Q.coeff (jetMon3 (u 0) (u 1 - 2) (u 2)) else 0 := by
    rw [pow_two, ← mul_assoc, hmul1]
    by_cases h2 : 2 ≤ u 1
    · rw [if_pos (by omega), if_pos h2, hmul1]
      simp only [jetMon3_0, jetMon3_1, jetMon3_2]
      rw [if_pos (by omega)]
      rfl
    · rw [if_neg h2]
      split_ifs with h1
      · rw [hmul1]; simp only [jetMon3_1]; rw [if_neg (by omega)]
      · rfl
  have hmulE (Q : LocalJet F) (u : Fin 3 →₀ ℕ) : (Q * MvPolynomial.X 2).coeff u =
      if 1 ≤ u 2 then Q.coeff (jetMon3 (u 0) (u 1) (u 2 - 1)) else 0 := by
    rw [MvPolynomial.coeff_mul_X']
    split_ifs with h1 h2 h2
    · congr 1; ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
    · exfalso; rw [Finsupp.mem_support_iff] at h1; omega
    · exfalso; rw [Finsupp.mem_support_iff] at h1; omega
    · rfl
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
    hmul1, hmul2, hmulE]
  by_cases hmem : e ∈ P.support
  · obtain ⟨hr, hh⟩ := hP e hmem
    have hcases : (e 1 = 0 ∧ e 2 = 0) ∨ (e 1 = 1 ∧ e 2 = 0) ∨ (e 1 = 2 ∧ e 2 = 0) ∨ (e 1 = 0 ∧ e 2 = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 0 0 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2]]
    · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 1 0 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2]]
    · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 2 0 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2]]
    · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 0 1 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2]]
  · have he0 : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [he0]
    by_cases hc : (e 1 = 0 ∧ e 2 = 0) ∨ (e 1 = 1 ∧ e 2 = 0) ∨ (e 1 = 2 ∧ e 2 = 0) ∨ (e 1 = 0 ∧ e 2 = 1)
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 0 0 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2], he0]
      · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 1 0 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2], he0]
      · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 2 0 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2], he0]
      · simp [coeff_sliceLocal, h1, h2, jetMon3_0, jetMon3_1, jetMon3_2, show jetMon3 (e 0) 0 1 = e by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2], he0]
    · simp only [coeff_sliceLocal, jetMon3_0, jetMon3_1, jetMon3_2]
      have h00 : ¬ (e 1 = 0 ∧ e 2 = 0) := fun h => hc (Or.inl h)
      have h10 : ¬ (e 1 = 1 ∧ e 2 = 0) := fun h => hc (Or.inr (Or.inl h))
      have h20 : ¬ (e 1 = 2 ∧ e 2 = 0) := fun h => hc (Or.inr (Or.inr (Or.inl h)))
      have h01 : ¬ (e 1 = 0 ∧ e 2 = 1) := fun h => hc (Or.inr (Or.inr (Or.inr h)))
      rw [if_neg h00, zero_add]
      have t1 : (if 1 ≤ e 1 then if e 1 - 1 = 0 ∧ e 2 = 0 then P.coeff (jetMon3 (e 0) 1 0) else 0 else 0) = 0 := by
        split_ifs <;> [exfalso; rfl; rfl]; exact h10 ⟨by omega, by omega⟩
      have t2 : (if 2 ≤ e 1 then if e 1 - 2 = 0 ∧ e 2 = 0 then P.coeff (jetMon3 (e 0) 2 0) else 0 else 0) = 0 := by
        split_ifs <;> [exfalso; rfl; rfl]; exact h20 ⟨by omega, by omega⟩
      have t3 : (if 1 ≤ e 2 then if e 1 = 0 ∧ e 2 - 1 = 0 then P.coeff (jetMon3 (e 0) 0 1) else 0 else 0) = 0 := by
        split_ifs <;> [exfalso; rfl; rfl]; exact h01 ⟨by omega, by omega⟩
      rw [t1, t2, t3, add_zero, add_zero]

/-- Expand a `(Z, E)`-free `Q : LocalJet F` as `∑ l ∈ ..., C (Q.coeff (jetMon3 l 0 0)) * X 0 ^ l`. -/
lemma ZE_free_eq_sum {Q : LocalJet F} (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
    Q = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * MvPolynomial.X 0 ^ (m 0) := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨h1, h2⟩ := hQ m hm
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [h1, h2]

/-- Evaluate `Q : LocalJet F` (`(Z, E)`-free) at `q ↦ C t * X 1` (i.e., `Q(t, t * V)`). -/
def evalT_V : LocalJet F →ₐ[Polynomial F] LocalJet F :=
  MvPolynomial.aeval ![MvPolynomial.C Polynomial.X * MvPolynomial.X 1, MvPolynomial.X 1, MvPolynomial.X 2]

lemma coeff_evalT_V_of_ZE_free {Q : LocalJet F} (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0)
    (e : Fin 3 →₀ ℕ) :
    (evalT_V Q).coeff e =
      if e 0 = 0 ∧ e 2 = 0 then Polynomial.X ^ (e 1) * Q.coeff (jetMon3 (e 1) 0 0) else 0 := by
  conv_lhs => rw [ZE_free_eq_sum hQ]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm (m : Fin 3 →₀ ℕ) (hm : m ∈ Q.support) :
      (evalT_V (MvPolynomial.C (Q.coeff m) * MvPolynomial.X 0 ^ m 0)).coeff e =
      if e = jetMon3 0 (m 0) 0 then Polynomial.X ^ m 0 * Q.coeff m else 0 := by
    rw [map_mul, map_pow, evalT_V, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    simp only [Matrix.cons_val_zero, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [show MvPolynomial.C (Q.coeff m * Polynomial.X ^ m 0) * MvPolynomial.X 1 ^ m 0 =
        MvPolynomial.monomial (jetMon3 0 (m 0) 0) (Polynomial.X ^ m 0 * Q.coeff m) by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [jetMon3, mul_comm]]
    rw [MvPolynomial.coeff_monomial]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases he : e 0 = 0 ∧ e 2 = 0
  · rw [if_pos he]
    set m0 : Fin 3 →₀ ℕ := jetMon3 (e 1) 0 0
    have hm0_eq : e = jetMon3 0 (m0 0) 0 := by
      ext j; fin_cases j <;> simp [m0, jetMon3, he.1, he.2]
    by_cases hmem : m0 ∈ Q.support
    · rw [Finset.sum_eq_single m0]
      · rw [if_pos hm0_eq]; simp [m0, jetMon3]
      · intro m hm hne
        rw [if_neg]; intro heq; apply hne
        obtain ⟨h1, h2⟩ := hQ m hm
        have h0 : m 0 = e 1 := by simpa [jetMon3] using (congrArg (fun f => f 1) heq).symm
        ext j; fin_cases j <;> simp [m0, jetMon3, h0, h1, h2]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
      · intro m hm
        rw [if_neg]; intro heq
        obtain ⟨h1, h2⟩ := hQ m hm
        have h0 : m 0 = e 1 := by simpa [jetMon3] using (congrArg (fun f => f 1) heq).symm
        have hmeq : m = m0 := by ext j; fin_cases j <;> simp [m0, jetMon3, h0, h1, h2]
        exact hmem (hmeq ▸ hm)
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro heq; apply he
    exact ⟨by simpa [jetMon3] using congrArg (fun f => f 0) heq,
           by simpa [jetMon3] using congrArg (fun f => f 2) heq⟩

/-- Divisibility `C (X^v) ∣ H` in `LocalJet F` is equivalent to coefficient vanishing for `a < v`. -/
lemma C_X_pow_dvd_iff_coeff (v : ℕ) (H : LocalJet F) :
    (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ H ↔
      ∀ m a, a < v → (H.coeff m).coeff a = 0 := by
  constructor
  · rintro ⟨G, rfl⟩ m a ha
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    exact if_neg (by omega)
  · intro h
    have hdvd : ∀ m, Polynomial.X ^ v ∣ H.coeff m := fun m => Polynomial.X_pow_dvd_iff.mpr (h m)
    refine ⟨∑ m ∈ H.support, MvPolynomial.monomial m (hdvd m).choose, ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ H.support
    · rw [Finset.sum_eq_single m]
      · rw [if_pos rfl]; exact (hdvd m).choose_spec
      · intro m' _ hne; exact if_neg hne
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero (fun m' hm' => by rw [if_neg]; rintro rfl; exact hm hm'),
        mul_zero, MvPolynomial.notMem_support_iff.mp hm]

/-- If `Q : LocalJet F` is `(Z, E)`-free with `(t, q)`-order `≥ k`, then `C (X^k) ∣ localShear F Q`. -/
lemma C_X_pow_dvd_localShear_of_ord {Q : LocalJet F} (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0)
    {k : ℕ} (hord : ∀ s l, s + l < k → (Q.coeff (jetMon3 l 0 0)).coeff s = 0) :
    (MvPolynomial.C (Polynomial.X ^ k) : LocalJet F) ∣ localShear F Q := by
  rw [ZE_free_eq_sum hQ, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  obtain ⟨h1, h2⟩ := hQ m hm
  have hmeq : m = jetMon3 (m 0) 0 0 := by ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, h1, h2]
  conv_rhs => rw [map_mul, map_pow]
  have hC : localShear F (MvPolynomial.C (Q.coeff m)) = MvPolynomial.C (Q.coeff m) := by simp [localShear]
  have hX0 : localShear F (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 + MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0 := by
    simp [localShear]
  rw [hC, hX0]
  have hfac : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 2 +
      MvPolynomial.C (Polynomial.X ^ 3) * MvPolynomial.X 0 : LocalJet F) =
      MvPolynomial.C Polynomial.X * (MvPolynomial.X 1 - MvPolynomial.C Polynomial.X * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0) := by
    simp only [map_pow]; ring
  rw [hfac, mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
  refine dvd_mul_of_dvd_left ?_ _
  have hdvd_p : Polynomial.X ^ k ∣ Q.coeff m * Polynomial.X ^ m 0 := by
    rw [Polynomial.X_pow_dvd_iff]; intro a ha
    rw [mul_comm, Polynomial.coeff_X_pow_mul']
    split_ifs with hge
    · rw [hmeq]; exact hord (a - m 0) (m 0) (by omega)
    · rfl
  exact map_dvd MvPolynomial.C hdvd_p

/-- **Theorem `thm:index2`(a), Part 1 (Substitution `Z ↦ V + tE - t^2 R`):**
Forces `ord_{(t, q)} C ≥ v - 2` and `ord_{(t, q)} A ≥ v - 1`. -/
lemma local_ord_AC_of_shear {P : LocalJet F}
    (hP : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    {v : ℕ} (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P) :
    (∀ s l, s + l + 2 < v → ((localIndex2C P).coeff (jetMon3 l 0 0)).coeff s = 0) ∧
    (∀ s l, s + l + 1 < v → ((localIndex2A P).coeff (jetMon3 l 0 0)).coeff s = 0) := by
  set B := sliceLocal 0 0 P
  set D := sliceLocal 1 0 P
  set C := localIndex2C P
  set A := localIndex2A P
  have hB0 : ∀ m ∈ B.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 0 P hm
  have hD0 : ∀ m ∈ D.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 1 0 P hm
  have hC0 : ∀ m ∈ C.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 2 0 P hm
  have hA0 : ∀ m ∈ A.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 1 P hm
  -- Substitution `φ : R ↦ R, Z ↦ V + t*E - t^2*R, E ↦ E` (`Polynomial F`-algebra hom!)
  let φ : LocalJet F →ₐ[Polynomial F] LocalJet F :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0,
        MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 -
          MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0,
        MvPolynomial.X 2]
  have hφ_comp_ZE : ∀ {Q : LocalJet F}, (∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) →
      φ (localShear F Q) = evalT_V Q := by
    intro Q hQ
    rw [ZE_free_eq_sum hQ, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    have h1 : φ (localShear F (MvPolynomial.C (Q.coeff m))) = MvPolynomial.C (Q.coeff m) := by simp [localShear, φ]
    have h2 : evalT_V (MvPolynomial.C (Q.coeff m)) = MvPolynomial.C (Q.coeff m) := by simp [evalT_V]
    have h3 : φ (localShear F (MvPolynomial.X 0)) = evalT_V (MvPolynomial.X 0) := by
      simp [localShear, evalT_V, φ, pow_two, pow_succ]
      ring
    rw [h1, h2, h3]
  have hφ_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ φ (localShear F P) := by
    have := map_dvd φ hv; simpa using this
  have hφ_exp : φ (localShear F P) =
      (evalT_V B + evalT_V D * MvPolynomial.X 1 + evalT_V C * MvPolynomial.X 1 ^ 2) +
      (evalT_V A + MvPolynomial.C Polynomial.X * (2 * evalT_V C * MvPolynomial.X 1 + evalT_V D)) * MvPolynomial.X 2 +
      (- MvPolynomial.C (Polynomial.X ^ 2) * (2 * evalT_V C * MvPolynomial.X 1 + evalT_V D)) * MvPolynomial.X 0 +
      (MvPolynomial.C (Polynomial.X ^ 2) * evalT_V C) * MvPolynomial.X 2 ^ 2 +
      (- 2 * MvPolynomial.C (Polynomial.X ^ 3) * evalT_V C) * (MvPolynomial.X 0 * MvPolynomial.X 2) +
      (MvPolynomial.C (Polynomial.X ^ 4) * evalT_V C) * MvPolynomial.X 0 ^ 2 := by
    conv_lhs => rw [decomp_index2 hP]
    change φ (localShear F (B + D * MvPolynomial.X 1 + C * MvPolynomial.X 1 ^ 2 + A * MvPolynomial.X 2)) = _
    simp only [map_add, map_mul, map_pow, hφ_comp_ZE hB0, hφ_comp_ZE hD0, hφ_comp_ZE hC0, hφ_comp_ZE hA0]
    have hx1 : φ (localShear F (MvPolynomial.X 1)) =
        MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 -
          MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0 := by
      simp [localShear, φ]
    have hx2 : φ (localShear F (MvPolynomial.X 2)) = MvPolynomial.X 2 := by
      simp [localShear, φ]
    rw [hx1, hx2]
    simp only [map_pow]
    ring
  -- Helper: any polynomial `Q` supported only on `m 0 = 0 ∧ m 2 = 0` multiplied by `X 0^a * X 2^c`
  -- only touches `(m 0 = a, m 2 = c)`!
  have hcoeff_Vonly (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 0 = 0 ∧ m 2 = 0)
      (a c l : ℕ) (a' c' : ℕ) :
      (Q * (MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ c)).coeff (jetMon3 a' l c') =
        if a' = a ∧ c' = c then Q.coeff (jetMon3 0 l 0) else 0 := by
    have hmul : MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ c =
        (MvPolynomial.monomial (jetMon3 a 0 c) (1 : Polynomial F) : LocalJet F) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [jetMon3_0, jetMon3_1, jetMon3_2]
    rw [hmul, MvPolynomial.coeff_mul_monomial']
    by_cases heq : a' = a ∧ c' = c
    · rw [if_pos heq, if_pos (by intro j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, heq.1, heq.2])]
      have hsub : jetMon3 a' l c' - jetMon3 a 0 c = jetMon3 0 l 0 := by
        ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply, heq.1, heq.2]
      rw [hsub, mul_one]
    · rw [if_neg heq]
      split_ifs with hle
      · have h0 : a ≤ a' := by simpa [jetMon3_0] using hle 0
        have h2 : c ≤ c' := by simpa [jetMon3_2] using hle 2
        have hsub : jetMon3 a' l c' - jetMon3 a 0 c = jetMon3 (a' - a) l (c' - c) := by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
        rw [hsub, mul_one]
        by_contra hnz
        have hmem := hQ _ (MvPolynomial.mem_support_iff.mpr hnz)
        simp [jetMon3_0, jetMon3_2] at hmem
        apply heq; omega
      · rfl
  -- Support of `evalT_V Q` is `m 0 = 0 ∧ m 2 = 0`:
  have hsupp_eval (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
      ∀ m ∈ (evalT_V Q).support, m 0 = 0 ∧ m 2 = 0 := by
    intro m hm; rw [MvPolynomial.mem_support_iff, coeff_evalT_V_of_ZE_free hQ] at hm
    by_contra hnot; exact hm (if_neg hnot)
  have hsupp_V (Q1 Q2 : LocalJet F) (h1 : ∀ m ∈ Q1.support, m 0 = 0 ∧ m 2 = 0)
      (h2 : ∀ m ∈ Q2.support, m 0 = 0 ∧ m 2 = 0) :
      ∀ m ∈ (Q1 + Q2).support, m 0 = 0 ∧ m 2 = 0 := fun m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact h1 m h
    · exact h2 m h
  have hsupp_Cmul (p : Polynomial F) (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 0 = 0 ∧ m 2 = 0) :
      ∀ m ∈ (MvPolynomial.C p * Q).support, m 0 = 0 ∧ m 2 = 0 := fun m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact hQ m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  have hsupp_X1 (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 0 = 0 ∧ m 2 = 0) :
      ∀ m ∈ (Q * MvPolynomial.X 1).support, m 0 = 0 ∧ m 2 = 0 := fun m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X'] at hm
    split_ifs at hm with hle
    · have h := hQ _ (MvPolynomial.mem_support_iff.mpr hm)
      simpa [Finsupp.sub_apply] using h
    · exact absurd rfl hm
  have hsupp_neg (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 0 = 0 ∧ m 2 = 0) :
      ∀ m ∈ (-Q).support, m 0 = 0 ∧ m 2 = 0 := fun m hm =>
    hQ m (by simpa using hm)
  set U0 := evalT_V B + evalT_V D * MvPolynomial.X 1 + evalT_V C * MvPolynomial.X 1 ^ 2
  set W := 2 * evalT_V C * MvPolynomial.X 1 + evalT_V D
  set U1 := evalT_V A + MvPolynomial.C Polynomial.X * W
  set U2 := - MvPolynomial.C (Polynomial.X ^ 2) * W
  set U3 := MvPolynomial.C (Polynomial.X ^ 2) * evalT_V C
  set U4 := - 2 * MvPolynomial.C (Polynomial.X ^ 3) * evalT_V C
  set U5 := MvPolynomial.C (Polynomial.X ^ 4) * evalT_V C
  have hU0 : ∀ m ∈ U0.support, m 0 = 0 ∧ m 2 = 0 := by
    refine hsupp_V _ _ (hsupp_V _ _ (hsupp_eval B hB0) (hsupp_X1 _ (hsupp_eval D hD0))) ?_
    rw [pow_two, ← mul_assoc]; exact hsupp_X1 _ (hsupp_X1 _ (hsupp_eval C hC0))
  have hW : ∀ m ∈ W.support, m 0 = 0 ∧ m 2 = 0 := by
    refine hsupp_V _ _ (hsupp_X1 _ ?_) (hsupp_eval D hD0)
    rw [show (2 : LocalJet F) * evalT_V C = MvPolynomial.C (2 : Polynomial F) * evalT_V C by rw [map_ofNat]]
    exact hsupp_Cmul _ _ (hsupp_eval C hC0)
  have hU1 : ∀ m ∈ U1.support, m 0 = 0 ∧ m 2 = 0 := hsupp_V _ _ (hsupp_eval A hA0) (hsupp_Cmul _ _ hW)
  have hU2 : ∀ m ∈ U2.support, m 0 = 0 ∧ m 2 = 0 := by
    rw [show U2 = -(MvPolynomial.C (Polynomial.X ^ 2) * W) by dsimp only [U2]; ring]
    exact hsupp_neg _ (hsupp_Cmul _ _ hW)
  have hU3 : ∀ m ∈ U3.support, m 0 = 0 ∧ m 2 = 0 := hsupp_Cmul _ _ (hsupp_eval C hC0)
  have hU4 : ∀ m ∈ U4.support, m 0 = 0 ∧ m 2 = 0 := by
    rw [show U4 = -(MvPolynomial.C (2 * Polynomial.X ^ 3) * evalT_V C) by dsimp only [U4]; rw [map_mul, map_ofNat]; ring]
    exact hsupp_neg _ (hsupp_Cmul _ _ (hsupp_eval C hC0))
  have hU5 : ∀ m ∈ U5.support, m 0 = 0 ∧ m 2 = 0 := hsupp_Cmul _ _ (hsupp_eval C hC0)
  have hφ_eq_U : φ (localShear F P) =
      U0 * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 2 ^ 0) +
      U1 * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 2 ^ 1) +
      U2 * (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 2 ^ 0) +
      U3 * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 2 ^ 2) +
      U4 * (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 2 ^ 1) +
      U5 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 0) := by
    rw [hφ_exp]; dsimp only [U0, U1, U2, U3, U4, U5, W]; ring
  have hcoeff_all := (C_X_pow_dvd_iff_coeff v (φ (localShear F P))).mp hφ_dvd
  -- 1. Extract `(0, l, 2)` -> `U3 = t^2 * evalT_V C`:
  have hC_ord : ∀ s l, s + l + 2 < v → (C.coeff (jetMon3 l 0 0)).coeff s = 0 := by
    intro s l hsl
    have h0 := hcoeff_all (jetMon3 0 l 2) (s + l + 2) hsl
    rw [hφ_eq_U, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      hcoeff_Vonly U0 hU0 0 0 l 0 2, hcoeff_Vonly U1 hU1 0 1 l 0 2,
      hcoeff_Vonly U2 hU2 1 0 l 0 2, hcoeff_Vonly U3 hU3 0 2 l 0 2,
      hcoeff_Vonly U4 hU4 1 1 l 0 2, hcoeff_Vonly U5 hU5 2 0 l 0 2] at h0
    simp only [and_self, true_and, and_true, false_and, and_false, Nat.reduceEqDiff, ↓reduceIte,
      zero_add, add_zero] at h0
    dsimp only [U3] at h0
    rw [MvPolynomial.coeff_C_mul, coeff_evalT_V_of_ZE_free hC0] at h0
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte] at h0
    rw [← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul'] at h0
    rw [if_pos (by omega), show s + l + 2 - (2 + l) = s by omega] at h0
    exact h0
  -- 2. Extract `(1, l, 0)` -> `U2 = -t^2 * W`, and `(0, l, 1)` -> `U1 = evalT_V A + t * W`:
  have hA_ord : ∀ s l, s + l + 1 < v → (A.coeff (jetMon3 l 0 0)).coeff s = 0 := by
    intro s l hsl
    have hU1_0 := hcoeff_all (jetMon3 0 l 1) (s + l) (by omega)
    rw [hφ_eq_U, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      hcoeff_Vonly U0 hU0 0 0 l 0 1, hcoeff_Vonly U1 hU1 0 1 l 0 1,
      hcoeff_Vonly U2 hU2 1 0 l 0 1, hcoeff_Vonly U3 hU3 0 2 l 0 1,
      hcoeff_Vonly U4 hU4 1 1 l 0 1, hcoeff_Vonly U5 hU5 2 0 l 0 1] at hU1_0
    simp only [and_self, true_and, and_true, false_and, and_false, Nat.reduceEqDiff, ↓reduceIte,
      zero_add, add_zero] at hU1_0
    dsimp only [U1] at hU1_0
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_evalT_V_of_ZE_free hA0] at hU1_0
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte] at hU1_0
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_pos (by omega),
      show s + l - l = s by omega] at hU1_0
    have hX_W : (Polynomial.X * W.coeff (jetMon3 0 l 0)).coeff (s + l) = 0 := by
      cases hsl_eq : s + l with
      | zero => exact Polynomial.coeff_X_mul_zero _
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        have hU2_0 := hcoeff_all (jetMon3 1 l 0) (k + 2) (by omega)
        rw [hφ_eq_U, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
          MvPolynomial.coeff_add, MvPolynomial.coeff_add,
          hcoeff_Vonly U0 hU0 0 0 l 1 0, hcoeff_Vonly U1 hU1 0 1 l 1 0,
          hcoeff_Vonly U2 hU2 1 0 l 1 0, hcoeff_Vonly U3 hU3 0 2 l 1 0,
          hcoeff_Vonly U4 hU4 1 1 l 1 0, hcoeff_Vonly U5 hU5 2 0 l 1 0] at hU2_0
        simp only [and_self, true_and, and_true, false_and, and_false, Nat.reduceEqDiff, ↓reduceIte,
          zero_add, add_zero] at hU2_0
        dsimp only [U2] at hU2_0
        rw [show (-MvPolynomial.C (Polynomial.X ^ 2) * W) = -(MvPolynomial.C (Polynomial.X ^ 2) * W) by ring,
          MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, Polynomial.coeff_neg,
          Polynomial.coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega, neg_eq_zero] at hU2_0
        exact hU2_0
    rw [hX_W, add_zero] at hU1_0
    exact hU1_0
  exact ⟨hC_ord, hA_ord⟩

/-- **Theorem `thm:index2`(a), Part 2 (Substitution `R ↦ 0`):**
Forces `c_{0,l} = 0` (`l < v`), `c_{1,l} + d_{0,l+1} = 0` (`l + 1 < v`),
`a_{0,l} = 0` (`l < v`), and `a_{1,l} + c_{1,l-1} = 0` (`1 ≤ l, l + 1 < v`). -/
lemma local_extremal_of_shear {P : LocalJet F}
    (hP : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    {v : ℕ} (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P) :
    (∀ l, l < v → ((localIndex2C P).coeff (jetMon3 l 0 0)).coeff 0 = 0) ∧
    (∀ l, l < v → ((localIndex2A P).coeff (jetMon3 l 0 0)).coeff 0 = 0) ∧
    (∀ l, 1 ≤ l → l + 1 < v →
      ((localIndex2A P).coeff (jetMon3 l 0 0)).coeff 1 +
        ((localIndex2C P).coeff (jetMon3 (l - 1) 0 0)).coeff 1 = 0) := by
  set B := sliceLocal 0 0 P
  set D := sliceLocal 1 0 P
  set C := localIndex2C P
  set A := localIndex2A P
  have hB0 : ∀ m ∈ B.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 0 P hm
  have hD0 : ∀ m ∈ D.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 1 0 P hm
  have hC0 : ∀ m ∈ C.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 2 0 P hm
  have hA0 : ∀ m ∈ A.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 1 P hm
  let ψ : LocalJet F →ₐ[Polynomial F] LocalJet F :=
    MvPolynomial.aeval ![0, MvPolynomial.X 1, MvPolynomial.X 2]
  let evE0 : LocalJet F →ₐ[Polynomial F] LocalJet F :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
  have hψ_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ ψ (localShear F P) := by
    have := map_dvd ψ hv; simpa using this
  -- 1. Evaluate at `E = 0`: `evE0 (ψ (localShear F Q)) = evalT_V Q` for `(Z, E)`-free `Q`!
  have hevE0_ZE : ∀ {Q : LocalJet F}, (∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) →
      evE0 (ψ (localShear F Q)) = evalT_V Q := by
    intro Q hQ
    rw [ZE_free_eq_sum hQ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [localShear, ψ, evE0, evalT_V]
  have hE0_eq : evE0 (ψ (localShear F P)) =
      evalT_V B + evalT_V D * MvPolynomial.X 1 + evalT_V C * MvPolynomial.X 1 ^ 2 := by
    conv_lhs => rw [decomp_index2 hP]
    change evE0 (ψ (localShear F (B + D * MvPolynomial.X 1 + C * MvPolynomial.X 1 ^ 2 + A * MvPolynomial.X 2))) = _
    simp only [map_add, map_mul, map_pow, hevE0_ZE hB0, hevE0_ZE hD0, hevE0_ZE hC0, hevE0_ZE hA0]
    have hx1 : evE0 (ψ (localShear F (MvPolynomial.X 1))) = MvPolynomial.X 1 := by simp [localShear, ψ, evE0]
    have hx2 : evE0 (ψ (localShear F (MvPolynomial.X 2))) = 0 := by simp [localShear, ψ, evE0]
    rw [hx1, hx2, mul_zero, add_zero]
  have hE0_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ evE0 (ψ (localShear F P)) := by
    have := map_dvd evE0 hψ_dvd; simpa using this
  have hE0_coeff := (C_X_pow_dvd_iff_coeff v _).mp hE0_dvd
  -- Helper: `(evalT_V Q * X 1 ^ k).coeff (jetMon3 0 j 0)`
  have hcoeff_eval_X1 (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) (j : ℕ) :
      (evalT_V Q * MvPolynomial.X 1).coeff (jetMon3 0 (j + 1) 0) =
        Polynomial.X ^ j * Q.coeff (jetMon3 j 0 0) := by
    rw [MvPolynomial.coeff_mul_X']
    have hmem1 : (1 : Fin 3) ∈ (jetMon3 0 (j + 1) 0).support := by
      rw [Finsupp.mem_support_iff, jetMon3_1]; omega
    rw [if_pos hmem1, show jetMon3 0 (j + 1) 0 - Finsupp.single 1 1 = jetMon3 0 j 0 by
      ext u; fin_cases u <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]]
    rw [coeff_evalT_V_of_ZE_free hQ]; simp [jetMon3_0, jetMon3_1, jetMon3_2]
  have hcoeff_eval_X1_sq (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) (j : ℕ) :
      (evalT_V Q * MvPolynomial.X 1 ^ 2).coeff (jetMon3 0 (j + 2) 0) =
        Polynomial.X ^ j * Q.coeff (jetMon3 j 0 0) := by
    rw [pow_two, ← mul_assoc, MvPolynomial.coeff_mul_X']
    have hmem1 : (1 : Fin 3) ∈ (jetMon3 0 (j + 2) 0).support := by
      rw [Finsupp.mem_support_iff, jetMon3_1]; omega
    rw [if_pos hmem1, show jetMon3 0 (j + 2) 0 - Finsupp.single 1 1 = jetMon3 0 (j + 1) 0 by
      ext u; fin_cases u <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]]
    exact hcoeff_eval_X1 Q hQ j
  -- Extract `c_{0,l} = 0` (`l < v`) and `c_{1,l} + d_{0,l+1} = 0` (`l + 1 < v`) from `hE0_coeff`:
  have hc0 : ∀ l, l < v → (C.coeff (jetMon3 l 0 0)).coeff 0 = 0 := by
    intro l hlv
    have h := hE0_coeff (jetMon3 0 (l + 2) 0) l hlv
    rw [hE0_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      coeff_evalT_V_of_ZE_free hB0, hcoeff_eval_X1 D hD0 (l + 1), hcoeff_eval_X1_sq C hC0 l] at h
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte] at h
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
      if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.sub_self, zero_add, zero_add] at h
    exact h
  have hcd : ∀ l, l + 1 < v →
      (C.coeff (jetMon3 l 0 0)).coeff 1 + (D.coeff (jetMon3 (l + 1) 0 0)).coeff 0 = 0 := by
    intro l hlv
    have h := hE0_coeff (jetMon3 0 (l + 2) 0) (l + 1) hlv
    rw [hE0_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      coeff_evalT_V_of_ZE_free hB0, hcoeff_eval_X1 D hD0 (l + 1), hcoeff_eval_X1_sq C hC0 l] at h
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte] at h
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
      if_neg (by omega), if_pos (by omega), if_pos (by omega),
      Nat.sub_self, show l + 1 - l = 1 by omega, zero_add, add_comm] at h
    exact h
  -- 2. Apply `evE0 ∘ pderiv 2` to `ψ (localShear F P)`:
  have hpderiv2_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣
      evE0 (MvPolynomial.pderiv 2 (ψ (localShear F P))) := by
    obtain ⟨G, hG⟩ := hψ_dvd
    refine ⟨evE0 (MvPolynomial.pderiv 2 G), ?_⟩
    rw [hG, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      map_mul, MvPolynomial.aeval_C]; rfl
  have hpderiv2_ZE : ∀ {Q : LocalJet F}, (∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) →
      evE0 (MvPolynomial.pderiv 2 (ψ (localShear F Q))) =
        - MvPolynomial.C (Polynomial.X ^ 2) * evalT_V (hasseQ 1 Q) := by
    intro Q hQ
    rw [ZE_free_eq_sum hQ, map_sum, map_sum, map_sum, map_sum]
    have hhasse_sum : hasseQ 1 (∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * MvPolynomial.X 0 ^ m 0) =
        ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * hasseQ 1 (MvPolynomial.X 0 ^ m 0) := by
      induction Q.support using Finset.induction_on with
      | empty => simp [hasseQ]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hasseQ_add, hasseQ_C_mul, ih, Finset.sum_insert ha]
    rw [← ZE_free_eq_sum hQ]
    have hQ' : Q = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * MvPolynomial.X 0 ^ m 0 := ZE_free_eq_sum hQ
    rw [show hasseQ 1 Q = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) * hasseQ 1 (MvPolynomial.X 0 ^ m 0) by
      conv_lhs => rw [hQ']
      exact hhasse_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpd_pow (k : ℕ) :
        evE0 (MvPolynomial.pderiv 2 ((MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
          MvPolynomial.C Polynomial.X ^ 2 * MvPolynomial.X 2 : LocalJet F) ^ k)) =
        - MvPolynomial.C Polynomial.X ^ 2 * evalT_V (hasseQ 1 (MvPolynomial.X 0 ^ k)) := by
      rw [Derivation.leibniz_pow]
      have hpd_base : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 -
          MvPolynomial.C Polynomial.X ^ 2 * MvPolynomial.X 2 : LocalJet F) =
          - MvPolynomial.C Polynomial.X ^ 2 := by
        simp [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, pow_two]
      rw [hpd_base]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, map_pow, map_neg,
        show evE0 (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X by simp [evE0],
        show evE0 (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 - MvPolynomial.C Polynomial.X ^ 2 * MvPolynomial.X 2) =
          MvPolynomial.C Polynomial.X * MvPolynomial.X 1 by simp [evE0]]
      have hhq : hasseQ 1 (MvPolynomial.X 0 ^ k : LocalJet F) =
          if k = 0 then 0 else MvPolynomial.C (Polynomial.C (k : F)) * MvPolynomial.X 0 ^ (k - 1) := by
        apply MvPolynomial.ext; intro e
        rw [coeff_hasseQ]
        have hXp (n : ℕ) (u : Fin 3 →₀ ℕ) : (MvPolynomial.X 0 ^ n : LocalJet F).coeff u =
            if u = jetMon3 n 0 0 then 1 else 0 := by
          rw [show (MvPolynomial.X 0 ^ n : LocalJet F) = MvPolynomial.monomial (jetMon3 n 0 0) 1 by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
            simp [jetMon3]]
          rw [MvPolynomial.coeff_monomial]; split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
        rw [hXp k]
        cases k with
        | zero =>
          simp only [↓reduceIte, MvPolynomial.coeff_zero]
          split_ifs with h1
          · exfalso; have := congrArg (fun f => f 0) h1; simp [jetMon3] at this
          · simp
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, MvPolynomial.coeff_C_mul, hXp k']
          split_ifs with h1 h2 h2
          · have h0 : e 0 = k' := by have := congrArg (fun f => f 0) h1; simp [jetMon3] at this; omega
            rw [h0, Nat.choose_one_right]
          · exfalso; apply h2
            have h0 := congrArg (fun f => f 0) h1
            have h1' := congrArg (fun f => f 1) h1
            have h2' := congrArg (fun f => f 2) h1
            simp [jetMon3] at h0 h1' h2'
            ext u; fin_cases u <;> simp [jetMon3] <;> omega
          · exfalso; apply h1
            subst h2; ext u; fin_cases u <;> simp [jetMon3]
          · simp
      rw [hhq]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul, map_pow, evalT_V,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero]
        have hnat : (MvPolynomial.C (Polynomial.C (((k' + 1 : ℕ) : F))) : LocalJet F) =
            ((k' : LocalJet F) + 1) := by
          simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
        rw [hnat]
        push_cast
        ring
    simp only [map_add, map_sub, map_mul, map_pow, localShear, ψ, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, Derivation.leibniz,
      MvPolynomial.pderiv_C, smul_zero, zero_add, smul_eq_mul]
    have hC1 : evE0 (MvPolynomial.C (Q.coeff m)) = MvPolynomial.C (Q.coeff m) := by simp [evE0]
    have hC2 : evalT_V (MvPolynomial.C (Q.coeff m)) = MvPolynomial.C (Q.coeff m) := by simp [evalT_V]
    rw [hC1, hC2, hpd_pow (m 0)]
    ring
  have hE1_eq : evE0 (MvPolynomial.pderiv 2 (ψ (localShear F P))) =
      evalT_V A - MvPolynomial.C (Polynomial.X ^ 2) *
        (evalT_V (hasseQ 1 B) + evalT_V (hasseQ 1 D) * MvPolynomial.X 1 +
          evalT_V (hasseQ 1 C) * MvPolynomial.X 1 ^ 2) := by
    conv_lhs => rw [decomp_index2 hP]
    change evE0 (MvPolynomial.pderiv 2 (ψ (localShear F (B + D * MvPolynomial.X 1 + C * MvPolynomial.X 1 ^ 2 + A * MvPolynomial.X 2)))) = _
    simp only [map_add, map_mul, map_pow, Derivation.leibniz]
    have hψ1 : ψ (localShear F (MvPolynomial.X 1)) = MvPolynomial.X 1 := by simp [localShear, ψ]
    have hψ2 : ψ (localShear F (MvPolynomial.X 2)) = MvPolynomial.X 2 := by simp [localShear, ψ]
    have hpd1 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X 1 : LocalJet F) = 0 := by
      rw [MvPolynomial.pderiv_X]; simp
    have hpd2 : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X 2 : LocalJet F) = 1 := by
      rw [MvPolynomial.pderiv_X]; simp
    have hpd1sq : MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.X 1 ^ 2 : LocalJet F) = 0 := by
      rw [pow_two, Derivation.leibniz, hpd1]; simp
    rw [hψ1, hψ2, hpd1, hpd2, hpd1sq]
    simp only [smul_zero, zero_add, add_zero, smul_eq_mul, mul_one, map_add, map_mul, map_pow, map_zero,
      mul_zero, hpderiv2_ZE hB0, hpderiv2_ZE hD0, hpderiv2_ZE hC0, hevE0_ZE hA0]
    have hev1 : evE0 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evE0]
    have hev2 : evE0 (MvPolynomial.X 2) = 0 := by simp [evE0]
    rw [hev1, hev2, zero_mul, add_zero]
    ring
  have hE1_coeff := (C_X_pow_dvd_iff_coeff v _).mp hpderiv2_dvd
  have hB10 : ∀ m ∈ (hasseQ 1 B).support, m 1 = 0 ∧ m 2 = 0 := hasseQ_ZE_free 1 hB0
  have hD10 : ∀ m ∈ (hasseQ 1 D).support, m 1 = 0 ∧ m 2 = 0 := hasseQ_ZE_free 1 hD0
  have hC10 : ∀ m ∈ (hasseQ 1 C).support, m 1 = 0 ∧ m 2 = 0 := hasseQ_ZE_free 1 hC0
  -- Helper: `(evalT_V (hasseQ 1 Q) * X 1 ^ k).coeff (jetMon3 0 l 0)` for `k = 0, 1, 2`:
  have hX1_0 (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
      (evalT_V Q * MvPolynomial.X 1).coeff (jetMon3 0 0 0) = 0 := by
    rw [MvPolynomial.coeff_mul_X', if_neg]
    rw [Finsupp.mem_support_iff, jetMon3_1]; simp
  have hX1sq_lt2 (Q : LocalJet F) (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) (l : ℕ) (hl : l < 2) :
      (evalT_V Q * MvPolynomial.X 1 ^ 2).coeff (jetMon3 0 l 0) = 0 := by
    rw [pow_two, ← mul_assoc, MvPolynomial.coeff_mul_X']
    split_ifs with hle
    · rw [MvPolynomial.coeff_mul_X', if_neg]
      simp [Finsupp.tsub_apply, jetMon3_1]; omega
    · rfl
  -- Extract `a_{0, l} = 0` for `l < v`:
  have ha0 : ∀ l, l < v → (A.coeff (jetMon3 l 0 0)).coeff 0 = 0 := by
    intro l hlv
    have h := hE1_coeff (jetMon3 0 l 0) l hlv
    rw [hE1_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, coeff_evalT_V_of_ZE_free hA0, coeff_evalT_V_of_ZE_free hB10] at h
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte] at h
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.sub_self,
      mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add] at h
    have hBterm : (Polynomial.X ^ 2 * (Polynomial.X ^ l * (hasseQ 1 B).coeff (jetMon3 l 0 0))).coeff l = 0 := by
      rw [← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    have hDterm : (Polynomial.X ^ 2 * (evalT_V (hasseQ 1 D) * MvPolynomial.X 1).coeff (jetMon3 0 l 0)).coeff l = 0 := by
      cases l with
      | zero => rw [hX1_0 _ hD10, mul_zero, Polynomial.coeff_zero]
      | succ l' =>
        rw [hcoeff_eval_X1 _ hD10 l', ← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    have hCterm : (Polynomial.X ^ 2 * (evalT_V (hasseQ 1 C) * MvPolynomial.X 1 ^ 2).coeff (jetMon3 0 l 0)).coeff l = 0 := by
      by_cases hl2 : l < 2
      · rw [hX1sq_lt2 _ hC10 l hl2, mul_zero, Polynomial.coeff_zero]
      · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
        rw [hcoeff_eval_X1_sq _ hC10 l', ← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul',
          if_pos (by omega), show l' + 2 - (2 + l') = 0 by omega, coeff_hasseQ]
        simp only [jetMon3_0, jetMon3_1, jetMon3_2]
        rw [Polynomial.coeff_C_mul, hc0 (l' + 1) (by omega), mul_zero]
    rw [hBterm, hDterm, hCterm, add_zero, add_zero, sub_zero] at h
    exact h
  -- Extract `a_{1, l} + c_{1, l - 1} = 0` for `1 ≤ l, l + 1 < v`:
  have ha1c1 : ∀ l, 1 ≤ l → l + 1 < v →
      (A.coeff (jetMon3 l 0 0)).coeff 1 + (C.coeff (jetMon3 (l - 1) 0 0)).coeff 1 = 0 := by
    intro l hl1 hlv
    have h := hE1_coeff (jetMon3 0 l 0) (l + 1) hlv
    rw [hE1_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, coeff_evalT_V_of_ZE_free hA0, coeff_evalT_V_of_ZE_free hB10] at h
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte] at h
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos (by omega),
      show l + 1 - l = 1 by omega, mul_add, mul_add,
      Polynomial.coeff_add, Polynomial.coeff_add] at h
    have hBterm : (Polynomial.X ^ 2 * (Polynomial.X ^ l * (hasseQ 1 B).coeff (jetMon3 l 0 0))).coeff (l + 1) = 0 := by
      rw [← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hDterm : (Polynomial.X ^ 2 * (evalT_V (hasseQ 1 D) * MvPolynomial.X 1).coeff (jetMon3 0 (l' + 1) 0)).coeff (l' + 1 + 1) =
        ((l' + 1 : ℕ) : F) * (D.coeff (jetMon3 (l' + 1) 0 0)).coeff 0 := by
      rw [hcoeff_eval_X1 _ hD10 l', ← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul',
        if_pos (by omega), show l' + 1 + 1 - (2 + l') = 0 by omega, coeff_hasseQ]
      simp only [jetMon3_0, jetMon3_1, jetMon3_2, Nat.choose_one_right, Polynomial.coeff_C_mul]
    have hCterm : (Polynomial.X ^ 2 * (evalT_V (hasseQ 1 C) * MvPolynomial.X 1 ^ 2).coeff (jetMon3 0 (l' + 1) 0)).coeff (l' + 1 + 1) =
        (l' : F) * (C.coeff (jetMon3 l' 0 0)).coeff 1 := by
      cases l' with
      | zero =>
        rw [hX1sq_lt2 _ hC10 1 (by omega), mul_zero, Polynomial.coeff_zero, Nat.cast_zero, zero_mul]
      | succ l'' =>
        rw [hcoeff_eval_X1_sq _ hC10 l'', ← mul_assoc, ← pow_add, Polynomial.coeff_X_pow_mul',
          if_pos (by omega), show l'' + 1 + 1 + 1 - (2 + l'') = 1 by omega, coeff_hasseQ]
        simp only [jetMon3_0, jetMon3_1, jetMon3_2, Nat.choose_one_right, Polynomial.coeff_C_mul]
    rw [hBterm, hDterm, hCterm, zero_add] at h
    have hd_eq : (D.coeff (jetMon3 (l' + 1) 0 0)).coeff 0 = -(C.coeff (jetMon3 l' 0 0)).coeff 1 := by
      have := hcd l' (by omega); linear_combination this
    rw [hd_eq] at h
    rw [Nat.add_sub_cancel]
    push_cast at h
    linear_combination h
  exact ⟨hc0, ha0, ha1c1⟩

/-- **Theorem `thm:index2`(a) Combined (`localIndex2F` order ≥ `psiIndex2 v i`):** -/
theorem localIndex2F_ord_dvd {P : LocalJet F}
    (hP : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    {v i : ℕ} (hi : 1 ≤ i) (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P) :
    (MvPolynomial.C (Polynomial.X ^ psiIndex2 v i) : LocalJet F) ∣ localShear F (localIndex2F i P) := by
  have hF0 : ∀ m ∈ (localIndex2F i P).support, m 1 = 0 ∧ m 2 = 0 := by
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact hasseQ_ZE_free i (fun u hu => sliceLocal_ZE_free 0 1 P hu) m h1
    · exact hasseQ_ZE_free (i - 1) (fun u hu => sliceLocal_ZE_free 2 0 P hu) m h2
  obtain ⟨hC_ord, hA_ord⟩ := local_ord_AC_of_shear hP hv
  obtain ⟨hc0, ha0, ha1c1⟩ := local_extremal_of_shear hP hv
  refine C_X_pow_dvd_localShear_of_ord hF0 fun s l hsl => ?_
  rw [localIndex2F, MvPolynomial.coeff_add, coeff_hasseQ, coeff_hasseQ]
  simp only [jetMon3_0, jetMon3_1, jetMon3_2, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  unfold psiIndex2 at hsl
  by_cases hbig : s + l + i + 1 < v
  · rw [hA_ord s (l + i) (by omega), hC_ord s (l + (i - 1)) (by omega), mul_zero, mul_zero, add_zero]
  · -- Remaining cases: `v = i + 1` (`s + l = 0`) or `v = i + 2` (`s + l ≤ 1`)!
    have hle1 : s + l ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · -- `s = 0`, `l ≤ 1`, `l + i < v`:
      have hli : l + i < v := by omega
      rw [ha0 (l + i) hli, hc0 (l + (i - 1)) (by omega), mul_zero, mul_zero, add_zero]
    · -- `s = 1`, `l = 0`, `i + 1 < v`:
      have hs1 : s = 1 := by omega
      have hl0 : l = 0 := by omega
      subst hs1; subst hl0
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      exact ha1c1 i hi (by omega)

/-- **Local order of `localIndex2A` (`≥ v - 1`):** -/
theorem localIndex2A_ord_dvd {P : LocalJet F}
    (hP : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    {v : ℕ} (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P) :
    (MvPolynomial.C (Polynomial.X ^ (v - 1)) : LocalJet F) ∣ localShear F (localIndex2A P) := by
  have hA0 : ∀ m ∈ (localIndex2A P).support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 1 P hm
  obtain ⟨_, hA_ord⟩ := local_ord_AC_of_shear hP hv
  exact C_X_pow_dvd_localShear_of_ord hA0 fun s l hsl => hA_ord s l (by omega)

/-- **Vanishing `F_i = 0` forces `t ∣ A` when `deg_q A ≤ i + 2`, `v ≥ i + 2`, and `((i + 2).choose i : F) ≠ 0`:** -/
theorem localIndex2A_dvd_X_of_F_eq_zero {P : LocalJet F}
    (hP : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    {v i : ℕ} (hi : 1 ≤ i) (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P)
    (hF0 : localIndex2F i P = 0)
    (hdegA : ∀ m ∈ (localIndex2A P).support, m 0 ≤ i + 2)
    (hv_ge : i + 2 ≤ v)
    (hchar : (((i + 2).choose i : ℕ) : F) ≠ 0) :
    (MvPolynomial.C Polynomial.X : LocalJet F) ∣ localIndex2A P := by
  rw [show (Polynomial.X : Polynomial F) = Polynomial.X ^ 1 by simp, C_X_pow_dvd_iff_coeff]
  obtain ⟨hc0, ha0, _⟩ := local_extremal_of_shear hP hv
  intro m a ha
  have ha_zero : a = 0 := by omega
  subst ha_zero
  by_cases hm : m ∈ (localIndex2A P).support
  · obtain ⟨h1, h2⟩ := sliceLocal_ZE_free 0 1 P hm
    have hmeq : m = jetMon3 (m 0) 0 0 := by ext j; fin_cases j <;> simp [jetMon3, h1, h2]
    rw [hmeq]
    have hle := hdegA m hm
    by_cases hlt : m 0 < i + 2
    · exact ha0 (m 0) (by omega)
    · have hm0 : m 0 = i + 2 := by omega
      rw [hm0]
      have hF2 := congrArg (fun q : LocalJet F => (q.coeff (jetMon3 2 0 0)).coeff 0) hF0
      rw [localIndex2F, MvPolynomial.coeff_add, coeff_hasseQ, coeff_hasseQ] at hF2
      simp only [jetMon3_0, jetMon3_1, jetMon3_2, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        MvPolynomial.coeff_zero, Polynomial.coeff_zero] at hF2
      rw [show 2 + (i - 1) = i + 1 by omega, show 2 + i = i + 2 by omega] at hF2
      rw [hc0 (i + 1) (by omega), mul_zero, add_zero] at hF2
      exact (mul_eq_zero.mp hF2).resolve_left hchar
  · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]

/-! ### 2. `hasseQ` Linear Substitution & `localCenter` Commutation -/

/-- For any `(Z, E)`-free `Q : LocalJet F` and linear substitution `sub : X 0 ↦ h * X 0 + c`,
`hasseQ k (sub Q) = C (h^k) * sub (hasseQ k Q)`. -/
lemma hasseQ_subst_linear (k : ℕ) (h c : Polynomial F) {Q : LocalJet F}
    (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
    let sub : LocalJet F →ₐ[Polynomial F] LocalJet F :=
      MvPolynomial.aeval ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C c,
        MvPolynomial.X 1, MvPolynomial.X 2]
    hasseQ k (sub Q) = MvPolynomial.C (h ^ k) * sub (hasseQ k Q) := by
  dsimp only
  set sub : LocalJet F →ₐ[Polynomial F] LocalJet F :=
    MvPolynomial.aeval ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C c,
      MvPolynomial.X 1, MvPolynomial.X 2]
  have hmon (l : ℕ) : hasseQ k (sub (MvPolynomial.X 0 ^ l)) =
      MvPolynomial.C (h ^ k) * sub (hasseQ k (MvPolynomial.X 0 ^ l)) := by
    have hXp (n : ℕ) (u : Fin 3 →₀ ℕ) : (MvPolynomial.X 0 ^ n : LocalJet F).coeff u =
        if u = jetMon3 n 0 0 then 1 else 0 := by
      rw [show (MvPolynomial.X 0 ^ n : LocalJet F) = MvPolynomial.monomial (jetMon3 n 0 0) 1 by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp [jetMon3]]
      rw [MvPolynomial.coeff_monomial]; split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
    have hsub_pow (n : ℕ) (u : Fin 3 →₀ ℕ) :
        (sub (MvPolynomial.X 0 ^ n)).coeff u =
          if u 1 = 0 ∧ u 2 = 0 ∧ u 0 ≤ n then
            Polynomial.C ((n.choose (u 0) : ℕ) : F) * h ^ (u 0) * c ^ (n - u 0)
          else 0 := by
      rw [map_pow, show sub (MvPolynomial.X 0) = MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C c by
        simp [sub], add_pow, MvPolynomial.coeff_sum]
      have hterm (r : ℕ) (hr : r ∈ Finset.range (n + 1)) :
          ((MvPolynomial.C h * MvPolynomial.X 0) ^ r * MvPolynomial.C c ^ (n - r) *
            ((n.choose r : ℕ) : LocalJet F)).coeff u =
          if u = jetMon3 r 0 0 then Polynomial.C ((n.choose r : ℕ) : F) * h ^ r * c ^ (n - r) else 0 := by
        have hrew : (MvPolynomial.C h * MvPolynomial.X 0) ^ r * MvPolynomial.C c ^ (n - r) *
              ((n.choose r : ℕ) : LocalJet F) =
            MvPolynomial.C (Polynomial.C ((n.choose r : ℕ) : F) * h ^ r * c ^ (n - r)) * MvPolynomial.X 0 ^ r := by
          rw [mul_pow, ← map_pow, ← map_pow, show ((n.choose r : ℕ) : LocalJet F) =
              MvPolynomial.C (Polynomial.C ((n.choose r : ℕ) : F)) by simp]
          simp only [map_mul]; ring
        rw [hrew, MvPolynomial.coeff_C_mul, hXp r]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hu : u 1 = 0 ∧ u 2 = 0 ∧ u 0 ≤ n
      · rw [if_pos hu, Finset.sum_eq_single (u 0)]
        · rw [if_pos (by ext j; fin_cases j <;> simp [jetMon3, hu.1, hu.2.1])]
        · intro r _ hne; rw [if_neg]; intro heq; apply hne
          simpa [jetMon3] using (congrArg (fun f => f 0) heq).symm
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hu]; refine Finset.sum_eq_zero fun r hr => ?_
        rw [if_neg]; intro heq; apply hu
        rw [Finset.mem_range] at hr
        exact ⟨by simpa [jetMon3] using congrArg (fun f => f 1) heq,
               by simpa [jetMon3] using congrArg (fun f => f 2) heq,
               by have := congrArg (fun f => f 0) heq; simp [jetMon3] at this; omega⟩
    have hhq : hasseQ k (MvPolynomial.X 0 ^ l : LocalJet F) =
        if k ≤ l then MvPolynomial.C (Polynomial.C ((l.choose k : ℕ) : F)) * MvPolynomial.X 0 ^ (l - k) else 0 := by
      apply MvPolynomial.ext; intro u
      rw [coeff_hasseQ, hXp l]
      split_ifs with h1 h2 h2
      · rw [MvPolynomial.coeff_C_mul, hXp (l - k)]
        have h0 := congrArg (fun f => f 0) h1
        have h1' := congrArg (fun f => f 1) h1
        have h2' := congrArg (fun f => f 2) h1
        simp [jetMon3] at h0 h1' h2'
        rw [if_pos (by ext j; fin_cases j <;> simp [jetMon3] <;> omega), mul_one, mul_one, h0]
      · exfalso; apply h2
        have h0 := congrArg (fun f => f 0) h1; simp [jetMon3] at h0; omega
      · rw [MvPolynomial.coeff_C_mul, hXp (l - k)]
        split_ifs with h3
        · exfalso; apply h1; subst h3; ext j; fin_cases j <;> simp [jetMon3]; omega
        · simp
      · simp
    apply MvPolynomial.ext; intro u
    rw [coeff_hasseQ, hsub_pow l, hhq]
    simp only [jetMon3_0, jetMon3_1, jetMon3_2]
    by_cases hkl : k ≤ l
    · rw [if_pos hkl, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, hsub_pow (l - k)]
      by_cases hu : u 1 = 0 ∧ u 2 = 0 ∧ u 0 + k ≤ l
      · rw [if_pos hu, if_pos ⟨hu.1, hu.2.1, by omega⟩]
        have hch : (u 0 + k).choose k * l.choose (u 0 + k) = l.choose k * (l - k).choose (u 0) := by
          have := Nat.choose_mul (n := l) (k := u 0 + k) (s := k) (by omega)
          have hsub_eq : u 0 + k - k = u 0 := by omega
          rw [hsub_eq] at this
          linarith
        have hchP : Polynomial.C (((u 0 + k).choose k : ℕ) : F) * Polynomial.C ((l.choose (u 0 + k) : ℕ) : F) =
            Polynomial.C ((l.choose k : ℕ) : F) * Polynomial.C (((l - k).choose (u 0) : ℕ) : F) := by
          rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, hch]
        have hpow_h : h ^ (u 0 + k) = h ^ k * h ^ (u 0) := by rw [pow_add, mul_comm]
        have hsub_c : l - (u 0 + k) = l - k - u 0 := by omega
        rw [hpow_h, hsub_c]
        calc Polynomial.C (((u 0 + k).choose k : ℕ) : F) *
              (Polynomial.C ((l.choose (u 0 + k) : ℕ) : F) * (h ^ k * h ^ u 0) * c ^ (l - k - u 0))
            = (Polynomial.C (((u 0 + k).choose k : ℕ) : F) * Polynomial.C ((l.choose (u 0 + k) : ℕ) : F)) *
              (h ^ k * h ^ u 0 * c ^ (l - k - u 0)) := by ring
          _ = (Polynomial.C ((l.choose k : ℕ) : F) * Polynomial.C (((l - k).choose (u 0) : ℕ) : F)) *
              (h ^ k * h ^ u 0 * c ^ (l - k - u 0)) := by rw [hchP]
          _ = h ^ k * (Polynomial.C ((l.choose k : ℕ) : F) *
              (Polynomial.C (((l - k).choose (u 0) : ℕ) : F) * h ^ u 0 * c ^ (l - k - u 0))) := by ring
      · rw [if_neg hu, if_neg (by intro ⟨h1, h2, h3⟩; exact hu ⟨h1, h2, by omega⟩)]; simp
    · rw [if_neg hkl]
      simp [show ¬(u 1 = 0 ∧ u 2 = 0 ∧ u 0 + k ≤ l) by omega]
  have hsum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → Polynomial F),
      hasseQ k (sub (∑ m ∈ S, MvPolynomial.C (f m) * MvPolynomial.X 0 ^ m 0)) =
      MvPolynomial.C (h ^ k) * sub (hasseQ k (∑ m ∈ S, MvPolynomial.C (f m) * MvPolynomial.X 0 ^ m 0)) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [hasseQ]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, hasseQ_add, hasseQ_add, map_add, mul_add, ih]
      congr 1
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hasseQ_C_mul, hasseQ_C_mul,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hmon (a 0)]
      ring
  conv_lhs => rw [ZE_free_eq_sum hQ]
  conv_rhs => rw [ZE_free_eq_sum hQ]
  exact hsum Q.support (fun m => Q.coeff m)

/-- `localCenter α w` commutes with `sliceLocal b c`. -/
lemma localCenter_comm_sliceLocal (α w : F) (b c : ℕ) (P : LocalJet F) :
    localCenter α w (sliceLocal b c P) = sliceLocal b c (localCenter α w P) := by
  have hadd : ∀ P1 P2 : LocalJet F, sliceLocal b c (P1 + P2) = sliceLocal b c P1 + sliceLocal b c P2 := by
    intro P1 P2; apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_add, coeff_sliceLocal, coeff_sliceLocal, coeff_sliceLocal, MvPolynomial.coeff_add]
    split_ifs <;> simp
  have hmon (m : Fin 3 →₀ ℕ) (p : Polynomial F) :
      localCenter α w (sliceLocal b c (MvPolynomial.monomial m p)) =
      sliceLocal b c (localCenter α w (MvPolynomial.monomial m p)) := by
    have hsm : sliceLocal b c (MvPolynomial.monomial m p) =
        if m 1 = b ∧ m 2 = c then MvPolynomial.monomial (jetMon3 (m 0) 0 0) p else 0 := by
      apply MvPolynomial.ext; intro e
      rw [coeff_sliceLocal, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h3 h3
      · rw [MvPolynomial.coeff_monomial, if_pos]
        ext j; fin_cases j <;> simp [jetMon3, h1.1, h1.2, show m 0 = e 0 by simpa [jetMon3] using congrArg (fun f => f 0) h2]
      · exfalso; apply h3
        exact ⟨by simpa [jetMon3] using congrArg (fun f => f 1) h2,
               by simpa [jetMon3] using congrArg (fun f => f 2) h2⟩
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq; apply h2; ext j; fin_cases j
        · simpa [jetMon3] using congrArg (fun f => f 0) heq
        · simp [jetMon3, h3.1]
        · simp [jetMon3, h3.2]
      · simp
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq; apply h1
        exact ⟨by simpa [jetMon3] using (congrArg (fun f => f 1) heq).symm,
               by simpa [jetMon3] using (congrArg (fun f => f 2) heq).symm⟩
      · simp
    rw [hsm]
    have hlc_mon : localCenter α w (MvPolynomial.monomial m p) =
        (MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) *
          (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C w)) ^ (m 0)) *
        (MvPolynomial.X 1 ^ (m 1) * MvPolynomial.X 2 ^ (m 2)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [localCenter, mul_assoc]
    have hlc_zero : localCenter α w (MvPolynomial.monomial (jetMon3 (m 0) 0 0) p) =
        MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) *
          (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C w)) ^ (m 0) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [localCenter, jetMon3]
    set Q0 : LocalJet F := MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) *
      (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C w)) ^ (m 0)
    have hQ0_ZE : ∀ u ∈ Q0.support, u 1 = 0 ∧ u 2 = 0 := by
      intro u hu
      have hpow : Q0 = ∑ r ∈ Finset.range (m 0 + 1),
          MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p *
            Polynomial.C (w ^ (m 0 - r) * (((m 0).choose r : ℕ) : F))) * MvPolynomial.X 0 ^ r := by
        dsimp only [Q0]; rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [map_mul, map_pow, show (((m 0).choose r : ℕ) : LocalJet F) =
          MvPolynomial.C (Polynomial.C (((m 0).choose r : ℕ) : F)) by simp]
        ring
      rw [hpow, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hu
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      rw [MvPolynomial.coeff_C_mul] at hr
      have hnz := right_ne_zero_of_mul hr
      rw [show (MvPolynomial.X 0 ^ r : LocalJet F) = MvPolynomial.monomial (jetMon3 r 0 0) 1 by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp [jetMon3_0, jetMon3_1, jetMon3_2], MvPolynomial.coeff_monomial] at hnz
      split_ifs at hnz with heq
      · exact ⟨by simpa [jetMon3_1] using (congrArg (fun f => f 1) heq).symm,
               by simpa [jetMon3_2] using (congrArg (fun f => f 2) heq).symm⟩
      · exact absurd rfl hnz
    have hslice_mul : sliceLocal b c (Q0 * (MvPolynomial.X 1 ^ (m 1) * MvPolynomial.X 2 ^ (m 2))) =
        if m 1 = b ∧ m 2 = c then Q0 else 0 := by
      have hmon_12 : (MvPolynomial.X 1 ^ (m 1) * MvPolynomial.X 2 ^ (m 2) : LocalJet F) =
          MvPolynomial.monomial (jetMon3 0 (m 1) (m 2)) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp [jetMon3_0, jetMon3_1, jetMon3_2]
      apply MvPolynomial.ext; intro e
      rw [coeff_sliceLocal, hmon_12, MvPolynomial.coeff_mul_monomial']
      split_ifs with he hle hmc hmc
      · have hsub : jetMon3 (e 0) b c - jetMon3 0 (m 1) (m 2) = jetMon3 (e 0) (b - m 1) (c - m 2) := by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
        rw [hsub, mul_one, hmc.1, hmc.2, Nat.sub_self, Nat.sub_self, show jetMon3 (e 0) 0 0 = e by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, he.1, he.2]]
      · have hsub : jetMon3 (e 0) b c - jetMon3 0 (m 1) (m 2) = jetMon3 (e 0) (b - m 1) (c - m 2) := by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
        rw [hsub, mul_one, MvPolynomial.coeff_zero]
        by_contra hnz
        have := hQ0_ZE _ (MvPolynomial.mem_support_iff.mpr hnz)
        simp [jetMon3_1, jetMon3_2] at this
        have h1 : m 1 ≤ b := by simpa [jetMon3_1] using hle 1
        have h2 : m 2 ≤ c := by simpa [jetMon3_2] using hle 2
        exact hmc ⟨by omega, by omega⟩
      · exfalso; apply hle; intro j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, hmc.1, hmc.2]
      · simp
      · by_contra hnz
        have := hQ0_ZE e (MvPolynomial.mem_support_iff.mpr (Ne.symm hnz))
        exact he this
      · simp
    rw [hlc_mon, hslice_mul]
    split_ifs <;> simp [hlc_zero, Q0]
  induction P using MvPolynomial.induction_on' with
  | monomial m p => exact hmon m p
  | add P1 P2 h1 h2 => rw [hadd, map_add, map_add, hadd, h1, h2]

/-- `localCenter α w` commutes with `hasseQ k` on `(Z, E)`-free `Q : LocalJet F`. -/
lemma localCenter_comm_hasseQ (α w : F) (k : ℕ) {Q : LocalJet F}
    (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
    localCenter α w (hasseQ k Q) = hasseQ k (localCenter α w Q) := by
  let base : Polynomial F →ₐ[F] Polynomial F := Polynomial.aeval (Polynomial.X + Polynomial.C α)
  let shX : LocalJet F →ₐ[F] LocalJet F := MvPolynomial.mapAlgHom (R := F) base
  let shY : LocalJet F →ₐ[Polynomial F] LocalJet F :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C w), MvPolynomial.X 1, MvPolynomial.X 2]
  have hlc : ∀ G : LocalJet F, localCenter α w G = shY (shX G) := fun _ => rfl
  have hshX_coeff : ∀ (G : LocalJet F) (m : Fin 3 →₀ ℕ), (shX G).coeff m = base (G.coeff m) := fun G m => by
    change (MvPolynomial.map base.toRingHom G).coeff m = _; exact MvPolynomial.coeff_map base.toRingHom G m
  have hshX_ZE : ∀ m ∈ (shX Q).support, m 1 = 0 ∧ m 2 = 0 := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hshX_coeff] at hm
    exact hQ m (MvPolynomial.mem_support_iff.mpr (fun h0 => hm (by rw [h0, map_zero])))
  have hshX_hasse : shX (hasseQ k Q) = hasseQ k (shX Q) := by
    apply MvPolynomial.ext; intro e
    rw [hshX_coeff, coeff_hasseQ, coeff_hasseQ, hshX_coeff, map_mul]
    congr 1; simp [base]
  rw [hlc, hlc, hshX_hasse]
  have hsub := hasseQ_subst_linear k (1 : Polynomial F) (Polynomial.C w) hshX_ZE
  dsimp only at hsub
  simp only [one_pow, map_one, one_mul] at hsub
  exact hsub.symm

end LocalAlg

/-! ### 3. `Source2` Operators (`sliceZE`, `hasseY`, `index2A`, `index2C`, `index2F`) -/

/-- Extract the `(Z^b * E^c)` slice of `P : Source2` as a `(Z, E)`-free element of `Source2`. -/
def sliceZE (b c : ℕ) (P : Source2) : Source2 :=
  ∑ m ∈ P.support.filter (fun m => m 1 = b ∧ m 2 = c),
    MvPolynomial.monomial (jetMon3 (m 0) 0 0) (P.coeff m)

/-- `Y`-Hasse derivative `∂_Y^{[k]}` on `Source2`. -/
def hasseY (k : ℕ) (Q : Source2) : Source2 :=
  ∑ m ∈ Q.support.filter (fun m => k ≤ m 0),
    MvPolynomial.monomial (jetMon3 (m 0 - k) (m 1) (m 2))
      (Polynomial.C (MvPolynomial.C (((m 0).choose k : ℕ) : L)) * Q.coeff m)

def index2A (θ : Source2) : Source2 := sliceZE 0 1 θ
def index2C (θ : Source2) : Source2 := sliceZE 2 0 θ
def index2F (i : ℕ) (θ : Source2) : Source2 :=
  hasseY i (index2A θ) + hasseY (i - 1) (index2C θ)

/-- Lift `Source2 →+* LocalJet SeedField` via `algebraMap SeedPoly SeedField`. -/
def toLocalSF : Source2 →+* LocalJet SeedField :=
  MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))

lemma coeff_sliceZE (b c : ℕ) (P : Source2) (e : Fin 3 →₀ ℕ) :
    (sliceZE b c P).coeff e =
      if e 1 = 0 ∧ e 2 = 0 then P.coeff (jetMon3 (e 0) b c) else 0 := by
  classical
  unfold sliceZE
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e 1 = 0 ∧ e 2 = 0
  · rw [if_pos he]
    set m0 : Fin 3 →₀ ℕ := jetMon3 (e 0) b c
    have hm0_eq : jetMon3 (m0 0) 0 0 = e := by
      ext j; fin_cases j <;> simp [m0, jetMon3, he.1, he.2]
    by_cases hmem : m0 ∈ P.support.filter (fun m => m 1 = b ∧ m 2 = c)
    · rw [Finset.sum_eq_single m0]
      · rw [if_pos hm0_eq]
      · intro m hm hne; rw [Finset.mem_filter] at hm; rw [if_neg]; intro heq; apply hne
        have h0 : m 0 = e 0 := by simpa [jetMon3] using congrArg (fun f => f 0) heq
        ext j; fin_cases j <;> simp [m0, jetMon3, h0, hm.2.1, hm.2.2]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hnz
        exact hmem (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hnz, by simp [m0, jetMon3_1, jetMon3_2]⟩)
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        rw [if_neg]; intro heq
        have h0 : m 0 = e 0 := by simpa [jetMon3_0] using congrArg (fun f => f 0) heq
        have hmeq : m = m0 := by ext j; fin_cases j <;> simp [m0, jetMon3_0, jetMon3_1, jetMon3_2, h0, hm'.2.1, hm'.2.2]
        exact hmem (hmeq ▸ hm)
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro heq; apply he
    exact ⟨by simpa [jetMon3] using (congrArg (fun f => f 1) heq).symm,
           by simpa [jetMon3] using (congrArg (fun f => f 2) heq).symm⟩

lemma coeff_hasseY (k : ℕ) (Q : Source2) (e : Fin 3 →₀ ℕ) :
    (hasseY k Q).coeff e =
      Polynomial.C (MvPolynomial.C (((e 0 + k).choose k : ℕ) : L)) *
        Q.coeff (jetMon3 (e 0 + k) (e 1) (e 2)) := by
  classical
  unfold hasseY
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  set m0 : Fin 3 →₀ ℕ := jetMon3 (e 0 + k) (e 1) (e 2)
  have hm0_eq : jetMon3 (m0 0 - k) (m0 1) (m0 2) = e := by
    ext j; fin_cases j <;> simp [m0, jetMon3]
  by_cases hmem : m0 ∈ Q.support.filter (fun m => k ≤ m 0)
  · rw [Finset.sum_eq_single m0]
    · rw [if_pos hm0_eq]; simp [m0, jetMon3]
    · intro m hm hne; rw [Finset.mem_filter] at hm; rw [if_neg]; intro heq; apply hne
      have h0 : m 0 - k = e 0 := by simpa [jetMon3] using congrArg (fun f => f 0) heq
      have h1 : m 1 = e 1 := by simpa [jetMon3] using congrArg (fun f => f 1) heq
      have h2 : m 2 = e 2 := by simpa [jetMon3] using congrArg (fun f => f 2) heq
      ext j; fin_cases j <;> [simp [m0, jetMon3]; simp [m0, jetMon3, h1]; simp [m0, jetMon3, h2]]
      omega
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, not_and, not_not] at hmem
      have h0 : Q.coeff m0 = 0 := by by_contra hnz; exact hmem hnz (by simp [m0, jetMon3])
      rw [h0, mul_zero]
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      rw [if_neg]; intro heq
      have h0 : m 0 - k = e 0 := by simpa [jetMon3_0] using congrArg (fun f => f 0) heq
      have h1 : m 1 = e 1 := by simpa [jetMon3_1] using congrArg (fun f => f 1) heq
      have h2 : m 2 = e 2 := by simpa [jetMon3_2] using congrArg (fun f => f 2) heq
      have hmeq : m = m0 := by
        ext j; fin_cases j <;> [simp [m0, jetMon3_0]; simp [m0, jetMon3_1, h1]; simp [m0, jetMon3_2, h2]]
        have := hm'.2; omega
      exact hmem (hmeq ▸ hm)

lemma toLocalSF_sliceZE (b c : ℕ) (P : Source2) :
    toLocalSF (sliceZE b c P) = sliceLocal b c (toLocalSF P) := by
  apply MvPolynomial.ext; intro e
  rw [toLocalSF, MvPolynomial.coeff_map, coeff_sliceZE, coeff_sliceLocal, MvPolynomial.coeff_map]
  split_ifs <;> simp

lemma toLocalSF_hasseY (k : ℕ) (Q : Source2) :
    toLocalSF (hasseY k Q) = hasseQ k (toLocalSF Q) := by
  apply MvPolynomial.ext; intro e
  rw [toLocalSF, MvPolynomial.coeff_map, coeff_hasseY, coeff_hasseQ, MvPolynomial.coeff_map, map_mul]
  congr 1
  simp [Polynomial.coe_mapRingHom]

lemma toLocalSF_index2A (θ : Source2) : toLocalSF (index2A θ) = localIndex2A (toLocalSF θ) :=
  toLocalSF_sliceZE 0 1 θ

lemma toLocalSF_index2C (θ : Source2) : toLocalSF (index2C θ) = localIndex2C (toLocalSF θ) :=
  toLocalSF_sliceZE 2 0 θ

lemma toLocalSF_index2F (i : ℕ) (θ : Source2) :
    toLocalSF (index2F i θ) = localIndex2F i (toLocalSF θ) := by
  rw [index2F, map_add, toLocalSF_hasseY, toLocalSF_hasseY, toLocalSF_index2A, toLocalSF_index2C]
  rfl

lemma isOnePole_sliceZE (b c : ℕ) {P : Source2} (hP : IsOnePole P) : IsOnePole (sliceZE b c P) := by
  intro e a s hnz
  change (((sliceZE b c P).coeff e).coeff a).coeff s ≠ 0 at hnz
  rw [coeff_sliceZE] at hnz
  split_ifs at hnz with he
  · exact hP (jetMon3 (e 0) b c) a s hnz
  · simp at hnz

lemma isOnePole_hasseY (k : ℕ) {Q : Source2} (hQ : IsOnePole Q) : IsOnePole (hasseY k Q) := by
  intro e a s hnz
  change (((hasseY k Q).coeff e).coeff a).coeff s ≠ 0 at hnz
  rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hnz
  exact hQ (jetMon3 (e 0 + k) (e 1) (e 2)) a s (right_ne_zero_of_mul hnz)

lemma isOnePole_index2A {θ : Source2} (hθ : IsOnePole θ) : IsOnePole (index2A θ) :=
  isOnePole_sliceZE 0 1 hθ

lemma isOnePole_index2F (i : ℕ) {θ : Source2} (hθ : IsOnePole θ) : IsOnePole (index2F i θ) :=
  isOnePole_add (isOnePole_hasseY i (isOnePole_sliceZE 0 1 hθ))
    (isOnePole_hasseY (i - 1) (isOnePole_sliceZE 2 0 hθ))

lemma index2A_support_bound {d a : ℕ} {θ : Source2}
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0) :
    ∀ e b s, coeffAt2 (index2A θ) e b s ≠ 0 → e 0 ≤ d - 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ s 0 ≤ a := by
  intro e b s hnz
  change (((index2A θ).coeff e).coeff b).coeff s ≠ 0 at hnz
  rw [index2A, coeff_sliceZE] at hnz
  split_ifs at hnz with he
  · have hmem : TriSupport d 2 2 1 (jetMon3 (e 0) 0 1) ∧ RectParam a 0 s := by
      by_contra hnt; exact hnz (hθ_rect (jetMon3 (e 0) 0 1) b s hnt)
    have hD := hmem.1.1
    simp [jetMon3] at hD
    exact ⟨by omega, he.1, he.2, hmem.2.1⟩
  · simp at hnz

lemma index2F_support_bound {d a : ℕ} (i : ℕ) {θ : Source2}
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0) :
    ∀ e b s, coeffAt2 (index2F i θ) e b s ≠ 0 → e 0 ≤ d ∧ e 1 = 0 ∧ e 2 = 0 ∧ s 0 ≤ a := by
  intro e b s hnz
  change (((index2F i θ).coeff e).coeff b).coeff s ≠ 0 at hnz
  rw [index2F, MvPolynomial.coeff_add, Polynomial.coeff_add, MvPolynomial.coeff_add] at hnz
  have hor : (((hasseY i (index2A θ)).coeff e).coeff b).coeff s ≠ 0 ∨
      (((hasseY (i - 1) (index2C θ)).coeff e).coeff b).coeff s ≠ 0 := by
    by_contra hboth; push_neg at hboth; rw [hboth.1, hboth.2, add_zero] at hnz; exact hnz rfl
  rcases hor with h1 | h2
  · rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h1
    have h1' := right_ne_zero_of_mul h1
    rw [index2A, coeff_sliceZE] at h1'
    simp only [jetMon3_0, jetMon3_1, jetMon3_2] at h1'
    split_ifs at h1' with he
    · have hmem : TriSupport d 2 2 1 (jetMon3 (e 0 + i) 0 1) ∧ RectParam a 0 s := by
        by_contra hnt; exact h1' (hθ_rect _ b s hnt)
      have hD := hmem.1.1; simp [jetMon3_0, jetMon3_1, jetMon3_2] at hD
      exact ⟨by omega, he.1, he.2, hmem.2.1⟩
    · simp at h1'
  · rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h2
    have h2' := right_ne_zero_of_mul h2
    rw [index2C, coeff_sliceZE] at h2'
    simp only [jetMon3_0, jetMon3_1, jetMon3_2] at h2'
    split_ifs at h2' with he
    · have hmem : TriSupport d 2 2 1 (jetMon3 (e 0 + (i - 1)) 2 0) ∧ RectParam a 0 s := by
        by_contra hnt; exact h2' (hθ_rect _ b s hnt)
      have hD := hmem.1.1; simp [jetMon3_0, jetMon3_1, jetMon3_2] at hD
      exact ⟨by omega, he.1, he.2, hmem.2.1⟩
    · simp at h2'

/-- If `θ` has `h = 1` (i.e. `(exactCaps k θ).2.2.1 = 1` and `θ ∈ TriRectAmbient d 2 2 1 a 0`),
then `index2A θ ≠ 0`! -/
lemma index2A_ne_zero {d a k : ℕ} {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0) (hh1 : (exactCaps k θ).2.2.1 = 1) :
    index2A θ ≠ 0 := by
  have hP5_ne : toPoly5 θ ≠ 0 := toPoly5_ne_zero hθ1 hθne
  have hP5_nonempty : (toPoly5 θ).support.Nonempty := MvPolynomial.support_nonempty.mpr hP5_ne
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 2)
  have hm2 : m0 2 = 1 := by
    have : (exactCaps k θ).2.2.1 = (toPoly5 θ).support.sup (fun u : Fin 5 →₀ ℕ => u 2) := rfl
    rw [Finset.sup'_eq_sup hP5_nonempty, ← this, hh1] at hmax
    exact hmax.symm
  have hnz : coeffAt2 θ (jetMon3 (m0 0) (m0 1) (m0 2)) (m0 4) (Finsupp.single 0 (m0 3)) ≠ 0 := by
    rw [← coeff_toPoly5 hθ1]; exact MvPolynomial.mem_support_iff.mp hm0
  have hmem : TriSupport d 2 2 1 (jetMon3 (m0 0) (m0 1) (m0 2)) ∧ RectParam a 0 (Finsupp.single 0 (m0 3)) := by
    by_contra hnt; exact hnz (hθ_rect _ _ _ hnt)
  have hr2 := hmem.1.2.2.2
  simp [jetMon3, hm2] at hr2
  have hm1 : m0 1 = 0 := by omega
  intro hzero
  have hc := congrArg (fun Q : Source2 => ((Q.coeff (jetMon3 (m0 0) 0 0)).coeff (m0 4)).coeff (Finsupp.single 0 (m0 3))) hzero
  rw [index2A, coeff_sliceZE] at hc
  simp only [jetMon3_0, jetMon3_1, jetMon3_2, and_self, ↓reduceIte, MvPolynomial.coeff_zero,
    Polynomial.coeff_zero] at hc
  rw [hm1, hm2] at hnz
  exact hnz hc

/-- Weight bound for `index2A θ` (and `k ≤ H + 2` when `index2A θ ≠ 0`). -/
lemma index2A_weight_bound {k H : ℕ} {θ : Source2} (hθ1 : IsOnePole θ)
    (hθ_wt : ∀ m0 ∈ (toPoly5 θ).support, m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H)
    (hk2 : 2 ≤ k) :
    (∀ e b s, coeffAt2 (index2A θ) e b s ≠ 0 → b + k * e 0 + k ≤ H + 2) := by
  intro e b s hnz
  change (((index2A θ).coeff e).coeff b).coeff s ≠ 0 at hnz
  rw [index2A, coeff_sliceZE] at hnz
  split_ifs at hnz with he
  · have hs1 := hθ1 (jetMon3 (e 0) 0 1) b s hnz
    let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, 0, 1, s 0, b]
    have hm0 : m0 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he' : jetMon3 (m0 0) (m0 1) (m0 2) = jetMon3 (e 0) 0 1 := by ext j; fin_cases j <;> simp [m0, jetMon3]
      have hs' : Finsupp.single (0 : Fin 2) (m0 3) = s := by
        ext j; match j with | 0 => simp [m0] | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he', hs']; exact hnz
    have hbd := hθ_wt m0 hm0
    have h0 : m0 0 = e 0 := by simp [m0]
    have h1 : m0 1 = 0 := by simp [m0]
    have h2 : m0 2 = 1 := by simp [m0]
    have h4 : m0 4 = b := by simp [m0]
    rw [h0, h1, h2, h4] at hbd
    have hmul : k * (e 0 + 0 + 1) = k * e 0 + k := by ring
    rw [hmul] at hbd; omega
  · simp at hnz

/-- Weight bound for `index2F i θ` (`1 ≤ i`): every nonzero term has `b + k * e 0 + (i + 1) * k ≤ H + 2`. -/
lemma index2F_weight_bound {k H i : ℕ} {θ : Source2} (hi : 1 ≤ i) (hθ1 : IsOnePole θ)
    (hθ_wt : ∀ m0 ∈ (toPoly5 θ).support, m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H)
    (hk2 : 2 ≤ k) :
    ∀ e b s, coeffAt2 (index2F i θ) e b s ≠ 0 → b + k * e 0 + (i + 1) * k ≤ H + 2 := by
  intro e b s hnz
  change (((index2F i θ).coeff e).coeff b).coeff s ≠ 0 at hnz
  rw [index2F, MvPolynomial.coeff_add, Polynomial.coeff_add, MvPolynomial.coeff_add] at hnz
  have hor : (((hasseY i (index2A θ)).coeff e).coeff b).coeff s ≠ 0 ∨
      (((hasseY (i - 1) (index2C θ)).coeff e).coeff b).coeff s ≠ 0 := by
    by_contra hboth; push_neg at hboth; rw [hboth.1, hboth.2, add_zero] at hnz; exact hnz rfl
  rcases hor with h1 | h2
  · rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h1
    have h1' := right_ne_zero_of_mul h1
    have hbd := index2A_weight_bound hθ1 hθ_wt hk2 (jetMon3 (e 0 + i) (e 1) (e 2)) b s h1'
    rw [jetMon3_0] at hbd
    have : k * (e 0 + i) + k = k * e 0 + (i + 1) * k := by ring
    omega
  · rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h2
    have h2' := right_ne_zero_of_mul h2
    rw [index2C, coeff_sliceZE] at h2'
    simp only [jetMon3_0, jetMon3_1, jetMon3_2] at h2'
    split_ifs at h2' with he
    · have hs1 := hθ1 (jetMon3 (e 0 + (i - 1)) 2 0) b s h2'
      let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0 + (i - 1), 2, 0, s 0, b]
      have hm0 : m0 ∈ (toPoly5 θ).support := by
        rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
        have he' : jetMon3 (m0 0) (m0 1) (m0 2) = jetMon3 (e 0 + (i - 1)) 2 0 := by ext j; fin_cases j <;> simp [m0, jetMon3]
        have hs' : Finsupp.single (0 : Fin 2) (m0 3) = s := by
          ext j; match j with | 0 => simp [m0] | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
        rw [he', hs']; exact h2'
      have hbd := hθ_wt m0 hm0
      have h0 : m0 0 = e 0 + (i - 1) := by simp [m0]
      have h1 : m0 1 = 2 := by simp [m0]
      have h2'' : m0 2 = 0 := by simp [m0]
      have h4 : m0 4 = b := by simp [m0]
      rw [h0, h1, h2'', h4] at hbd
      have hmul : k * (e 0 + (i - 1) + 2 + 0) = k * e 0 + (i + 1) * k := by
        have : e 0 + (i - 1) + 2 + 0 = e 0 + (i + 1) := by omega
        rw [this]; ring
      rw [hmul] at hbd; omega
    · simp at h2'

/-- Degree bound for evaluating any `(Z, E)`-free `Q : Source2` at `(z, S)` with `natDegree (liftPoly S) ≤ k`. -/
lemma evalAt2_natDegree_le_of_ZE_free {k W : ℕ} {Q : Source2}
    (hZE : ∀ e b s, coeffAt2 Q e b s ≠ 0 → e 1 = 0 ∧ e 2 = 0 ∧ b + k * e 0 ≤ W)
    (z : K) (S : Polynomial K) (hS : (liftPoly S).natDegree ≤ k) :
    (evalAt2 Q z S).natDegree ≤ W := by
  classical
  have hdef : evalAt2 Q z S = ∑ e ∈ Q.support,
      ((Q.coeff e).map (evalSeedAt z)) * (liftPoly S) ^ (e 0) := by
    unfold evalAt2
    change MvPolynomial.eval₂ _ _ Q = _
    rw [MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    have h0 := hZE e b s (MvPolynomial.mem_support_iff.mp hs)
    rw [Fin.prod_univ_three]
    simp [h0.1, h0.2.1]
  rw [hdef]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  by_cases hterm : ((Q.coeff e).map (evalSeedAt z)) * (liftPoly S) ^ (e 0) = 0
  · rw [hterm, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have h1 := left_ne_zero_of_mul hterm
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hdeg_c : ((Q.coeff e).map (evalSeedAt z)).natDegree + k * e 0 ≤ W := by
      set d0 := ((Q.coeff e).map (evalSeedAt z)).natDegree
      have hlc : ((Q.coeff e).map (evalSeedAt z)).coeff d0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h1
      rw [Polynomial.coeff_map] at hlc
      have hne_c : (Q.coeff e).coeff d0 ≠ 0 := fun h0 => hlc (by rw [h0, map_zero])
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne_c
      exact (hZE e d0 s (MvPolynomial.mem_support_iff.mp hs)).2.2
    have hdeg_S : ((liftPoly S) ^ (e 0)).natDegree ≤ k * e 0 := by
      calc ((liftPoly S) ^ (e 0)).natDegree ≤ e 0 * (liftPoly S).natDegree := Polynomial.natDegree_pow_le
        _ ≤ e 0 * k := Nat.mul_le_mul_left (e 0) hS
        _ = k * e 0 := mul_comm _ _
    omega

/-! ### 4. Ordinary-Node and Marked-Root Local Divisibility for `index2A` and `index2F` -/

private def fwdToShearSF : LocalJet SeedField →ₐ[Polynomial SeedField] LocalJet SeedField :=
  MvPolynomial.aeval
    ![MvPolynomial.X 1 - MvPolynomial.C Polynomial.X * MvPolynomial.X 2 +
        MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0,
      MvPolynomial.X 2 - MvPolynomial.C Polynomial.X * MvPolynomial.X 0,
      MvPolynomial.X 0]

private def shearToFwdSF : LocalJet SeedField →ₐ[Polynomial SeedField] LocalJet SeedField :=
  MvPolynomial.aeval
    ![MvPolynomial.X 2,
      MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1,
      MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2]

private lemma shearToFwdSF_fwdToShearSF (P : LocalJet SeedField) :
    shearToFwdSF (fwdToShearSF P) = P := by
  have hhom : shearToFwdSF.comp fwdToShearSF = AlgHom.id (Polynomial SeedField) (LocalJet SeedField) := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [fwdToShearSF, shearToFwdSF]; ring
    · simp [fwdToShearSF, shearToFwdSF]
    · simp [fwdToShearSF, shearToFwdSF]
  exact AlgHom.congr_fun hhom P

private lemma fwdToShearSF_comp_fwdLocal (P : LocalJet SeedField) :
    fwdToShearSF (fwdLocal SeedField 1 0 P) = localShear SeedField P := by
  have hhom : fwdToShearSF.comp (fwdLocal SeedField 1 0) = localShear SeedField := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j
    · simp [fwdToShearSF, fwdLocal, localShear]; ring
    · simp [fwdToShearSF, fwdLocal, localShear]; ring
    · have h0 : hasse2 (0 : Polynomial SeedField) = 0 := by simpa using hasse2_C (0 : SeedField)
      simp [fwdToShearSF, fwdLocal, localShear, hasse2_X, h0]
  exact AlgHom.congr_fun hhom P

private lemma forward2Gen_C (H : Polynomial L) (lift : Polynomial SeedField) (f : Polynomial SeedPoly) :
    forward2Gen H lift (MvPolynomial.C f) = MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
  unfold forward2Gen; exact MvPolynomial.eval₂Hom_C _ _ f

private lemma forward2Gen_X (H : Polynomial L) (lift : Polynomial SeedField) (j : Fin 3) :
    let h := H.map (algebraMap L SeedField)
    forward2Gen H lift (MvPolynomial.X j) =
      ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
        MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
          MvPolynomial.C lift.derivative,
        MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j := by
  unfold forward2Gen; exact MvPolynomial.eval₂Hom_X' _ _ j

private lemma shX_comp_forward2Gen_ord (α w : L) (P : Source2) :
    let αS := algebraMap L SeedField α
    let wS := algebraMap L SeedField w
    let shX : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
      MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C αS))
    shX (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) P) =
      fwdLocal SeedField 1 0 (localCenter αS wS (toLocalSF P)) := by
  dsimp only
  set αS := algebraMap L SeedField α
  set wS := algebraMap L SeedField w
  let shX : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
    MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C αS))
  have hhom : shX.toRingHom.comp (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS)).toRingHom =
      (fwdLocal SeedField 1 0).toRingHom.comp ((localCenter αS wS).toRingHom.comp toLocalSF) := by
    apply MvPolynomial.ringHom_ext
    · intro f
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, toLocalSF,
        MvPolynomial.map_C]
      rw [forward2Gen_C]
      simp [shX, localCenter, fwdLocal]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, toLocalSF,
        MvPolynomial.map_X]
      rw [forward2Gen_X]
      have hH : ((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField) =
          Polynomial.X - Polynomial.C αS := by simp [αS]
      have hH' : (Polynomial.X - Polynomial.C αS).derivative = 1 := by simp
      have hH2 : hasse2 (Polynomial.X - Polynomial.C αS) = 0 := by
        rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
      have hw' : (Polynomial.C wS).derivative = 0 := Polynomial.derivative_C
      have hw2 : hasse2 (Polynomial.C wS) = 0 := hasse2_C wS
      have h02 : hasse2 (0 : Polynomial SeedField) = 0 := by simpa using hasse2_C (0 : SeedField)
      fin_cases j
      · dsimp only; rw [hH]; simp [shX, localCenter, fwdLocal]
      · dsimp only; rw [hH, hH', hw']; simp [shX, localCenter, fwdLocal]
      · dsimp only; rw [hH, hH', hH2, hw2]; simp [shX, localCenter, fwdLocal, hasse2_X, h02]
  exact RingHom.congr_fun hhom P

private lemma localCenter_preserves_index2 {d a : ℕ} {θ : Source2} (αS wS : SeedField)
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0) :
    ∀ m ∈ (localCenter αS wS (toLocalSF θ)).support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1 := by
  have hto : ∀ m ∈ (toLocalSF θ).support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1 := by
    intro m hm
    rw [toLocalSF, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
    have hne : θ.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr hne
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    have hmem : TriSupport d 2 2 1 m ∧ RectParam a 0 s := by
      by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (hθ_rect m b s hnt)
    exact ⟨hmem.1.2.2.2, hmem.1.2.2.1⟩
  intro u hu
  rw [MvPolynomial.as_sum (toLocalSF θ), map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hu
  obtain ⟨m, hm, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hmP := hto m hm
  have hlc : localCenter αS wS (MvPolynomial.monomial m ((toLocalSF θ).coeff m)) =
      ∑ r ∈ Finset.range (m 0 + 1),
        MvPolynomial.monomial (jetMon3 r (m 1) (m 2))
          (Polynomial.aeval (Polynomial.X + Polynomial.C αS) ((toLocalSF θ).coeff m) *
            Polynomial.C (wS ^ (m 0 - r) * (((m 0).choose r : ℕ) : SeedField))) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp only [localCenter, AlgHom.comp_apply, AlgHom.coe_restrictScalars', map_mul, map_pow,
      MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      AlgHom.coe_toRingHom, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp only [jetMon3_0, jetMon3_1, jetMon3_2, map_mul, map_pow,
      show (((m 0).choose r : ℕ) : LocalJet SeedField) =
        MvPolynomial.C (Polynomial.C (((m 0).choose r : ℕ) : SeedField)) by simp]
    ring
  rw [hlc, MvPolynomial.coeff_sum] at hnz
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [MvPolynomial.coeff_monomial] at hr
  split_ifs at hr with heq
  · subst heq; simpa [jetMon3_1, jetMon3_2] using hmP
  · exact absurd rfl hr

/-- **Ordinary-Node Divisibility for `index2F i θ` (`(X - α)^{ψ(v - i)} ∣ fwd(index2F i θ)`):** -/
theorem index2_ord_dvd_F {d a i : ℕ} (hi : 1 ≤ i) {θ : Source2}
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0) (α w : L) :
    let v := localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ psiIndex2 v i) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (index2F i θ) := by
  dsimp only
  set v := localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ
  set αS := algebraMap L SeedField α
  set wS := algebraMap L SeedField w
  by_cases hθ0 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) θ = 0
  · have hv0 : v = 0 := by dsimp only [v]; unfold localVal; rw [dif_pos hθ0]
    have hpsi0 : psiIndex2 v i = 0 := by rw [hv0]; unfold psiIndex2; omega
    rw [hpsi0, pow_zero, map_one]; exact one_dvd _
  · have hv_dvd : (MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ v) : LocalJet SeedField) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) θ :=
      (t_pow_dvd_forward2Gen_iff α 1 (Polynomial.C wS) θ hθ0 v).mpr le_rfl
    let shX : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
      MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C αS))
    let shXInv : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
      MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X - Polynomial.C αS))
    have hshX_inv : ∀ Q : LocalJet SeedField, shXInv (shX Q) = Q := by
      intro Q; apply MvPolynomial.ext; intro m
      have hc : (shXInv (shX Q)).coeff m =
          Polynomial.aeval (Polynomial.X - Polynomial.C αS) (Polynomial.aeval (Polynomial.X + Polynomial.C αS) (Q.coeff m)) := by
        change (MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C αS)).toRingHom
          (MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C αS)).toRingHom Q)).coeff m = _
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]; rfl
      rw [hc]
      induction (Q.coeff m) using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => simp [hp1, hp2]
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    have hshX_t : ∀ k, shX (MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ k)) =
        MvPolynomial.C (Polynomial.X ^ k) := fun k => by simp [shX]
    have hshXInv_t : ∀ k, shXInv (MvPolynomial.C (Polynomial.X ^ k)) =
        MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ k) := fun k => by simp [shXInv]
    set P := localCenter αS wS (toLocalSF θ)
    have hP_shear_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet SeedField) ∣ localShear SeedField P := by
      have h1 := map_dvd shX hv_dvd
      rw [hshX_t, shX_comp_forward2Gen_ord] at h1
      have h2 := map_dvd fwdToShearSF h1
      simpa [fwdToShearSF_comp_fwdLocal] using h2
    have hF_shear_dvd := localIndex2F_ord_dvd (localCenter_preserves_index2 αS wS hθ_rect) hi hP_shear_dvd
    have hF_comm : localIndex2F i P = localCenter αS wS (toLocalSF (index2F i θ)) := by
      rw [toLocalSF_index2F, localIndex2F, localIndex2F, map_add,
        localIndex2A, localIndex2A, localIndex2C, localIndex2C,
        ← localCenter_comm_sliceLocal, ← localCenter_comm_sliceLocal,
        localCenter_comm_hasseQ αS wS i (fun m hm => sliceLocal_ZE_free 0 1 _ hm),
        localCenter_comm_hasseQ αS wS (i - 1) (fun m hm => sliceLocal_ZE_free 2 0 _ hm)]
    rw [hF_comm, ← fwdToShearSF_comp_fwdLocal, ← shX_comp_forward2Gen_ord] at hF_shear_dvd
    have hback1 := map_dvd shearToFwdSF hF_shear_dvd
    rw [shearToFwdSF_fwdToShearSF, show shearToFwdSF (MvPolynomial.C (Polynomial.X ^ psiIndex2 v i)) =
      MvPolynomial.C (Polynomial.X ^ psiIndex2 v i) by simp [shearToFwdSF]] at hback1
    have hback2 := map_dvd shXInv hback1
    rw [hshXInv_t, hshX_inv] at hback2
    exact hback2

/-- **Ordinary-Node Divisibility for `index2A θ` (`(X - α)^{v - 1} ∣ fwd(index2A θ)`):** -/
theorem index2_ord_dvd_A {d a : ℕ} {θ : Source2}
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0) (α w : L) :
    let v := localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (v - 1)) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C (algebraMap L SeedField w)) (index2A θ) := by
  dsimp only
  set v := localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ
  set αS := algebraMap L SeedField α
  set wS := algebraMap L SeedField w
  by_cases hθ0 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) θ = 0
  · have hv0 : v = 0 := by dsimp only [v]; unfold localVal; rw [dif_pos hθ0]
    rw [hv0, Nat.zero_sub, pow_zero, map_one]; exact one_dvd _
  · have hv_dvd : (MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ v) : LocalJet SeedField) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) θ :=
      (t_pow_dvd_forward2Gen_iff α 1 (Polynomial.C wS) θ hθ0 v).mpr le_rfl
    let shX : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
      MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C αS))
    let shXInv : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
      MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X - Polynomial.C αS))
    have hshX_inv : ∀ Q : LocalJet SeedField, shXInv (shX Q) = Q := by
      intro Q; apply MvPolynomial.ext; intro m
      have hc : (shXInv (shX Q)).coeff m =
          Polynomial.aeval (Polynomial.X - Polynomial.C αS) (Polynomial.aeval (Polynomial.X + Polynomial.C αS) (Q.coeff m)) := by
        change (MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C αS)).toRingHom
          (MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C αS)).toRingHom Q)).coeff m = _
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]; rfl
      rw [hc]
      induction (Q.coeff m) using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => simp [hp1, hp2]
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    set P := localCenter αS wS (toLocalSF θ)
    have hP_shear_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet SeedField) ∣ localShear SeedField P := by
      have h1 := map_dvd shX hv_dvd
      rw [show shX (MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ v)) = MvPolynomial.C (Polynomial.X ^ v) by simp [shX],
        shX_comp_forward2Gen_ord] at h1
      have h2 := map_dvd fwdToShearSF h1
      simpa [fwdToShearSF_comp_fwdLocal] using h2
    have hA_shear_dvd := localIndex2A_ord_dvd (localCenter_preserves_index2 αS wS hθ_rect) hP_shear_dvd
    have hA_comm : localIndex2A P = localCenter αS wS (toLocalSF (index2A θ)) := by
      rw [toLocalSF_index2A, localIndex2A, localIndex2A, localCenter_comm_sliceLocal]
    rw [hA_comm, ← fwdToShearSF_comp_fwdLocal, ← shX_comp_forward2Gen_ord] at hA_shear_dvd
    have hback1 := map_dvd shearToFwdSF hA_shear_dvd
    rw [shearToFwdSF_fwdToShearSF, show shearToFwdSF (MvPolynomial.C (Polynomial.X ^ (v - 1))) =
      MvPolynomial.C (Polynomial.X ^ (v - 1)) by simp [shearToFwdSF]] at hback1
    have hback2 := map_dvd shXInv hback1
    rw [show shXInv (MvPolynomial.C (Polynomial.X ^ (v - 1))) =
        MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ (v - 1)) by simp [shXInv], hshX_inv] at hback2
    exact hback2

/-- **Unmatched Divisibility when `index2F i θ = 0` (`(X - α) ∣ evalAt2 (index2A θ) z S` for EVERY `(z, S)`):** -/
theorem index2_ord_dvd_A_unmatched {d a i : ℕ} (hi : 1 ≤ i) (hd : d ≤ i + 3)
    {θ : Source2} (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0)
    (hF0 : index2F i θ = 0)
    (hchar : (((i + 2).choose i : ℕ) : L) ≠ 0)
    (α w : L) (hv_ge : i + 2 ≤ localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ)
    (z : K) (S : Polynomial K) :
    (Polynomial.X - Polynomial.C α) ∣ evalAt2 (index2A θ) z S := by
  set v := localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ
  set αS := algebraMap L SeedField α
  set wS := algebraMap L SeedField w
  have hθne_fwd : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) θ ≠ 0 := by
    intro h0; have hv0 : v = 0 := by dsimp only [v]; unfold localVal; rw [dif_pos h0]
    omega
  have hv_dvd : (MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ v) : LocalJet SeedField) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C wS) θ :=
    (t_pow_dvd_forward2Gen_iff α 1 (Polynomial.C wS) θ hθne_fwd v).mpr le_rfl
  let shX : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
    MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X + Polynomial.C αS))
  let shXInv : LocalJet SeedField →ₐ[SeedField] LocalJet SeedField :=
    MvPolynomial.mapAlgHom (Polynomial.aeval (Polynomial.X - Polynomial.C αS))
  set P := localCenter αS wS (toLocalSF θ)
  have hP_shear_dvd : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet SeedField) ∣ localShear SeedField P := by
    have h1 := map_dvd shX hv_dvd
    rw [show shX (MvPolynomial.C ((Polynomial.X - Polynomial.C αS) ^ v)) = MvPolynomial.C (Polynomial.X ^ v) by simp [shX],
      shX_comp_forward2Gen_ord] at h1
    have h2 := map_dvd fwdToShearSF h1
    simpa [fwdToShearSF_comp_fwdLocal] using h2
  have hFP0 : localIndex2F i P = 0 := by
    have hF_comm : localIndex2F i P = localCenter αS wS (toLocalSF (index2F i θ)) := by
      rw [toLocalSF_index2F, localIndex2F, localIndex2F, map_add,
        localIndex2A, localIndex2A, localIndex2C, localIndex2C,
        ← localCenter_comm_sliceLocal, ← localCenter_comm_sliceLocal,
        localCenter_comm_hasseQ αS wS i (fun m hm => sliceLocal_ZE_free 0 1 _ hm),
        localCenter_comm_hasseQ αS wS (i - 1) (fun m hm => sliceLocal_ZE_free 2 0 _ hm)]
    rw [hF_comm, hF0, map_zero, map_zero]
  have hdegA : ∀ m ∈ (localIndex2A P).support, m 0 ≤ i + 2 := by
    intro m hm
    have hA_comm : localIndex2A P = localCenter αS wS (toLocalSF (index2A θ)) := by
      rw [toLocalSF_index2A, localIndex2A, localIndex2A, localCenter_comm_sliceLocal]
    rw [hA_comm, MvPolynomial.as_sum (toLocalSF (index2A θ)), map_sum,
      MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨u, hu, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hu0 : u 0 ≤ d - 1 := by
      rw [toLocalSF, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hu
      have hne : (index2A θ).coeff u ≠ 0 := fun h0 => hu (by rw [h0, map_zero])
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr hne
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
      exact (index2A_support_bound hθ_rect u b s (MvPolynomial.mem_support_iff.mp hs)).1
    have hlc : localCenter αS wS (MvPolynomial.monomial u ((toLocalSF (index2A θ)).coeff u)) =
        ∑ r ∈ Finset.range (u 0 + 1),
          MvPolynomial.monomial (jetMon3 r (u 1) (u 2))
            (Polynomial.aeval (Polynomial.X + Polynomial.C αS) ((toLocalSF (index2A θ)).coeff u) *
              Polynomial.C (wS ^ (u 0 - r) * (((u 0).choose r : ℕ) : SeedField))) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp only [localCenter, AlgHom.comp_apply, AlgHom.coe_restrictScalars', map_mul, map_pow,
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        AlgHom.coe_toRingHom, add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp only [jetMon3_0, jetMon3_1, jetMon3_2, map_mul, map_pow,
        show (((u 0).choose r : ℕ) : LocalJet SeedField) =
          MvPolynomial.C (Polynomial.C (((u 0).choose r : ℕ) : SeedField)) by simp]
      ring
    rw [hlc, MvPolynomial.coeff_sum] at hnz
    obtain ⟨r, hr, hrnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [MvPolynomial.coeff_monomial] at hrnz
    split_ifs at hrnz with heq
    · subst heq; rw [Finset.mem_range] at hr; simp [jetMon3_0]; omega
    · exact absurd rfl hrnz
  have hcharSF : (((i + 2).choose i : ℕ) : SeedField) ≠ 0 := by
    rw [show (((i + 2).choose i : ℕ) : SeedField) = algebraMap L SeedField (((i + 2).choose i : ℕ) : L) by simp]
    exact fun h0 => hchar ((algebraMap L SeedField).injective (h0.trans (map_zero _).symm))
  have hXdvd := localIndex2A_dvd_X_of_F_eq_zero (localCenter_preserves_index2 αS wS hθ_rect)
    hi hP_shear_dvd hFP0 hdegA hv_ge hcharSF
  -- Un-center `localCenter (-αS) (-wS)` (invert `localCenter αS wS`) to get `(X - αS) ∣ toLocalSF (index2A θ)`!
  have hA_comm : localIndex2A P = localCenter αS wS (toLocalSF (index2A θ)) := by
    rw [toLocalSF_index2A, localIndex2A, localIndex2A, localCenter_comm_sliceLocal]
  rw [hA_comm] at hXdvd
  have hinv_lc : localCenter (-αS) (-wS) (localCenter αS wS (toLocalSF (index2A θ))) = toLocalSF (index2A θ) := by
    have hrh : (localCenter (-αS) (-wS)).toRingHom.comp (localCenter αS wS).toRingHom =
        RingHom.id (LocalJet SeedField) := by
      apply MvPolynomial.ringHom_ext
      · intro f
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.id_apply,
          localCenter, AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
          MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        congr 1
        induction f using Polynomial.induction_on' with
        | add p1 p2 hp1 hp2 => rw [map_add, map_add, hp1, hp2]
        | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
      · intro j; fin_cases j <;> simp [localCenter]
    exact RingHom.congr_fun hrh (toLocalSF (index2A θ))
  have hdvd_SF : (MvPolynomial.C (Polynomial.X - Polynomial.C αS) : LocalJet SeedField) ∣
      toLocalSF (index2A θ) := by
    have h1 := map_dvd (localCenter (-αS) (-wS)) hXdvd
    rw [hinv_lc] at h1
    simpa [localCenter, sub_eq_add_neg] using h1
  -- Every coefficient `(index2A θ).coeff e` vanishes at `X = α`, hence `evalAt2 (index2A θ) z S` vanishes at `α`!
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hcoeff_root : ∀ e : Fin 3 →₀ ℕ, (((index2A θ).coeff e).map (evalSeedAt z)).eval α = 0 := by
    intro e
    obtain ⟨G, hG⟩ := hdvd_SF
    have hc := congrArg (fun Q : LocalJet SeedField => Q.coeff e) hG
    rw [toLocalSF, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, MvPolynomial.coeff_C_mul] at hc
    have hrootSF : (((index2A θ).coeff e).map (algebraMap SeedPoly SeedField)).eval αS = 0 := by
      rw [hc, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
    have hrootSP : ((index2A θ).coeff e).eval (MvPolynomial.C α) = 0 := by
      apply IsFractionRing.injective SeedPoly SeedField
      rw [map_zero, ← Polynomial.eval_map_apply]
      have hmap : algebraMap SeedPoly SeedField (MvPolynomial.C α) = αS := rfl
      rw [hmap]; exact hrootSF
    have hev := congrArg (evalSeedAt z) hrootSP
    rw [map_zero, ← Polynomial.eval_map_apply] at hev
    simpa [evalSeedAt] using hev
  have hev_def : evalAt2 (index2A θ) z S =
      MvPolynomial.eval₂ (Polynomial.mapRingHom (evalSeedAt z))
        ![liftPoly S, (liftPoly S).derivative, hasse2 (liftPoly S)] (index2A θ) := rfl
  rw [hev_def, MvPolynomial.eval₂_eq']
  change Polynomial.evalRingHom α _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  change Polynomial.eval α _ = 0
  rw [Polynomial.eval_mul, Polynomial.coe_mapRingHom, hcoeff_root e, zero_mul]

/-- **Marked-Root Pole Divisibility for `index2A θ` and `index2F i θ`:** -/
theorem index2_pole_dvd {d a i : ℕ} (hi : 1 ≤ i) {θ : Source2}
    (hθ_rect : θ ∈ TriRectAmbient d 2 2 1 a 0)
    (α : L) (e : ℕ) (lift : Polynomial SeedField) :
    let ν := localVal α e lift θ
    let t := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    (MvPolynomial.C (t ^ (ν - e)) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (index2A θ) ∧
    (MvPolynomial.C (t ^ (ν - (i + 1) * e)) : RawSource2) ∣
      forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (index2F i θ) := by
  dsimp only
  set ν := localVal α e lift θ
  set αS := algebraMap L SeedField α
  set t : Polynomial SeedField := Polynomial.X - Polynomial.C αS
  set F : LocalJet SeedField := forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift θ
  by_cases hF0 : F = 0
  · have hν0 : ν = 0 := by dsimp only [ν]; unfold localVal; rw [dif_pos hF0]
    rw [hν0, Nat.zero_sub, Nat.zero_sub, pow_zero, map_one]
    exact ⟨one_dvd _, one_dvd _⟩
  · have hν_dvd : (MvPolynomial.C (t ^ ν) : LocalJet SeedField) ∣ F :=
      (t_pow_dvd_forward2Gen_iff α e lift θ hF0 ν).mpr le_rfl
    -- Rewrite `F = fwdRaw (toLocalSF θ)` via `decomp_index2`!
    have hto_rect : ∀ m ∈ (toLocalSF θ).support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1 := by
      intro m hm
      rw [toLocalSF, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
      have hne : θ.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr hne
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
      have hmem : TriSupport d 2 2 1 m ∧ RectParam a 0 s := by
        by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (hθ_rect m b s hnt)
      exact ⟨hmem.1.2.2.2, hmem.1.2.2.1⟩
    let fwd : LocalJet SeedField →ₐ[Polynomial SeedField] LocalJet SeedField :=
      MvPolynomial.aeval
        ![MvPolynomial.C (t ^ e) * MvPolynomial.X 0 + MvPolynomial.C lift,
          MvPolynomial.C (t ^ e) * MvPolynomial.X 1 + MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative,
          MvPolynomial.C (t ^ e) * MvPolynomial.X 2 + MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 (t ^ e)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)]
    have hfwd_eq : ∀ Q : Source2,
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift Q = fwd (toLocalSF Q) := by
      intro Q
      have hhom : (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift).toRingHom =
          fwd.toRingHom.comp toLocalSF := by
        apply MvPolynomial.ringHom_ext
        · intro f
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, toLocalSF,
            MvPolynomial.map_C]
          rw [forward2Gen_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.coe_mapRingHom]
        · intro j
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, toLocalSF,
            MvPolynomial.map_X]
          rw [forward2Gen_X]
          have hH : ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField) = t ^ e := by simp [t, αS]
          fin_cases j <;> simp [fwd, hH]
      exact RingHom.congr_fun hhom Q
    -- For `(Z, E)`-free `Q`, `fwd Q = sub Q` where `sub : X 0 ↦ t^e * X 0 + lift`, so `fwd Q` is `(Z, E)`-free!
    let sub : LocalJet SeedField →ₐ[Polynomial SeedField] LocalJet SeedField :=
      MvPolynomial.aeval ![MvPolynomial.C (t ^ e) * MvPolynomial.X 0 + MvPolynomial.C lift,
        MvPolynomial.X 1, MvPolynomial.X 2]
    have hfwd_ZE : ∀ {Q : LocalJet SeedField}, (∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) →
        fwd Q = sub Q ∧ (∀ m ∈ (fwd Q).support, m 1 = 0 ∧ m 2 = 0) := by
      intro Q hQ
      have heq : fwd Q = sub Q := by
        rw [ZE_free_eq_sum hQ, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [fwd, sub]
      refine ⟨heq, ?_⟩
      rw [heq, ZE_free_eq_sum hQ, map_sum]
      intro u hu
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hu
      obtain ⟨m, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      rw [map_mul, map_pow, show sub (MvPolynomial.C (Q.coeff m)) = MvPolynomial.C (Q.coeff m) by simp [sub],
        show sub (MvPolynomial.X 0) = MvPolynomial.C (t ^ e) * MvPolynomial.X 0 + MvPolynomial.C lift by simp [sub],
        add_pow, Finset.mul_sum, MvPolynomial.coeff_sum] at hnz
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hrew : MvPolynomial.C (Q.coeff m) * ((MvPolynomial.C (t ^ e) * MvPolynomial.X 0) ^ r *
            MvPolynomial.C lift ^ (m 0 - r) * (((m 0).choose r : ℕ) : LocalJet SeedField)) =
          MvPolynomial.C (Q.coeff m * (t ^ e) ^ r * lift ^ (m 0 - r) *
            Polynomial.C (((m 0).choose r : ℕ) : SeedField)) * MvPolynomial.X 0 ^ r := by
        rw [mul_pow, ← map_pow, ← map_pow, show (((m 0).choose r : ℕ) : LocalJet SeedField) =
          MvPolynomial.C (Polynomial.C (((m 0).choose r : ℕ) : SeedField)) by simp]
        simp only [map_mul]; ring
      rw [hrew, MvPolynomial.coeff_C_mul] at hr
      have hnz' := right_ne_zero_of_mul hr
      rw [show (MvPolynomial.X 0 ^ r : LocalJet SeedField) = MvPolynomial.monomial (jetMon3 r 0 0) 1 by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp [jetMon3_0, jetMon3_1, jetMon3_2], MvPolynomial.coeff_monomial] at hnz'
      split_ifs at hnz' with hEq
      · exact ⟨by simpa [jetMon3_1] using (congrArg (fun f => f 1) hEq).symm,
               by simpa [jetMon3_2] using (congrArg (fun f => f 2) hEq).symm⟩
      · exact absurd rfl hnz'
    -- Decompose `F = fwd (toLocalSF θ)` and compute `sliceLocal 0 1 F` and `sliceLocal 2 0 F`!
    set B := sliceLocal 0 0 (toLocalSF θ)
    set D := sliceLocal 1 0 (toLocalSF θ)
    set C := localIndex2C (toLocalSF θ)
    set A := localIndex2A (toLocalSF θ)
    have hB0 : ∀ m ∈ B.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 0 _ hm
    have hD0 : ∀ m ∈ D.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 1 0 _ hm
    have hC0 : ∀ m ∈ C.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 2 0 _ hm
    have hA0 : ∀ m ∈ A.support, m 1 = 0 ∧ m 2 = 0 := fun m hm => sliceLocal_ZE_free 0 1 _ hm
    have hfB := (hfwd_ZE hB0).2
    have hfD := (hfwd_ZE hD0).2
    have hfC := (hfwd_ZE hC0).2
    have hfA := (hfwd_ZE hA0).2
    -- Write `Z_img = t^e * X 1 + Z0` and `E_img = t^e * X 2 + (t^e)' * X 1 + E0` where `Z0, E0` are `(Z, E)`-free!
    set Z0 : LocalJet SeedField := MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 0 + MvPolynomial.C lift.derivative
    set E0 : LocalJet SeedField := MvPolynomial.C (hasse2 (t ^ e)) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)
    have hZ0 : ∀ m ∈ Z0.support, m 1 = 0 ∧ m 2 = 0 := by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X'] at h1
        split_ifs at h1 with heq
        · subst heq; simp
        · simp at h1
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at h2
        split_ifs at h2 with heq
        · subst heq; simp
        · exact absurd rfl h2
    have hE0 : ∀ m ∈ E0.support, m 1 = 0 ∧ m 2 = 0 := by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X'] at h1
        split_ifs at h1 with heq
        · subst heq; simp
        · simp at h1
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at h2
        split_ifs at h2 with heq
        · subst heq; simp
        · exact absurd rfl h2
    have hZE_mul (Q1 Q2 : LocalJet SeedField)
        (h1 : ∀ m ∈ Q1.support, m 1 = 0 ∧ m 2 = 0) (h2 : ∀ m ∈ Q2.support, m 1 = 0 ∧ m 2 = 0) :
        ∀ m ∈ (Q1 * Q2).support, m 1 = 0 ∧ m 2 = 0 := by
      intro m hm; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
      obtain ⟨⟨u, v⟩, huv, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finset.mem_antidiagonal] at huv
      have hu := h1 u (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))
      have hv := h2 v (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz))
      rw [← huv]; simp [hu.1, hu.2, hv.1, hv.2]
    have hZE_add (Q1 Q2 : LocalJet SeedField)
        (h1 : ∀ m ∈ Q1.support, m 1 = 0 ∧ m 2 = 0) (h2 : ∀ m ∈ Q2.support, m 1 = 0 ∧ m 2 = 0) :
        ∀ m ∈ (Q1 + Q2).support, m 1 = 0 ∧ m 2 = 0 := fun m hm => by
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact h1 m h
      · exact h2 m h
    have hZE_C (p : Polynomial SeedField) (Q : LocalJet SeedField)
        (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
        ∀ m ∈ (MvPolynomial.C p * Q).support, m 1 = 0 ∧ m 2 = 0 := fun m hm => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
      exact hQ m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
    have hslice_ZE_mul (b c b' c' : ℕ) (Q : LocalJet SeedField)
        (hQ : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0) :
        sliceLocal b c (Q * (MvPolynomial.X 1 ^ b' * MvPolynomial.X 2 ^ c')) =
          if b' = b ∧ c' = c then Q else 0 := by
      have hmon : (MvPolynomial.X 1 ^ b' * MvPolynomial.X 2 ^ c' : LocalJet SeedField) =
          MvPolynomial.monomial (jetMon3 0 b' c') 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp [jetMon3]
      apply MvPolynomial.ext; intro u
      rw [coeff_sliceLocal, hmon, MvPolynomial.coeff_mul_monomial']
      split_ifs with hu hle hbc hbc
      · have hsub : jetMon3 (u 0) b c - jetMon3 0 b' c' = jetMon3 (u 0) (b - b') (c - c') := by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
        rw [hsub, mul_one, hbc.1, hbc.2, Nat.sub_self, Nat.sub_self, show jetMon3 (u 0) 0 0 = u by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, hu.1, hu.2]]
      · have hsub : jetMon3 (u 0) b c - jetMon3 0 b' c' = jetMon3 (u 0) (b - b') (c - c') := by
          ext j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, Finsupp.sub_apply]
        rw [hsub, mul_one, MvPolynomial.coeff_zero]
        by_contra hnz
        have := hQ _ (MvPolynomial.mem_support_iff.mpr hnz)
        simp [jetMon3_1, jetMon3_2] at this
        have h1 : b' ≤ b := by simpa [jetMon3_1] using hle 1
        have h2 : c' ≤ c := by simpa [jetMon3_2] using hle 2
        exact hbc ⟨by omega, by omega⟩
      · exfalso; apply hle; intro j; fin_cases j <;> simp [jetMon3_0, jetMon3_1, jetMon3_2, hbc.1, hbc.2]
      · simp
      · by_contra hnz; exact hu (hQ u (MvPolynomial.mem_support_iff.mpr (Ne.symm hnz)))
      · simp
    have hslice_add (b c : ℕ) (P1 P2 : LocalJet SeedField) :
        sliceLocal b c (P1 + P2) = sliceLocal b c P1 + sliceLocal b c P2 := by
      apply MvPolynomial.ext; intro u
      rw [MvPolynomial.coeff_add, coeff_sliceLocal, coeff_sliceLocal, coeff_sliceLocal, MvPolynomial.coeff_add]
      split_ifs <;> simp
    set Q00 := fwd B + fwd D * Z0 + fwd C * (Z0 * Z0) + fwd A * E0
    set Q10 := MvPolynomial.C (t ^ e) * fwd D + 2 * (MvPolynomial.C (t ^ e) * (fwd C * Z0)) +
        MvPolynomial.C (t ^ e).derivative * fwd A
    set Q20 := MvPolynomial.C (t ^ (2 * e)) * fwd C
    set Q01 := MvPolynomial.C (t ^ e) * fwd A
    have hQ00 : ∀ m ∈ Q00.support, m 1 = 0 ∧ m 2 = 0 :=
      hZE_add _ _ (hZE_add _ _ (hZE_add _ _ hfB (hZE_mul _ _ hfD hZ0)) (hZE_mul _ _ hfC (hZE_mul _ _ hZ0 hZ0)))
        (hZE_mul _ _ hfA hE0)
    have hQ10 : ∀ m ∈ Q10.support, m 1 = 0 ∧ m 2 = 0 := by
      refine hZE_add _ _ (hZE_add _ _ (hZE_C _ _ hfD) ?_) (hZE_C _ _ hfA)
      rw [show 2 * (MvPolynomial.C (t ^ e) * (fwd C * Z0)) = MvPolynomial.C (2 * t ^ e) * (fwd C * Z0) by
        rw [map_mul, map_ofNat]; ring]
      exact hZE_C _ _ (hZE_mul _ _ hfC hZ0)
    have hQ20 : ∀ m ∈ Q20.support, m 1 = 0 ∧ m 2 = 0 := hZE_C _ _ hfC
    have hQ01 : ∀ m ∈ Q01.support, m 1 = 0 ∧ m 2 = 0 := hZE_C _ _ hfA
    have hF_decomp : F =
        Q00 * (MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0) +
        Q10 * (MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0) +
        Q20 * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 0) +
        Q01 * (MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1) := by
      rw [show F = fwd (toLocalSF θ) from hfwd_eq θ]
      conv_lhs => rw [decomp_index2 hto_rect]
      change fwd (B + D * MvPolynomial.X 1 + C * MvPolynomial.X 1 ^ 2 + A * MvPolynomial.X 2) = _
      simp only [map_add, map_mul, map_pow]
      have hx1 : fwd (MvPolynomial.X 1) = MvPolynomial.C (t ^ e) * MvPolynomial.X 1 + Z0 := by
        simp [fwd, Z0]; ring
      have hx2 : fwd (MvPolynomial.X 2) =
          MvPolynomial.C (t ^ e) * MvPolynomial.X 2 + MvPolynomial.C (t ^ e).derivative * MvPolynomial.X 1 + E0 := by
        simp [fwd, E0]; ring
      rw [hx1, hx2]
      have h2e : (MvPolynomial.C (t ^ (2 * e)) : LocalJet SeedField) =
          MvPolynomial.C (t ^ e) * MvPolynomial.C (t ^ e) := by
        rw [← map_mul, ← pow_add, two_mul]
      dsimp only [Q00, Q10, Q20, Q01]; rw [h2e]; ring
    have hslice01 : sliceLocal 0 1 F = MvPolynomial.C (t ^ e) * fwd A := by
      rw [hF_decomp, hslice_add, hslice_add, hslice_add,
        hslice_ZE_mul 0 1 0 0 Q00 hQ00, hslice_ZE_mul 0 1 1 0 Q10 hQ10,
        hslice_ZE_mul 0 1 2 0 Q20 hQ20, hslice_ZE_mul 0 1 0 1 Q01 hQ01]
      simp [Q01]
    have hslice20 : sliceLocal 2 0 F = MvPolynomial.C (t ^ (2 * e)) * fwd C := by
      rw [hF_decomp, hslice_add, hslice_add, hslice_add,
        hslice_ZE_mul 2 0 0 0 Q00 hQ00, hslice_ZE_mul 2 0 1 0 Q10 hQ10,
        hslice_ZE_mul 2 0 2 0 Q20 hQ20, hslice_ZE_mul 2 0 0 1 Q01 hQ01]
      simp [Q20]
    -- `t^ν ∣ F` preserves through `sliceLocal` and `hasseQ`:
    have hslice_dvd : ∀ b c, (MvPolynomial.C (t ^ ν) : LocalJet SeedField) ∣ sliceLocal b c F := by
      intro b c; obtain ⟨G, hG⟩ := hν_dvd
      refine ⟨sliceLocal b c G, ?_⟩
      apply MvPolynomial.ext; intro u
      rw [MvPolynomial.coeff_C_mul, coeff_sliceLocal, coeff_sliceLocal, hG, MvPolynomial.coeff_C_mul]
      split_ifs <;> simp
    have hhasse_dvd : ∀ k (G : LocalJet SeedField),
        (MvPolynomial.C (t ^ ν) : LocalJet SeedField) ∣ G →
        (MvPolynomial.C (t ^ ν) : LocalJet SeedField) ∣ hasseQ k G := by
      rintro k G ⟨H, rfl⟩
      rw [hasseQ_C_mul]; exact dvd_mul_right _ _
    -- Cancellation helper: `C (t^ν) ∣ C (t^r) * Q → C (t^(ν - r)) ∣ Q`
    have hcancel : ∀ (r : ℕ) (Q : LocalJet SeedField),
        (MvPolynomial.C (t ^ ν) : LocalJet SeedField) ∣ MvPolynomial.C (t ^ r) * Q →
        (MvPolynomial.C (t ^ (ν - r)) : LocalJet SeedField) ∣ Q := by
      rintro r Q ⟨H, hH⟩
      by_cases hle : ν ≤ r
      · rw [Nat.sub_eq_zero_of_le hle, pow_zero, map_one]; exact one_dvd _
      · refine ⟨H, ?_⟩
        have hsplit : t ^ ν = t ^ r * t ^ (ν - r) := by rw [← pow_add, show r + (ν - r) = ν by omega]
        rw [hsplit, map_mul, mul_assoc] at hH
        exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero r (Polynomial.X_sub_C_ne_zero _))) hH
    -- 1. `A` pole divisibility:
    have hA_dvd : (MvPolynomial.C (t ^ (ν - e)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (index2A θ) := by
      rw [hfwd_eq (index2A θ), toLocalSF_index2A]
      exact hcancel e (fwd A) (hslice01 ▸ hslice_dvd 0 1)
    -- 2. `F_i` pole divisibility:
    have hF_dvd : (MvPolynomial.C (t ^ (ν - (i + 1) * e)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) lift (index2F i θ) := by
      rw [hfwd_eq (index2F i θ), toLocalSF_index2F, localIndex2F, map_add]
      have h1 : hasseQ i (sliceLocal 0 1 F) = MvPolynomial.C (t ^ ((i + 1) * e)) * fwd (hasseQ i A) := by
        rw [hslice01, hasseQ_C_mul, (hfwd_ZE hA0).1, hasseQ_subst_linear i (t ^ e) lift hA0,
          ← (hfwd_ZE (hasseQ_ZE_free i hA0)).1, ← mul_assoc, ← map_mul, ← pow_mul, ← pow_add]
        congr 2; congr 1; ring
      have h2 : hasseQ (i - 1) (sliceLocal 2 0 F) = MvPolynomial.C (t ^ ((i + 1) * e)) * fwd (hasseQ (i - 1) C) := by
        rw [hslice20, hasseQ_C_mul, (hfwd_ZE hC0).1, hasseQ_subst_linear (i - 1) (t ^ e) lift hC0,
          ← (hfwd_ZE (hasseQ_ZE_free (i - 1) hC0)).1, ← mul_assoc, ← map_mul, ← pow_mul, ← pow_add]
        congr 2; congr 1
        have : 2 * e + e * (i - 1) = (i + 1) * e := by
          cases i with | zero => omega | succ i' => simp; ring
        exact this
      have hsum_dvd : (MvPolynomial.C (t ^ ν) : LocalJet SeedField) ∣
          hasseQ i (sliceLocal 0 1 F) + hasseQ (i - 1) (sliceLocal 2 0 F) :=
        dvd_add (hhasse_dvd i _ (hslice_dvd 0 1)) (hhasse_dvd (i - 1) _ (hslice_dvd 2 0))
      rw [h1, h2, ← mul_add] at hsum_dvd
      exact hcancel ((i + 1) * e) _ hsum_dvd
    exact ⟨hA_dvd, hF_dvd⟩

end
end Koala7000.Anchor25Q
