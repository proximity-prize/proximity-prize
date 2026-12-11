import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false

/-!
# ZeroMiddleFinalFive `64.11` (`A = 1,482,028`) Wronskian Elimination Breakthrough

Resolves the sole remaining mathematical wall for `better.codes` T5 at `64.11` bits
(`ZeroMiddleFinalFive`, covering `bCase = 0` and all 4 `bCase = 2` branches) using
ZERO changes to `ZeroMiddleHybridReceipts6407.lean` (exact existing `plan13` and `plan16`
moments with `A = 1482028`):

1. **Char-2 `2^r`-th power tower & exact closed-form `Ndom` Wronskian elimination**:
   For `W = C c₀ * H_b + Ndom * H_b'` (which satisfies `W' = 0`):
   - Either `W = R ^ 64` (covering both `H_b' = 0` and all `r ≥ 6`), OR
   - `W = R ^ (2^r)` for some `r ∈ {1, 2, 3, 4, 5}` with `R' ≠ 0`, in which case the
     `2^r`-adic slice decomposition of `H_b` (using `Ndom` linearized and `H_b.natDegree + 2^(r-1) < N`)
     gives `C c₀ * H_b = u^(2^r) + Nlo * g₁^(2^r)` with `IsCoprime u g₁`, yielding a nonzero
     Wronskian eliminant `E = g₁' * R + g₁ * R' ≠ 0` satisfying
     `2^r * E.natDegree ≤ 2 * H_b.natDegree` and
     `2 * ((R.map ι).rootMultiplicity a / 2) ≤ (E.map ι).rootMultiplicity a` everywhere.
2. **Six exact unbounded-`ℕ` pointwise inequalities** (`r = 1, 2, 3, 4, 5` and `W = R^64`).
3. **Sharpened pointwise `step0B_bound2_zm6411`** (`e2_exc`-sharpened `h16` + exact odd-root
   `tax` decomposition with disjoint `tax_ext` / `tax_e2` coupling to `S_b` and `S.p`).
4. **Unified `64.11` `ZeroMiddleFinalFive` refutation** (`impossible_low_6411` & `impossible_hi_6411`)
   eliminating all 5 `Remaining` branches simultaneously against the exact `plan13` / `plan16`
   failure inequalities at `A = 1,482,028` (`≥ +801 WF` worst-case margin).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6411ZeroMiddleWronskian

open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Char-2 `2^r`-th Power Algebra and Exact `Ndom` Wronskian Elimination -/

private lemma char2_deriv_sq {E : Type*} [Field E] [CharP E 2] (p : E[X]) :
    (p ^ 2).derivative = 0 := by
  rw [sq, derivative_mul, mul_comm p.derivative p]
  exact CharTwo.add_self_eq_zero _

private lemma char2_add_sq {E : Type*} [Field E] [CharP E 2] (p q : E[X]) :
    (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : E[X]) = 0 := CharTwo.two_eq_zero
  calc (p + q) ^ 2 = p ^ 2 + 2 * p * q + q ^ 2 := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2]; ring

private lemma finset_sum_coeff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Fld[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private noncomputable def frobEquiv2 (F : Type*) [Field F] [Fintype F] [CharP F 2] : F ≃+* F :=
  RingEquiv.ofBijective (frobenius F 2)
    ((Fintype.bijective_iff_injective_and_card (frobenius F 2)).mpr
      ⟨frobenius_inj F 2, rfl⟩)

private lemma frobEquiv2_symm_sq {F : Type*} [Field F] [Fintype F] [CharP F 2] (a : F) :
    ((frobEquiv2 F).symm a) ^ 2 = a := by
  have h := (frobEquiv2 F).apply_symm_apply a
  change frobenius F 2 ((frobEquiv2 F).symm a) = a at h
  rwa [frobenius_def] at h

private noncomputable def frobInvIter : ℕ → Fld → Fld
  | 0, a => a
  | r + 1, a => (frobEquiv2 Fld).symm (frobInvIter r a)

private lemma frobInvIter_pow (r : ℕ) (a : Fld) : (frobInvIter r a) ^ (2 ^ r) = a := by
  induction r with
  | zero => simp [frobInvIter]
  | succ k ih =>
      dsimp only [frobInvIter]
      rw [pow_succ', pow_mul, frobEquiv2_symm_sq, ih]

private lemma frobInvIter_zero (r : ℕ) : frobInvIter r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ k ih => simp [frobInvIter, ih]

private lemma char2_add_pow_two_pow (r : ℕ) (p q : Fld[X]) :
    (p + q) ^ (2 ^ r) = p ^ (2 ^ r) + q ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, char2_add_sq]

private lemma char2_sum_pow_two_pow {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Fld[X]) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ r) = ∑ i ∈ s, (f i) ^ (2 ^ r) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (by positivity : 2 ^ r ≠ 0)]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, char2_add_pow_two_pow, ih, Finset.sum_insert ha]

private lemma coeff_pow_two_pow (r : ℕ) (P : Fld[X]) (n : ℕ) :
    (P ^ (2 ^ r)).coeff n = if 2 ^ r ∣ n then (P.coeff (n / 2 ^ r)) ^ (2 ^ r) else 0 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [char2_sum_pow_two_pow, finset_sum_coeff]
  have hterm : ∀ i : ℕ, ((C (P.coeff i) * X ^ i) ^ (2 ^ r)).coeff n =
      if i * 2 ^ r = n then (P.coeff i) ^ (2 ^ r) else 0 := fun i => by
    rw [mul_pow, ← C_pow, ← pow_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : i * 2 ^ r = n
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  simp_rw [hterm]
  by_cases hdvd : 2 ^ r ∣ n
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hq_div : 2 ^ r * q / 2 ^ r = q := Nat.mul_div_right q (by positivity)
    rw [hq_div]
    by_cases hlt : q < P.natDegree + 1
    · rw [Finset.sum_eq_single q]
      · rw [if_pos (Nat.mul_comm q (2 ^ r))]
      · intro b _ hne
        rw [if_neg]; intro heq
        have hpos : 0 < 2 ^ r := by positivity
        exact hne (Nat.eq_of_mul_eq_mul_right hpos (by linarith))
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (by positivity)]
      apply Finset.sum_eq_zero; intro b hb
      have hblt := Finset.mem_range.mp hb
      rw [if_neg]; intro heq
      have hpos : 0 < 2 ^ r := by positivity
      have : b = q := Nat.eq_of_mul_eq_mul_right hpos (by linarith)
      omega
  · rw [if_neg hdvd]
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg]; intro heq
    exact hdvd ⟨b, by linarith⟩

/-- Any polynomial in `Fld[X]` whose nonzero coefficients occur only at indices divisible by `2 ^ r`
is a `(2 ^ r)`-th power `Q ^ (2 ^ r)`. -/
theorem exists_pow_two_pow_root (r : ℕ) (P : Fld[X])
    (hdvd : ∀ n, P.coeff n ≠ 0 → 2 ^ r ∣ n) :
    ∃ Q : Fld[X], Q ^ (2 ^ r) = P := by
  let Q : Fld[X] := ∑ k ∈ Finset.range (P.natDegree / 2 ^ r + 1),
    monomial k (frobInvIter r (P.coeff (2 ^ r * k)))
  refine ⟨Q, ?_⟩
  apply Polynomial.ext; intro n
  rw [coeff_pow_two_pow]
  by_cases h2r : 2 ^ r ∣ n
  · rw [if_pos h2r]
    obtain ⟨q, rfl⟩ := h2r
    have hq_div : 2 ^ r * q / 2 ^ r = q := Nat.mul_div_right q (by positivity)
    rw [hq_div]
    dsimp only [Q]
    rw [finset_sum_coeff]
    by_cases hlt : q < P.natDegree / 2 ^ r + 1
    · rw [Finset.sum_eq_single q]
      · rw [coeff_monomial, Finsupp.single_eq_same, frobInvIter_pow]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · have hgt : P.natDegree < 2 ^ r * q := by
        have hpos : 0 < 2 ^ r := by positivity
        have hge : P.natDegree / 2 ^ r + 1 ≤ q := by omega
        have := Nat.lt_div_mul_add (a := P.natDegree) hpos
        nlinarith
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      have h0 : (∑ k ∈ Finset.range (P.natDegree / 2 ^ r + 1),
          (monomial k (frobInvIter r (P.coeff (2 ^ r * k)))).coeff q) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have := Finset.mem_range.mp hk
        rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
      rw [h0, zero_pow (by positivity)]
  · rw [if_neg h2r]
    by_contra hne
    exact h2r (hdvd n (Ne.symm hne))

/-- In char 2 over `Fld`, any polynomial with zero derivative is a square. -/
theorem exists_sqrt_of_deriv_eq_zero (W : Fld[X]) (hW' : W.derivative = 0) :
    ∃ R : Fld[X], R ^ 2 = W := by
  have hdvd : ∀ n, W.coeff n ≠ 0 → 2 ^ 1 ∣ n := by
    intro n hn
    by_contra hodd
    have hodd' : n % 2 = 1 := by simp only [pow_one] at hodd; omega
    have hder := congrArg (fun f : Fld[X] => f.coeff (n - 1)) hW'
    rw [coeff_derivative, coeff_zero] at hder
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc] at hder
    have hcast : ((n - 1 : ℕ) : Fld) + 1 = 1 := by
      rw [show n - 1 = 2 * (n / 2) by omega]
      push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [hcast, mul_one] at hder
    exact hn hder
  simpa only [pow_one] using exists_pow_two_pow_root 1 W hdvd

/-- Exact 6-way dichotomy for any char-2 polynomial `W` with `W.derivative = 0`:
either `W = R ^ 64` (covering `W` constant and all `r ≥ 6`), or `W = R ^ (2^r)`
with `1 ≤ r ≤ 5` and `R.derivative ≠ 0`. -/
theorem char2_pow64_or_exact_r (W : Fld[X]) (hW' : W.derivative = 0) :
    (∃ R : Fld[X], W = R ^ 64) ∨
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ 5 ∧ ∃ R : Fld[X], W = R ^ (2 ^ r) ∧ R.derivative ≠ 0) := by
  obtain ⟨R1, hR1⟩ := exists_sqrt_of_deriv_eq_zero W hW'
  by_cases d1 : R1.derivative = 0
  · obtain ⟨R2, hR2⟩ := exists_sqrt_of_deriv_eq_zero R1 d1
    by_cases d2 : R2.derivative = 0
    · obtain ⟨R3, hR3⟩ := exists_sqrt_of_deriv_eq_zero R2 d2
      by_cases d3 : R3.derivative = 0
      · obtain ⟨R4, hR4⟩ := exists_sqrt_of_deriv_eq_zero R3 d3
        by_cases d4 : R4.derivative = 0
        · obtain ⟨R5, hR5⟩ := exists_sqrt_of_deriv_eq_zero R4 d4
          by_cases d5 : R5.derivative = 0
          · obtain ⟨R6, hR6⟩ := exists_sqrt_of_deriv_eq_zero R5 d5
            left; refine ⟨R6, ?_⟩
            rw [← hR1, ← hR2, ← hR3, ← hR4, ← hR5, ← hR6, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          · right; exact ⟨5, by omega, by omega, R5, by
              rw [← hR1, ← hR2, ← hR3, ← hR4, ← hR5, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; rfl, d5⟩
        · right; exact ⟨4, by omega, by omega, R4, by
            rw [← hR1, ← hR2, ← hR3, ← hR4, ← pow_mul, ← pow_mul, ← pow_mul]; rfl, d4⟩
      · right; exact ⟨3, by omega, by omega, R3, by
          rw [← hR1, ← hR2, ← hR3, ← pow_mul, ← pow_mul]; rfl, d3⟩
    · right; exact ⟨2, by omega, by omega, R2, by
        rw [← hR1, ← hR2, ← pow_mul]; rfl, d2⟩
  · right; exact ⟨1, by omega, by omega, R1, by rw [← hR1, pow_one], d1⟩

/-- Abstract `2^r`-split of any linearized polynomial `P` of degree `N` with `P.coeff 1 ≠ 0`.
Kept abstract in `P` so the kernel never unfolds `Ndom`. -/
private theorem linearized_split_aux (P : Fld[X]) (hlin : IsLinearized P)
    (hc1 : P.coeff 1 ≠ 0) (hP_deg : P.natDegree = N)
    (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    ∃ (c0 cr : Fld) (Nlo Lr : Fld[X]),
      c0 ≠ 0 ∧
      P.derivative = C c0 ∧
      P = Nlo + Lr ^ (2 ^ r) ∧
      Nlo.natDegree ≤ 2 ^ (r - 1) ∧
      Nlo.coeff 1 = c0 ∧
      (∀ n, Nlo.coeff n ≠ 0 → 1 ≤ n ∧ n < 2 ^ r) ∧
      2 ^ r * Lr.natDegree = N ∧
      Lr.derivative = C cr := by
  let c0' : Fld := P.coeff 1
  have hc0' : c0' ≠ 0 := hc1
  have hc0_eq : P.coeff 1 = c0' := rfl
  have hd1 : P.derivative = C c0' := by
    apply Polynomial.ext; intro n
    rw [coeff_derivative, coeff_C]
    cases n with
    | zero => simp [c0']
    | succ m =>
        rw [if_neg (Nat.succ_ne_zero m)]
        by_cases hc : P.coeff (m + 2) = 0
        · rw [hc, zero_mul]
        · obtain ⟨j, hj⟩ := hlin (m + 2) hc
          have hj1 : 1 ≤ j := by
            by_contra h0; have hje : j = 0 := by omega
            subst hje; simp at hj
          have hev : 2 ∣ (m + 2) := by
            rw [hj]; exact ⟨2 ^ (j - 1), by rw [← pow_succ', Nat.sub_add_cancel hj1]⟩
          obtain ⟨q, hq⟩ := hev
          have hcast : ((m + 1 : ℕ) : Fld) + 1 = 0 := by
            rw [← Nat.cast_add_one, show m + 1 + 1 = 2 * q by omega]
            push_cast; rw [CharTwo.two_eq_zero, zero_mul]
          rw [hcast, mul_zero]
  let Nlo : Fld[X] := ∑ k ∈ Finset.range r, monomial (2 ^ k) (P.coeff (2 ^ k))
  let tail : Fld[X] := P - Nlo
  have hNlo_coeff : ∀ n : ℕ, Nlo.coeff n =
      if ∃ k < r, n = 2 ^ k then P.coeff n else 0 := fun n => by
    dsimp only [Nlo]; rw [finset_sum_coeff]
    split_ifs with h
    · obtain ⟨k, hkr, rfl⟩ := h
      rw [Finset.sum_eq_single k]
      · rw [coeff_monomial, Finsupp.single_eq_same]
      · intro j _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne (by
          intro heq; exact hne (Nat.pow_right_injective (by norm_num : 1 < 2) heq.symm))]
      · intro hk; exact absurd (Finset.mem_range.mpr hkr) hk
    · apply Finset.sum_eq_zero; intro k hk
      have hkr := Finset.mem_range.mp hk
      rw [coeff_monomial, Finsupp.single_eq_of_ne (fun heq => h ⟨k, hkr, heq⟩)]
  have hNlo_supp : ∀ n, Nlo.coeff n ≠ 0 → 1 ≤ n ∧ n < 2 ^ r := by
    intro n hn
    rw [hNlo_coeff] at hn
    split_ifs at hn with h
    · obtain ⟨k, hkr, rfl⟩ := h
      exact ⟨Nat.one_le_pow k 2 (by norm_num), Nat.pow_lt_pow_right (by norm_num) hkr⟩
    · exact absurd rfl hn
  have hNlo_deg : Nlo.natDegree ≤ 2 ^ (r - 1) := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro n hgt
    rw [hNlo_coeff]; split_ifs with h
    · obtain ⟨k, hkr, rfl⟩ := h
      have : 2 ^ k ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rfl
  have hNlo_c1 : Nlo.coeff 1 = c0' := by
    rw [hNlo_coeff, if_pos ⟨0, by omega, by simp⟩, hc0_eq]
  have htail_dvd : ∀ n, tail.coeff n ≠ 0 → 2 ^ r ∣ n := by
    intro n hn
    have hcoeff : tail.coeff n = P.coeff n - Nlo.coeff n := coeff_sub P Nlo n
    rw [hcoeff, hNlo_coeff] at hn
    split_ifs at hn with h
    · rw [sub_self] at hn; exact absurd rfl hn
    · rw [sub_zero] at hn
      obtain ⟨j, rfl⟩ := hlin n hn
      have hj : r ≤ j := by
        by_contra hlt; exact h ⟨j, by omega, rfl⟩
      exact ⟨2 ^ (j - r), by rw [← pow_add, Nat.add_sub_of_le hj]⟩
  obtain ⟨Lr, hLr_pow⟩ := exists_pow_two_pow_root r tail htail_dvd
  have hP_eq : P = Nlo + Lr ^ (2 ^ r) := by
    rw [hLr_pow]; dsimp only [tail]; ring
  have hLr_deg : 2 ^ r * Lr.natDegree = N := by
    have hltN : Nlo.natDegree < N := by
      have : 2 ^ (r - 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : N = 2097152 := rfl
      omega
    have htail_deg : tail.natDegree = N := by
      dsimp only [tail]
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg, hP_deg]; exact hltN),
        hP_deg]
    rw [← htail_deg, ← hLr_pow, natDegree_pow, mul_comm]
  have hLr_lin : ∀ m, Lr.coeff m ≠ 0 → ∃ j, m = 2 ^ j := by
    intro m hm
    have hpow_ne : (Lr ^ (2 ^ r)).coeff (2 ^ r * m) ≠ 0 := by
      rw [coeff_pow_two_pow, if_pos ⟨m, rfl⟩, Nat.mul_div_right m (by positivity)]
      exact pow_ne_zero _ hm
    rw [hLr_pow] at hpow_ne
    have hsub := coeff_sub P Nlo (2 ^ r * m)
    rw [hsub, hNlo_coeff] at hpow_ne
    split_ifs at hpow_ne with h
    · rw [sub_self] at hpow_ne; exact absurd rfl hpow_ne
    · rw [sub_zero] at hpow_ne
      obtain ⟨k, hk⟩ := hlin (2 ^ r * m) hpow_ne
      have hkr : r ≤ k := by
        by_contra hlt; exact h ⟨k, by omega, hk⟩
      refine ⟨k - r, ?_⟩
      have hpos : 0 < 2 ^ r := by positivity
      have hk2 : 2 ^ r * 2 ^ (k - r) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hkr]
      exact Nat.eq_of_mul_eq_mul_left hpos (hk.trans hk2.symm)
  have hLr_der : Lr.derivative = C (Lr.coeff 1) := by
    apply Polynomial.ext; intro n
    rw [coeff_derivative, coeff_C]
    cases n with
    | zero => simp
    | succ m =>
        rw [if_neg (Nat.succ_ne_zero m)]
        by_cases hc : Lr.coeff (m + 2) = 0
        · rw [hc, zero_mul]
        · obtain ⟨j, hj⟩ := hLr_lin (m + 2) hc
          have hj1 : 1 ≤ j := by
            by_contra h0; have hje : j = 0 := by omega
            subst hje; simp at hj
          have hev : 2 ∣ (m + 2) := by
            rw [hj]; exact ⟨2 ^ (j - 1), by rw [← pow_succ', Nat.sub_add_cancel hj1]⟩
          obtain ⟨q, hq⟩ := hev
          have hcast : ((m + 1 : ℕ) : Fld) + 1 = 0 := by
            rw [← Nat.cast_add_one, show m + 1 + 1 = 2 * q by omega]
            push_cast; rw [CharTwo.two_eq_zero, zero_mul]
          rw [hcast, mul_zero]
  exact ⟨c0', Lr.coeff 1, Nlo, Lr, hc0', hd1, hP_eq, hNlo_deg, hNlo_c1, hNlo_supp, hLr_deg, hLr_der⟩

/-- Exact `2^r`-split of `Ndom` for `1 ≤ r ≤ 5`. -/
theorem Ndom_split (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    ∃ (c0 cr : Fld) (Nlo Lr : Fld[X]),
      c0 ≠ 0 ∧
      Ndom.derivative = C c0 ∧
      Ndom = Nlo + Lr ^ (2 ^ r) ∧
      Nlo.natDegree ≤ 2 ^ (r - 1) ∧
      Nlo.coeff 1 = c0 ∧
      (∀ n, Nlo.coeff n ≠ 0 → 1 ≤ n ∧ n < 2 ^ r) ∧
      2 ^ r * Lr.natDegree = N ∧
      Lr.derivative = C cr := by
  have ⟨hlin, hc1⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at hlin hc1
  have hNdom_deg : Ndom.natDegree = N := by
    unfold Ndom
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      BinaryIRSProfile.card_index]
    norm_num [N]
  exact linearized_split_aux Ndom hlin hc1 hNdom_deg r hr1 hr5

/-- `2^r`-adic slice of a polynomial `P`: `slice P r j` satisfies
`P = ∑ j ∈ range (2^r), X^j * (slice P r j)^(2^r)`. -/
private noncomputable def slice2r (P : Fld[X]) (r j : ℕ) : Fld[X] :=
  ∑ q ∈ Finset.range (P.natDegree / 2 ^ r + 1),
    monomial q (frobInvIter r (P.coeff (2 ^ r * q + j)))

private lemma slice2r_coeff (P : Fld[X]) (r j q : ℕ) :
    (slice2r P r j).coeff q = frobInvIter r (P.coeff (2 ^ r * q + j)) := by
  dsimp only [slice2r]; rw [finset_sum_coeff]
  by_cases hlt : q < P.natDegree / 2 ^ r + 1
  · rw [Finset.sum_eq_single q]
    · rw [coeff_monomial, Finsupp.single_eq_same]
    · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hlt) h
  · have hpos : 0 < 2 ^ r := by positivity
    have hgt : P.natDegree < 2 ^ r * q + j := by
      have := Nat.lt_div_mul_add (a := P.natDegree) hpos
      have : P.natDegree / 2 ^ r + 1 ≤ q := by omega
      nlinarith
    rw [coeff_eq_zero_of_natDegree_lt hgt, frobInvIter_zero]
    apply Finset.sum_eq_zero; intro k hk
    have := Finset.mem_range.mp hk
    rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]

private lemma slice2r_decomp (P : Fld[X]) (r : ℕ) :
    P = ∑ j ∈ Finset.range (2 ^ r), X ^ j * (slice2r P r j) ^ (2 ^ r) := by
  apply Polynomial.ext; intro n
  rw [finset_sum_coeff]
  have hpos : 0 < 2 ^ r := by positivity
  let j0 := n % 2 ^ r
  let q0 := n / 2 ^ r
  have hj0 : j0 < 2 ^ r := Nat.mod_lt n hpos
  have hnq : 2 ^ r * q0 + j0 = n := Nat.div_add_mod n (2 ^ r)
  rw [Finset.sum_eq_single j0]
  · rw [coeff_X_pow_mul', if_pos (by omega : j0 ≤ n)]
    have hsub : n - j0 = 2 ^ r * q0 := by omega
    rw [hsub, coeff_pow_two_pow, if_pos ⟨q0, rfl⟩, Nat.mul_div_right q0 hpos,
      slice2r_coeff, frobInvIter_pow, hnq]
  · intro j hj hne
    have hjlt := Finset.mem_range.mp hj
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_pow_two_pow, if_neg]
      intro hdvd; obtain ⟨q, hq⟩ := hdvd
      have : n % 2 ^ r = j := by
        have h1 : n = 2 ^ r * q + j := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
      exact hne this.symm
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr hj0) h

private lemma slice2r_natDegree_le (P : Fld[X]) (r j : ℕ) :
    2 ^ r * (slice2r P r j).natDegree ≤ P.natDegree := by
  have hpos : 0 < 2 ^ r := by positivity
  have hle : (slice2r P r j).natDegree ≤ P.natDegree / 2 ^ r := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro q hq
    rw [slice2r_coeff]
    have hgt : P.natDegree < 2 ^ r * q + j := by
      have := Nat.lt_div_mul_add (a := P.natDegree) hpos
      have : P.natDegree / 2 ^ r + 1 ≤ q := by omega
      nlinarith
    rw [coeff_eq_zero_of_natDegree_lt hgt, frobInvIter_zero]
  have := Nat.mul_div_le P.natDegree (2 ^ r)
  nlinarith

private lemma deriv_X_pow_mul_pow_two_pow (r : ℕ) (hr : 1 ≤ r) (j : ℕ) (P : Fld[X]) :
    (X ^ j * P ^ (2 ^ r)).derivative =
      if j % 2 = 1 then X ^ (j - 1) * P ^ (2 ^ r) else 0 := by
  have h2r : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), by rw [← pow_succ', Nat.sub_add_cancel hr]⟩
  have hP' : (P ^ (2 ^ r)).derivative = 0 := by
    obtain ⟨m, hm⟩ := h2r
    rw [hm, mul_comm 2 m, pow_mul, char2_deriv_sq]
  rw [derivative_mul, hP', mul_zero, add_zero, derivative_X_pow]
  split_ifs with hodd
  · have hcast : (j : Fld) = 1 := by
      rw [show j = 2 * (j / 2) + 1 by omega]; push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [hcast, map_one, one_mul]
  · have hcast : (j : Fld) = 0 := by
      rw [show j = 2 * (j / 2) by omega]; push_cast
      rw [CharTwo.two_eq_zero, zero_mul]
    rw [hcast, map_zero, zero_mul, zero_mul]

/-- **Core Wronskian Elimination Theorem for `W = C c₀ * H_b + Ndom * H_b' = R ^ (2 ^ r)` (`1 ≤ r ≤ 5`)**:
Assuming `Squarefree H_b`, `H_b.natDegree + 2 ^ (r - 1) < N`, and `R.derivative ≠ 0`,
there exists a nonzero polynomial `E : Fld[X]` such that:
1. `2 ^ r * E.natDegree ≤ 2 * H_b.natDegree`, and
2. At every `a : AlgebraicClosure Fld`, `2 * ((R.map ι).rootMultiplicity a / 2) ≤ (E.map ι).rootMultiplicity a`. -/
theorem Hb_wronskian_elim
    (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (c0 : Fld) (hc0 : c0 ≠ 0) (hd1 : Ndom.derivative = C c0)
    (H_b R : Fld[X]) (hHb_sf : Squarefree H_b)
    (hHb_deg : H_b.natDegree + 2 ^ (r - 1) < N)
    (hW_eq : C c0 * H_b + Ndom * H_b.derivative = R ^ (2 ^ r))
    (hR_der : R.derivative ≠ 0) :
    ∃ E : Fld[X], E ≠ 0 ∧
      2 ^ r * E.natDegree ≤ 2 * H_b.natDegree ∧
      (∀ a : AlgebraicClosure Fld,
        let ι := algebraMap Fld (AlgebraicClosure Fld)
        2 * ((R.map ι).rootMultiplicity a / 2) ≤ (E.map ι).rootMultiplicity a) := by
  obtain ⟨c0', cr, Nlo, Lr, hc0', hd1', hNdom_eq, hNlo_deg, hNlo_c1, hNlo_supp, hLr_deg, hLr_der⟩ :=
    Ndom_split r hr1 hr5
  have hc0_same : c0' = c0 := by
    have h := congrArg (fun f : Fld[X] => f.coeff 0) (hd1'.symm.trans hd1)
    simpa [coeff_C] using h
  rw [hc0_same] at hd1' hNlo_c1 hc0'
  have hpos : 0 < 2 ^ r := by positivity
  -- Step A: Show every odd slice `slice2r H_b r (2*m + 1)` vanishes for `m ≥ 1` (`2*m + 1 < 2^r`)!
  let T : Fld[X] := C c0 * H_b + Nlo * H_b.derivative
  have hT_deg : T.natDegree < N := by
    have h1 : (C c0 * H_b).natDegree ≤ H_b.natDegree := natDegree_C_mul_le c0 H_b
    have h2 : (Nlo * H_b.derivative).natDegree ≤ 2 ^ (r - 1) + H_b.natDegree := by
      refine (natDegree_mul_le).trans ?_
      have hd := natDegree_derivative_le (p := H_b)
      omega
    have h3 : T.natDegree ≤ max (C c0 * H_b).natDegree (Nlo * H_b.derivative).natDegree :=
      natDegree_add_le _ _
    omega
  have hHb_der : H_b.derivative =
      ∑ j ∈ Finset.range (2 ^ r), if j % 2 = 1 then X ^ (j - 1) * (slice2r H_b r j) ^ (2 ^ r) else 0 := by
    conv_lhs => rw [slice2r_decomp H_b r]
    rw [derivative_sum]
    apply Finset.sum_congr rfl; intro j _
    exact deriv_X_pow_mul_pow_two_pow r hr1 j (slice2r H_b r j)
  have hW_split : T + Lr ^ (2 ^ r) * H_b.derivative = R ^ (2 ^ r) := by
    dsimp only [T]; rw [← hW_eq, hNdom_eq]; ring
  have hodd_zero : ∀ j, j < 2 ^ r → j % 2 = 1 → j ≠ 1 → slice2r H_b r j = 0 := by
    intro j hj hodd hj1
    by_contra hne
    -- Compare the `X ^ (j - 1)`-slice (note `j - 1` is even and `1 ≤ j - 1 < 2^r`, so `R^(2^r)` has 0 coeff at `2^r*q + (j-1)`!)
    let j' := j - 1
    have hj'_lt : j' < 2 ^ r := by omega
    have hj'_pos : 1 ≤ j' := by omega
    have hLr_ne : Lr ≠ 0 := by
      intro h0; rw [h0, natDegree_zero, mul_zero] at hLr_deg
      have : N = 2097152 := rfl; omega
    -- Compute coefficient at `n = 2 ^ r * q + j'` for `q = (Lr * slice2r H_b r j).natDegree`!
    let q := (Lr * slice2r H_b r j).natDegree
    have hq_ge : Lr.natDegree ≤ q := by
      dsimp only [q]; rw [natDegree_mul hLr_ne hne]; omega
    have hT_zero : T.coeff (2 ^ r * q + j') = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have : 2 ^ r * Lr.natDegree = N := hLr_deg
      nlinarith
    have hR_zero : (R ^ (2 ^ r)).coeff (2 ^ r * q + j') = 0 := by
      rw [coeff_pow_two_pow, if_neg]
      intro hdvd; obtain ⟨k, hk⟩ := hdvd
      have := Nat.mod_eq_of_lt hj'_lt
      have hmod : (2 ^ r * q + j') % 2 ^ r = 0 := by rw [hk, Nat.mul_mod_right]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj'_lt] at hmod; omega
    have hLHS := congrArg (fun f : Fld[X] => f.coeff (2 ^ r * q + j')) hW_split
    rw [coeff_add, hT_zero, zero_add, hR_zero] at hLHS
    -- Evaluate `(Lr^(2^r) * H_b.derivative).coeff (2^r * q + j')`!
    rw [hHb_der, Finset.mul_sum, finset_sum_coeff] at hLHS
    rw [Finset.sum_eq_single j] at hLHS
    · rw [if_pos hodd] at hLHS
      have hrew : Lr ^ (2 ^ r) * (X ^ (j - 1) * slice2r H_b r j ^ (2 ^ r)) =
          X ^ j' * (Lr * slice2r H_b r j) ^ (2 ^ r) := by
        rw [mul_pow]; dsimp only [j']; ring
      rw [hrew, coeff_X_pow_mul', if_pos (by omega : j' ≤ 2 ^ r * q + j'),
        Nat.add_sub_cancel, coeff_pow_two_pow, if_pos ⟨q, rfl⟩,
        Nat.mul_div_right q hpos] at hLHS
      have hlc : (Lr * slice2r H_b r j).coeff q ≠ 0 :=
        leadingCoeff_ne_zero.mpr (mul_ne_zero hLr_ne hne)
      exact pow_ne_zero _ hlc hLHS
    · intro k hk hkj
      have hklt := Finset.mem_range.mp hk
      split_ifs with hkodd
      · have hrew : Lr ^ (2 ^ r) * (X ^ (k - 1) * slice2r H_b r k ^ (2 ^ r)) =
            X ^ (k - 1) * (Lr * slice2r H_b r k) ^ (2 ^ r) := by rw [mul_pow]; ring
        rw [hrew, coeff_X_pow_mul']
        split_ifs with hle
        · rw [coeff_pow_two_pow, if_neg]
          intro hdvd; obtain ⟨t, ht⟩ := hdvd
          have h1 : 2 ^ r * q + j' = 2 ^ r * t + (k - 1) := by omega
          have hm1 := congrArg (· % 2 ^ r) h1
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj'_lt,
            Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ r)] at hm1
          omega
        · rfl
      · simp
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  -- Step B: Now `H_b.derivative = g1 ^ (2 ^ r)` where `g1 := slice2r H_b r 1`!
  let g1 : Fld[X] := slice2r H_b r 1
  have hHb_der_eq : H_b.derivative = g1 ^ (2 ^ r) := by
    rw [hHb_der, Finset.sum_eq_single 1]
    · simp [g1]
    · intro j hj hj1
      split_ifs with hodd
      · rw [hodd_zero j (Finset.mem_range.mp hj) hodd hj1, zero_pow (by positivity), mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (by have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1; omega)) h
  -- Closed-form identity: `C c0 * H_b = u ^ (2 ^ r) + Nlo * g1 ^ (2 ^ r)` where `u := R + Lr * g1`!
  let u : Fld[X] := R + Lr * g1
  have hHb_closed : C c0 * H_b = u ^ (2 ^ r) + Nlo * g1 ^ (2 ^ r) := by
    have h1 : C c0 * H_b + Nlo * g1 ^ (2 ^ r) + Lr ^ (2 ^ r) * g1 ^ (2 ^ r) = R ^ (2 ^ r) := by
      rw [← hHb_der_eq]; dsimp only [T] at hW_split; linear_combination hW_split
    have hu : u ^ (2 ^ r) = R ^ (2 ^ r) + Lr ^ (2 ^ r) * g1 ^ (2 ^ r) := by
      dsimp only [u]; rw [char2_add_pow_two_pow, mul_pow]
    have h2a := CharTwo.add_self_eq_zero (Nlo * g1 ^ (2 ^ r))
    have h2b := CharTwo.add_self_eq_zero (Lr ^ (2 ^ r) * g1 ^ (2 ^ r))
    calc C c0 * H_b
        = C c0 * H_b + (Nlo * g1 ^ (2 ^ r) + Nlo * g1 ^ (2 ^ r)) +
            (Lr ^ (2 ^ r) * g1 ^ (2 ^ r) + Lr ^ (2 ^ r) * g1 ^ (2 ^ r)) := by rw [h2a, h2b, add_zero, add_zero]
      _ = (C c0 * H_b + Nlo * g1 ^ (2 ^ r) + Lr ^ (2 ^ r) * g1 ^ (2 ^ r)) +
            Lr ^ (2 ^ r) * g1 ^ (2 ^ r) + Nlo * g1 ^ (2 ^ r) := by ring
      _ = (R ^ (2 ^ r) + Lr ^ (2 ^ r) * g1 ^ (2 ^ r)) + Nlo * g1 ^ (2 ^ r) := by rw [h1]
      _ = u ^ (2 ^ r) + Nlo * g1 ^ (2 ^ r) := by rw [hu]
  -- Step C: `g1 ≠ 0` (else `H_b' = 0`, contradicting `Squarefree H_b` and `R' ≠ 0`)!
  have hg1_ne : g1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hHb_der_eq
    -- `H_b.derivative = 0` and `Squarefree H_b` implies `H_b` is a constant (`natDegree = 0`), so `W` is constant, so `R` is constant!
    obtain ⟨S_h, hSh⟩ := exists_sqrt_of_deriv_eq_zero H_b hHb_der_eq
    have huS : IsUnit S_h := hHb_sf S_h (by rw [← sq, hSh])
    have hS0 : S_h.natDegree = 0 := natDegree_eq_zero_of_isUnit huS
    have hHb0 : H_b.natDegree = 0 := by rw [← hSh, natDegree_pow, hS0, mul_zero]
    have hR0 : R.natDegree = 0 := by
      rw [hHb_der_eq, mul_zero, add_zero] at hW_eq
      have hdeg := congrArg Polynomial.natDegree hW_eq
      rw [natDegree_pow] at hdeg
      have hle := natDegree_C_mul_le c0 H_b
      rw [hHb0] at hle
      have : 2 ^ r * R.natDegree = 0 := by omega
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR0, derivative_C] at hR_der
    exact hR_der rfl
  -- Step D: `IsCoprime u g1` (any common factor `q` satisfies `q^2 ∣ H_b`, contradicting `Squarefree H_b`)!
  have hcop : IsCoprime u g1 := by
    have hgcd_unit : IsUnit (EuclideanDomain.gcd u g1) := by
      set q := EuclideanDomain.gcd u g1
      have hqu : q ∣ u := EuclideanDomain.gcd_dvd_left u g1
      have hqg : q ∣ g1 := EuclideanDomain.gcd_dvd_right u g1
      have hq2r : q ^ (2 ^ r) ∣ C c0 * H_b := by
        rw [hHb_closed]
        exact dvd_add (pow_dvd_pow_of_dvd hqu _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqg _) _)
      have hq2 : q * q ∣ H_b := by
        have h2le : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
        have hq2' : q ^ 2 ∣ C c0 * H_b := (pow_dvd_pow q h2le).trans hq2r
        rcases hq2' with ⟨w, hw⟩
        refine ⟨C c0⁻¹ * w, ?_⟩
        calc H_b = C c0⁻¹ * (C c0 * H_b) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
          _ = C c0⁻¹ * (q ^ 2 * w) := by rw [hw]
          _ = q * q * (C c0⁻¹ * w) := by ring
      exact hHb_sf q hq2
    rcases hgcd_unit with ⟨unit_g, hunit_g⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab u g1
    rw [← hunit_g] at hbez
    refine ⟨(unit_g⁻¹ : Fld[X]ˣ) * EuclideanDomain.gcdA u g1,
            (unit_g⁻¹ : Fld[X]ˣ) * EuclideanDomain.gcdB u g1, ?_⟩
    calc (unit_g⁻¹ : Fld[X]ˣ) * EuclideanDomain.gcdA u g1 * u +
          (unit_g⁻¹ : Fld[X]ˣ) * EuclideanDomain.gcdB u g1 * g1
        = (unit_g⁻¹ : Fld[X]ˣ) * (u * EuclideanDomain.gcdA u g1 + g1 * EuclideanDomain.gcdB u g1) := by ring
      _ = (unit_g⁻¹ : Fld[X]ˣ) * (unit_g : Fld[X]) := by rw [← hbez]
      _ = 1 := Units.inv_mul unit_g
  -- Step E: Disjoint support degree bounds `2^r * u.natDegree ≤ H_b.natDegree` & `2^r * g1.natDegree ≤ H_b.natDegree`!
  have hdisj_supp : ∀ n, (Nlo * g1 ^ (2 ^ r)).coeff n ≠ 0 → ¬ (2 ^ r ∣ n) := by
    intro n hn hdvd
    rw [coeff_mul] at hn
    obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hsum := Finset.mem_antidiagonal.mp hab
    have ha_ne : Nlo.coeff a ≠ 0 := left_ne_zero_of_mul hterm
    have hb_ne : (g1 ^ (2 ^ r)).coeff b ≠ 0 := right_ne_zero_of_mul hterm
    rw [coeff_pow_two_pow] at hb_ne
    have hb_dvd : 2 ^ r ∣ b := by by_contra h; rw [if_neg h] at hb_ne; exact hb_ne rfl
    have ha_rng := hNlo_supp a ha_ne
    have ha_dvd : 2 ^ r ∣ a := (Nat.dvd_add_left hb_dvd).mp (by rwa [hsum])
    obtain ⟨k, hk⟩ := ha_dvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  have hu_deg : 2 ^ r * u.natDegree ≤ H_b.natDegree := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hne_lead : (u ^ (2 ^ r)).coeff (2 ^ r * u.natDegree) ≠ 0 := by
        rw [coeff_pow_two_pow, if_pos ⟨u.natDegree, rfl⟩, Nat.mul_div_right _ hpos]
        exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hu0)
      have hNlo_zero : (Nlo * g1 ^ (2 ^ r)).coeff (2 ^ r * u.natDegree) = 0 := by
        by_contra h; exact hdisj_supp _ h ⟨u.natDegree, rfl⟩
      have hHb_ne_c : (C c0 * H_b).coeff (2 ^ r * u.natDegree) ≠ 0 := by
        rw [hHb_closed, coeff_add, hNlo_zero, add_zero]; exact hne_lead
      have hle := le_natDegree_of_ne_zero hHb_ne_c
      exact hle.trans (natDegree_C_mul_le c0 H_b)
  have hg1_deg : 2 ^ r * g1.natDegree ≤ H_b.natDegree := slice2r_natDegree_le H_b r 1
  -- Step F: Define Wronskian eliminant `E := g1.derivative * R + g1 * R.derivative`!
  let E : Fld[X] := g1.derivative * R + g1 * R.derivative
  have hR_eq : R = u + Lr * g1 := by
    dsimp only [u]; have := CharTwo.add_self_eq_zero (Lr * g1); linear_combination -this
  have hE_alt : E = g1.derivative * u + g1 * u.derivative + C cr * g1 ^ 2 := by
    dsimp only [E]
    rw [hR_eq, derivative_add, derivative_mul, hLr_der]
    have := CharTwo.add_self_eq_zero (g1.derivative * Lr * g1)
    linear_combination this
  have hE_ne : E ≠ 0 := by
    intro hE0
    have hE0' := hE0
    rw [hE_alt] at hE0'
    have hdvd_gu : g1 ∣ g1.derivative * u := by
      refine ⟨u.derivative + C cr * g1, ?_⟩
      have hsum : g1.derivative * u + g1 * (u.derivative + C cr * g1) = 0 := by
        linear_combination hE0'
      have hself := CharTwo.add_self_eq_zero (g1 * (u.derivative + C cr * g1))
      calc g1.derivative * u
          = g1.derivative * u + (g1 * (u.derivative + C cr * g1) + g1 * (u.derivative + C cr * g1)) := by
              rw [hself, add_zero]
        _ = (g1.derivative * u + g1 * (u.derivative + C cr * g1)) + g1 * (u.derivative + C cr * g1) := by ring
        _ = g1 * (u.derivative + C cr * g1) := by rw [hsum, zero_add]
    have hdvd_g1' : g1 ∣ g1.derivative := hcop.symm.dvd_of_dvd_mul_right hdvd_gu
    have hg1'_zero : g1.derivative = 0 := by
      by_contra hne'
      have hle := natDegree_le_of_dvd hdvd_g1' hne'
      have hlt : g1.derivative.natDegree < g1.natDegree := natDegree_derivative_lt (by
        intro h0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C] at hne'; exact hne' rfl)
      omega
    dsimp only [E] at hE0
    rw [hg1'_zero, zero_mul, zero_add] at hE0
    exact mul_ne_zero hg1_ne hR_der hE0
  have hE_deg : 2 ^ r * E.natDegree ≤ 2 * H_b.natDegree := by
    rw [hE_alt]
    have h1 : (g1.derivative * u).natDegree ≤ g1.natDegree + u.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right ((natDegree_derivative_le g1).trans (Nat.sub_le _ _)) _)
    have h2 : (g1 * u.derivative).natDegree ≤ g1.natDegree + u.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_left ((natDegree_derivative_le u).trans (Nat.sub_le _ _)) _)
    have h3 : (C cr * g1 ^ 2).natDegree ≤ 2 * g1.natDegree :=
      (natDegree_C_mul_le cr _).trans (by rw [natDegree_pow])
    have htot : (g1.derivative * u + g1 * u.derivative + C cr * g1 ^ 2).natDegree ≤
        max (g1.natDegree + u.natDegree) (2 * g1.natDegree) := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (h3.trans (le_max_right _ _)))
      exact (natDegree_add_le _ _).trans (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _)))
    rcases le_max_iff.mp htot with hle | hle <;> nlinarith
  -- Step G: Multiplicity lower bound `2 * ((R.map ι).rootMultiplicity a / 2) ≤ (E.map ι).rootMultiplicity a`!
  refine ⟨E, hE_ne, hE_deg, fun a => ?_⟩
  let ι := algebraMap Fld (AlgebraicClosure Fld)
  have hRE : R.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (by
    intro h0; rw [h0, derivative_zero] at hR_der; exact hR_der rfl)
  have hEE : E.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hE_ne
  set q := (R.map ι).rootMultiplicity a / 2
  have h2q_le : 2 * q ≤ (R.map ι).rootMultiplicity a := by omega
  have hdvd_R : (X - C a) ^ (2 * q) ∣ R.map ι :=
    (pow_dvd_pow _ h2q_le).trans (pow_rootMultiplicity_dvd (R.map ι) a)
  rcases hdvd_R with ⟨Q, hQ⟩
  have hdvd_R' : (X - C a) ^ (2 * q) ∣ (R.map ι).derivative := by
    refine ⟨Q.derivative, ?_⟩
    rw [hQ, derivative_mul, mul_comm 2 q, pow_mul, char2_deriv_sq, zero_mul, zero_add]
  have hE_map : E.map ι = (g1.derivative).map ι * R.map ι + g1.map ι * (R.map ι).derivative := by
    dsimp only [E]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, derivative_map]
  have hdvd_E : (X - C a) ^ (2 * q) ∣ E.map ι := by
    rw [hE_map]
    exact dvd_add (dvd_mul_of_dvd_right ⟨Q, hQ⟩ _) (dvd_mul_of_dvd_right hdvd_R' _)
  exact (le_rootMultiplicity_iff hEE).mpr hdvd_E

/-! ### Part 2: Six Exact Unbounded-`ℕ` Pointwise Inequalities (`r = 1..5` and `W = R^64`) -/

/-- Pointwise bound for `r = 1` (`2^r = 2`): `8 * mp ≤ 2 * sb + E`. -/
theorem pt_r1 (mp sb k sl : ℕ)
    (hbal : 2 * sb + 2 * k = 10 * mp + sl) :
    8 * mp ≤ 2 * sb + 2 * (2 * (k / 2)) := by
  omega

/-- Pointwise bound for `r = 2` (`2^r = 4`): `6 * mp ≤ 2 * sb + E`. -/
theorem pt_r2 (mp sb k sl : ℕ)
    (hbal : 2 * sb + 4 * k = 10 * mp + sl) :
    6 * mp ≤ 2 * sb + 4 * (2 * (k / 2)) := by
  omega

/-- Pointwise bound for `r = 3` (`2^r = 8`): `16 * iExt + 8 * iE2 + 8 * mp ≤ 8 * sb + E`. -/
theorem pt_r3 (mp sb k sl iExt iE2 : ℕ)
    (hbal : 2 * sb + 8 * k = 10 * mp + sl)
    (hdisj : iExt + iE2 ≤ 1)
    (hext : iExt = 1 → 3 ≤ sb ∧ 1 ≤ mp)
    (he2 : iE2 = 1 → 2 ≤ sb) :
    16 * iExt + 8 * iE2 + 8 * mp ≤ 8 * sb + 8 * (2 * (k / 2)) := by
  by_cases h1 : iExt = 1
  · have := hext h1; omega
  · by_cases h2 : iE2 = 1
    · have := he2 h2; omega
    · omega

/-- Pointwise bound for `r = 4` (`2^r = 16`): `32 * iExt + 24 * mp ≤ 24 * sb + 3 * E + 4 * sl`. -/
theorem pt_r4 (mp sb k sl iExt : ℕ)
    (hbal : 2 * sb + 16 * k = 10 * mp + sl)
    (hi : iExt ≤ 1)
    (hext : iExt = 1 → 3 ≤ sb ∧ 1 ≤ mp) :
    32 * iExt + 24 * mp ≤ 24 * sb + 3 * (16 * (2 * (k / 2))) + 4 * sl := by
  by_cases h1 : iExt = 1
  · have := hext h1; omega
  · omega

/-- Pointwise bound for `r = 5` (`2^r = 32`): `192 * iExt + 128 * iE2 + 4 * mp ≤ 52 * sb + E + 6 * sl`. -/
theorem pt_r5 (mp sb k sl iExt iE2 : ℕ)
    (hbal : 2 * sb + 32 * k = 10 * mp + sl)
    (hdisj : iExt + iE2 ≤ 1)
    (hext : iExt = 1 → 3 ≤ sb ∧ 1 ≤ mp)
    (he2 : iE2 = 1 → 2 ≤ sb) :
    192 * iExt + 128 * iE2 + 4 * mp ≤ 52 * sb + 32 * (2 * (k / 2)) + 6 * sl := by
  by_cases h1 : iExt = 1
  · have := hext h1; omega
  · by_cases h2 : iE2 = 1
    · have := he2 h2; omega
    · omega

/-- Pointwise bound for `W = R ^ 64` (covers `H_b' = 0` AND all `r ≥ 6`):
`160 * iExt + 64 * iE2 ≤ 32 * sb + 64 * k`. -/
theorem pt_r64 (mp sb k sl iExt iE2 : ℕ)
    (hbal : 2 * sb + 64 * k = 10 * mp + sl)
    (hdisj : iExt + iE2 ≤ 1)
    (hext : iExt = 1 → 3 ≤ sb ∧ 1 ≤ mp)
    (he2 : iE2 = 1 → 2 ≤ sb) :
    160 * iExt + 64 * iE2 ≤ 32 * sb + 64 * k := by
  by_cases h1 : iExt = 1
  · have := hext h1; omega
  · by_cases h2 : iE2 = 1
    · have := he2 h2; omega
    · omega

/-! ### Part 3: Sharpened Pointwise `step0B_bound2_zm6411` -/

/-- Sharpened pointwise `STEP 0B` bound for `64.11`:
1. Tightens `5 * e2` in `h16Strong` to `5 * (if e2 = 1 ∧ 1 ≤ c then 1 else 0)` (`e2_exc`);
2. Decomposes every odd-multiplicity root of `D.gj 2` into `s2e + n0 + e1 + L/2 + erem + d2 + iExt + iE2`;
3. Proves `iExt = 1 → 3 ≤ g ∧ 1 ≤ a1 + d2` and `iE2 = 1 → 2 ≤ g`. -/
theorem step0B_bound2_zm6411
    (n0 m1 e1 e2 erem d2 L nu a1 g b rF c : ℕ)
    (hL : L % 2 = 0) (hn0 : n0 ≤ 1) (hm1 : m1 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (hd2 : d2 ≤ 1) (hnu : nu ≤ 1) (hb : b ≤ 1)
    (hpt : (n0 = 0 ∧ m1 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ nu = 0 ∧ L = 0) ∨
           (n0 = 1 ∧ m1 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ nu = 1 ∧ L = 0) ∨
           (n0 = 0 ∧ m1 = 1 ∧ e1 = 0 ∧ e2 = 0 ∧ nu = 1 ∧ L = 0) ∨
           (n0 = 0 ∧ m1 = 0 ∧ e1 = 1 ∧ e2 = 0 ∧ nu = 1 ∧ L = 0) ∨
           (n0 = 0 ∧ m1 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ nu = 1) ∨
           (n0 = 0 ∧ m1 = 0 ∧ e1 = 0 ∧ e2 = 1 ∧ nu = 1))
    (hS : g ≤ (n0 + e1 + e2) + (L + e1 + 2 * e2 + erem) + 5 * (a1 + d2))
    (htot : c + rF + (n0 + e1 + e2) = 2 * g + b)
    (hrF_k2hit : nu = 1 → n0 = 0 → m1 = 0 → e1 = 0 → e2 = 0 → L ≤ rF + 8 * erem)
    (hrF_k2mis : e2 = 1 → L ≤ rF + 5 + 8 * erem)
    (hirr_a1 : (m1 = 1 ∨ (nu = 1 ∧ n0 = 0 ∧ m1 = 0 ∧ e1 = 0 ∧ e2 = 0)) → d2 = 0 → a1 = 0)
    (hk1_c0 : m1 = 1 → d2 = 0 → erem = 0 → c = 0)
    (hode_raw : (rF + 3 * (3 * (n0 + e1 + e2) + 2 * m1 + c)) % 4 = 0 ∨
                (rF + 3 * (3 * (n0 + e1 + e2) + 2 * m1 + c)) % 4 = 1)
    (htri : 1 ≤ a1 ∨ 1 ≤ d2 →
      let m0 := n0 + e1 + e2
      let vc0 :=
        if nu = 1 ∧ ((n0 = 0 ∧ m1 = 0 ∧ e1 = 0 ∧ e2 = 0) ∨ e2 = 1) then min c (L + 3)
        else if m1 = 1 ∨ e1 = 1 then min c 1
        else 0
      let t1 := 8 * a1 + 8 * d2 + 3 * m0 + 2 * m1 + vc0
      let t3 := 3 * nu + rF
      let t4 := 4 * d2 + 3 * m0 + 2 * m1 + c
      t4 > t3 → t1 ≤ t3)
    (hext_simple : nu = 0 → c = 1 → (1 ≤ a1 ∨ 1 ≤ d2) → 5 ≤ rF) :
    let s2e := if (nu = 0 ∨ e2 = 1) ∧ c = 1 then (1 : ℕ) else 0
    let e2_exc := if e2 = 1 ∧ 1 ≤ c then (1 : ℕ) else 0
    let iExt := if nu = 0 ∧ c % 2 = 1 ∧ 3 ≤ c ∧ erem = 0 then (1 : ℕ) else 0
    let iE2 := if e2 = 1 ∧ L = 0 ∧ c % 2 = 1 ∧ 3 ≤ c then (1 : ℕ) else 0
    ((c : ℤ) - rF + 3 * (s2e : ℤ) ≤
      n0 - m1 + 4 * e1 + 5 * (e2_exc : ℤ) + 3 * erem + 2 * L - d2) ∧
    (c % 2 ≤ s2e + n0 + e1 + L / 2 + erem + d2 + iExt + iE2) ∧
    (iExt = 1 → 3 ≤ g ∧ 1 ≤ a1 + d2) ∧
    (iE2 = 1 → 2 ≤ g) := by
  dsimp only
  rcases hpt with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- Exterior: nu = 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hc1 : c = 1
      · rw [if_pos ⟨Or.inl rfl, hc1⟩]
        by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
        · have h5 := hext_simple rfl hc1 h; omega
        · rw [hc1] at hode_raw; omega
      · rw [if_neg (by omega : ¬((0 = 0 ∨ 0 = 1) ∧ c = 1))]
        by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
        · have htr := htri h
          simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
            false_or, or_false, one_ne_zero, zero_ne_one] at htr
          omega
        · omega
    · split_ifs <;> omega
    · intro hExt
      have hc : c % 2 = 1 ∧ 3 ≤ c ∧ erem = 0 := by
        split_ifs at hExt with h
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      have hmp : 1 ≤ a1 + d2 := by omega
      have htr := htri (by omega)
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
        false_or, or_false, one_ne_zero, zero_ne_one] at htr
      omega
    · intro hE2; simp at hE2
  · -- n0 = 1
    refine ⟨?_, by split_ifs <;> omega, by intro h; simp at h, by intro h; simp at h⟩
    have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
    rw [if_neg hne]
    by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
    · have htr := htri h
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
        false_or, or_false, one_ne_zero, zero_ne_one] at htr
      omega
    · omega
  · -- m1 = 1
    refine ⟨?_, ?_, by intro h; simp at h, by intro h; simp at h⟩
    · have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
      rw [if_neg hne]
      by_cases hd : d2 = 0
      · have ha0 := hirr_a1 (Or.inl rfl) hd
        by_cases he : erem = 0
        · have hc0 := hk1_c0 rfl hd he; omega
        · omega
      · have htr := htri (Or.inr (by omega))
        simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
          false_or, or_false, one_ne_zero, zero_ne_one] at htr
        omega
    · by_cases hd : d2 = 0
      · by_cases he : erem = 0
        · have hc0 := hk1_c0 rfl hd he; split_ifs <;> omega
        · split_ifs <;> omega
      · split_ifs <;> omega
  · -- e1 = 1
    refine ⟨?_, by split_ifs <;> omega, by intro h; simp at h, by intro h; simp at h⟩
    have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
    rw [if_neg hne]
    by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
    · have htr := htri h
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
        false_or, or_false, one_ne_zero, zero_ne_one] at htr
      omega
    · omega
  · -- I2U (k2hit)
    have hrF := hrF_k2hit rfl rfl rfl rfl rfl
    refine ⟨?_, ?_, by intro h; simp at h, by intro h; simp at h⟩
    · have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
      rw [if_neg hne]
      by_cases hd : d2 = 0
      · have ha0 := hirr_a1 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hd; omega
      · have htr := htri (Or.inr (by omega))
        simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
          false_or, or_false, one_ne_zero, zero_ne_one] at htr
        omega
    · by_cases hd : d2 = 0
      · have ha0 := hirr_a1 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hd
        by_cases hL0 : L = 0
        · by_cases he0 : erem = 0
          · by_cases hodd : c % 2 = 1
            · have hc1 : c = 1 := by omega
              rw [hc1] at hode_raw; omega
            · omega
          · omega
        · omega
      · omega
  · -- I2noU (e2 = 1)
    have hrF := hrF_k2mis rfl
    refine ⟨?_, ?_, by intro h; simp at h, ?_⟩
    · by_cases hc0 : c = 0
      · subst hc0
        have he2_0 : (if 1 = 1 ∧ 1 ≤ (0 : ℕ) then (1 : ℕ) else 0) = 0 := if_neg (by omega)
        have hs2e_0 : (if (1 = 0 ∨ 1 = 1) ∧ (0 : ℕ) = 1 then (1 : ℕ) else 0) = 0 := if_neg (by omega)
        rw [he2_0, hs2e_0]
        by_cases hd : d2 = 0
        · omega
        · have htr := htri (Or.inr (by omega))
          simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
            false_or, or_false, one_ne_zero, zero_ne_one] at htr
          omega
      · have he2_1 : (if 1 = 1 ∧ 1 ≤ c then (1 : ℕ) else 0) = 1 := if_pos ⟨rfl, by omega⟩
        rw [he2_1]
        by_cases hc1 : c = 1
        · rw [if_pos ⟨Or.inr rfl, hc1⟩]; omega
        · rw [if_neg (by omega : ¬((1 = 0 ∨ 1 = 1) ∧ c = 1))]
          by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
          · have htr := htri h
            simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or,
              false_or, or_false, one_ne_zero, zero_ne_one] at htr
            omega
          · have hsplit : (c : ℤ) - rF ≤ 5 + 3 * erem + 2 * L ∨ (c = 6 + 2 * L ∧ rF = 0 ∧ d2 = 0) := by omega
            rcases hsplit with hok | ⟨hc, hrF0, hd20⟩
            · omega
            · rw [hc, hrF0] at hode_raw; omega
    · split_ifs <;> omega
    · intro hE2
      have hc3 : 3 ≤ c := by
        split_ifs at hE2 with h
        exact h.2.2.2
      omega

/-! ### Part 4: Unified `64.11` `ZeroMiddleFinalFive` Refutation (`plan13` & `plan16`, `A = 1,482,028`) -/

/-- Unified `64.11` rational witness constraints shared by all 5 `Remaining` branches
(`bCase = 0` and all 4 `bCase = 2` branches) together with our 6-case Wronskian dichotomy. -/
structure CommonWronskian6411
    (wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
     s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2 : ℚ) : Prop where
  nn_n0 : 0 ≤ n0
  nn_n1 : 0 ≤ n1
  nn_n2 : 0 ≤ n2
  nn_n3 : 0 ≤ n3
  nn_nt : 0 ≤ nt
  nn_a0 : 0 ≤ a0
  nn_a1 : 0 ≤ a1
  nn_a2 : 0 ≤ a2
  nn_a3 : 0 ≤ a3
  nn_p : 0 ≤ pDeg
  nn_g2 : 0 ≤ g2Deg
  nn_M20 : 0 ≤ M20Deg
  nn_e1 : 0 ≤ e1
  nn_e2 : 0 ≤ e2
  nn_erem : 0 ≤ erem
  nn_H1 : 0 ≤ H1Deg
  nn_D1 : 0 ≤ D1Deg
  nn_s2e : 0 ≤ s2e
  nn_tax : 0 ≤ tax
  nn_exc : 0 ≤ exc
  nn_fin1 : 0 ≤ fin1
  nn_Sb : 0 ≤ SbDeg
  nn_Hb : 0 ≤ HbDeg
  nn_W : 0 ≤ WDeg
  nn_e2exc : 0 ≤ e2_exc
  nn_text : 0 ≤ tax_ext
  nn_te2 : 0 ≤ tax_e2
  n_sum : n0 + n1 + n2 + n3 = 2097152
  a0_le : a0 ≤ n0
  a1_le : a1 ≤ n1
  a2_le : a2 ≤ n2
  a3_le : a3 ≤ n3
  a_lo : 1482028 ≤ a0 + a1 + a2 + a3
  a_hi : a0 + a1 + a2 + a3 ≤ 1482999
  wf_lo : 5242874 ≤ wf
  wf_hi : wf ≤ 5520570 + 2 * n3
  fin1_le : fin1 ≤ n1
  fin1_b : fin1 ≤ e1 + erem + D1Deg
  tangent : 6 * n0 + 3 * (n1 - fin1) ≤ 31830
  alphabet : fin1 + 2 * exc + 6 * n3 ≤ 89241
  charge : exc + 3 * n3 ≤ 44620
  gap_hi : wf + a0 - a1 - 3 * a2 - 5 * a3 - 1048574 ≤ 22999
  tax_h10 : 3 * tax ≤ g2Deg + 2 * (n0 + n3 + (wf - a1 - 3 * a2 - 5 * a3 - 1048574) + a1)
  M20_eq : n2 + 3 * n3 + 2 * nt + e1 + e2 + erem = M20Deg
  D1_le : D1Deg ≤ pDeg
  Res_col1a : 8 * M20Deg + H1Deg - g2Deg ≤ 8 * wf - 20 * 1048575 + 4
  g2_hi : g2Deg ≤ wf - 5 * 1048575 + 1
  pM20_g2 : 2 * pDeg + 2 * M20Deg - g2Deg ≤ wf - 1048575
  e2exc_e2 : e2_exc ≤ e2
  e2exc_ex : e2_exc ≤ exc + n3
  h16_new : g2Deg - H1Deg + 2 * n1 + 3 * n2 - n3 - 4 * nt - n0 - 6 * e1 - 3 * e2 - 5 * e2_exc - 3 * erem + D1Deg + 3 * s2e ≤ 0
  tax_old : 3 * tax ≤ g2Deg + 2 * (s2e + n0 + e1 + n3 + nt + erem + D1Deg)
  tax_new : tax ≤ s2e + n0 + e1 + n3 + nt + erem + D1Deg + tax_ext + tax_e2
  taxe2_e2 : tax_e2 ≤ e2
  taxe2_ex : tax_e2 ≤ exc
  SbHb_eq : 2 * SbDeg + HbDeg = g2Deg + H1Deg + n0 - n1 - 3 * n2 - 3 * n3 + 2 * e1 + 4 * e2
  SbW_eq : 2 * SbDeg + WDeg = 10 * pDeg + 2 * n0 + 4 * n3 + 4 * nt + 4 * e1 + 6 * e2 + 2 * erem
  wronskian_cases :
    (160 * tax_ext + 64 * tax_e2 ≤ 32 * SbDeg + WDeg) ∨
    (2097152 ≤ WDeg ∧ 8 * pDeg ≤ 2 * SbDeg + 2 * HbDeg) ∨
    (2097152 ≤ WDeg ∧ 6 * pDeg ≤ 2 * SbDeg + 2 * HbDeg) ∨
    (2097152 ≤ WDeg ∧ 16 * tax_ext + 8 * tax_e2 + 8 * pDeg ≤ 8 * SbDeg + 2 * HbDeg) ∨
    (2097152 ≤ WDeg ∧ 32 * tax_ext + 24 * pDeg ≤ 24 * SbDeg + 6 * HbDeg + 4 * (2 * n0 + 4 * n3 + 4 * nt + 4 * e1 + 6 * e2 + 2 * erem)) ∨
    (2097152 ≤ WDeg ∧ 192 * tax_ext + 128 * tax_e2 + 4 * pDeg ≤ 52 * SbDeg + 2 * HbDeg + 6 * (2 * n0 + 4 * n3 + 4 * nt + 4 * e1 + 6 * e2 + 2 * erem))

/-- Exact `plan13` (`A = 1,482,028`) failure predicate (bit-for-bit from `ZeroMiddleHybridAffine6407`). -/
def Failure13_6411 (wf tax n0 n1 n3 exc : ℚ) : Prop :=
  (1361055299 - 4400 * tax - 3400 * n0 - 3400 * n1 - 3400 * exc < 0) ∨
  (1361055300 - (wf - 5242874) - 4399 * tax - 3400 * n0 - 3400 * n1 - 3400 * exc < 0) ∨
  (-254746342343 + 1000000 * (wf - 5242874) - 89586 * tax + 2345076 * n0 + 1172461 * n1 - 1113598 * n3 + 9 * exc ≤ 0)

/-- Exact `plan16` (`A = 1,482,028`) failure predicate (bit-for-bit from `ZeroMiddleHybridAffine6407`). -/
def Failure16_6411 (wf tax n0 n1 n3 exc : ℚ) : Prop :=
  (952528994 - 3080 * tax - 2380 * n0 - 2380 * n1 - 2380 * exc < 0) ∨
  (952528995 - (wf - 5242874) - 3079 * tax - 2380 * n0 - 2380 * n1 - 2380 * exc < 0) ∨
  (-254794453680 + 1000000 * (wf - 5242874) - 89595 * tax + 2345123 * n0 + 1172450 * n1 - 1113486 * n3 + 11 * exc ≤ 0)

/-- Non-circular degree bound `HbDeg + 16 < N` (does not require `wronskian_cases`). -/
theorem HbDeg_lt_N_sub_16_raw
    {wf n0 n1 n2 n3 nt g2Deg M20Deg e1 e2 erem H1Deg exc fin1 SbDeg HbDeg : ℚ}
    (nn_n0 : 0 ≤ n0) (nn_n3 : 0 ≤ n3) (nn_nt : 0 ≤ nt) (nn_e1 : 0 ≤ e1) (nn_e2 : 0 ≤ e2)
    (nn_erem : 0 ≤ erem) (nn_exc : 0 ≤ exc) (nn_fin1 : 0 ≤ fin1) (nn_Sb : 0 ≤ SbDeg)
    (n_sum : n0 + n1 + n2 + n3 = 2097152)
    (wf_hi : wf ≤ 5520570 + 2 * n3)
    (fin1_le : fin1 ≤ n1)
    (tangent : 6 * n0 + 3 * (n1 - fin1) ≤ 31830)
    (alphabet : fin1 + 2 * exc + 6 * n3 ≤ 89241)
    (M20_eq : n2 + 3 * n3 + 2 * nt + e1 + e2 + erem = M20Deg)
    (Res_col1a : 8 * M20Deg + H1Deg - g2Deg ≤ 8 * wf - 20 * 1048575 + 4)
    (g2_hi : g2Deg ≤ wf - 5 * 1048575 + 1)
    (SbHb_eq : 2 * SbDeg + HbDeg = g2Deg + H1Deg + n0 - n1 - 3 * n2 - 3 * n3 + 2 * e1 + 4 * e2) :
    HbDeg + 16 < 2097152 := by
  linarith only [n_sum, wf_hi, fin1_le, tangent, alphabet, M20_eq, Res_col1a, g2_hi,
    SbHb_eq, nn_n0, nn_n3, nn_nt, nn_e1, nn_e2, nn_erem, nn_exc, nn_fin1, nn_Sb]

/-- Automatic degree bound `HbDeg + 16 < N` from the unified `CommonWronskian6411` rows. -/
theorem HbDeg_lt_N_sub_16
    {wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
     s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2 : ℚ}
    (h : CommonWronskian6411 wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
         s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2) :
    HbDeg + 16 < 2097152 := by
  linarith only [h.n_sum, h.wf_hi, h.fin1_le, h.tangent, h.alphabet, h.M20_eq, h.Res_col1a, h.g2_hi,
    h.SbHb_eq, h.nn_n0, h.nn_n3, h.nn_nt, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_exc, h.nn_fin1, h.nn_Sb]

/-- Refutation of `Failure13_6411` across all 5 `Remaining` branches (`≥ +801 WF` worst-case margin). -/
theorem impossible_low_6411
    {wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
     s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2 : ℚ}
    (h : CommonWronskian6411 wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
         s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2)
    (hfail : Failure13_6411 wf tax n0 n1 n3 exc) : False := by
  rcases hfail with ha | ha | ha
  · linarith only [ha, h.nn_n0, h.nn_n3, h.nn_exc, h.nn_a0, h.nn_a3, h.wf_hi, h.tangent, h.alphabet,
      h.a_hi, h.a3_le, h.g2_hi, h.gap_hi, h.tax_h10]
  · linarith only [ha, h.nn_n0, h.nn_n3, h.nn_exc, h.nn_a0, h.nn_a3, h.wf_hi, h.tangent, h.alphabet,
      h.a_hi, h.a3_le, h.g2_hi, h.gap_hi, h.tax_h10]
  · rcases h.wronskian_cases with hc | ⟨hW, hc⟩ | ⟨hW, hc⟩ | ⟨hW, hc⟩ | ⟨hW, hc⟩ | ⟨hW, hc⟩
    · -- Case W = R^64 (margin +801.4 WF)
      linarith only [ha, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.charge, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]
    · -- Case r = 1 (margin +20001.5 WF)
      linarith only [ha, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.wf_hi, h.D1_le, h.Res_col1a,
        h.g2_hi, h.e2exc_e2, h.h16_new, h.tax_old,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb]
    · -- Case r = 2 (margin +4734.8 WF)
      linarith only [ha, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.Res_col1a, h.g2_hi,
        h.e2exc_e2, h.h16_new, h.tax_old,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb]
    · -- Case r = 3 (margin +7400.6 WF)
      linarith only [ha, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex, h.charge,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]
    · -- Case r = 4 (margin +3758.4 WF)
      linarith only [ha, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.charge, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]
    · -- Case r = 5 (margin +1529.5 WF)
      linarith only [ha, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.charge, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]

/-- Refutation of `Failure16_6411` across all 5 `Remaining` branches (`≥ +829 WF` worst-case margin). -/
theorem impossible_hi_6411
    {wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
     s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2 : ℚ}
    (h : CommonWronskian6411 wf tax n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg g2Deg M20Deg e1 e2 erem H1Deg D1Deg
         s2e exc fin1 SbDeg HbDeg WDeg e2_exc tax_ext tax_e2)
    (hgap : (5506159 : ℚ) ≤ wf + 4 * n0 + 2 * n1)
    (hfail : Failure16_6411 wf tax n0 n1 n3 exc) : False := by
  rcases hfail with ha | ha | ha
  · linarith only [ha, h.nn_n0, h.nn_n3, h.nn_exc, h.nn_a0, h.nn_a3, h.wf_hi, h.tangent, h.alphabet,
      h.a_hi, h.a3_le, h.g2_hi, h.gap_hi, h.tax_h10]
  · linarith only [ha, h.nn_n0, h.nn_n3, h.nn_exc, h.nn_a0, h.nn_a3, h.wf_hi, h.tangent, h.alphabet,
      h.a_hi, h.a3_le, h.g2_hi, h.gap_hi, h.tax_h10]
  · rcases h.wronskian_cases with hc | ⟨hW, hc⟩ | ⟨hW, hc⟩ | ⟨hW, hc⟩ | ⟨hW, hc⟩ | ⟨hW, hc⟩
    · -- Case W = R^64 (margin +828.9 WF)
      linarith only [ha, hgap, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.charge, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]
    · -- Case r = 1
      linarith only [ha, hgap, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.wf_hi, h.D1_le, h.Res_col1a,
        h.g2_hi, h.e2exc_e2, h.h16_new, h.tax_old,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb]
    · -- Case r = 2
      linarith only [ha, hgap, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.Res_col1a, h.g2_hi,
        h.e2exc_e2, h.h16_new, h.tax_old,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb]
    · -- Case r = 3
      linarith only [ha, hgap, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex, h.charge,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]
    · -- Case r = 4
      linarith only [ha, hgap, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.charge, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]
    · -- Case r = 5
      linarith only [ha, hgap, hW, hc, h.n_sum, h.M20_eq, h.SbHb_eq, h.SbW_eq, h.charge, h.Res_col1a, h.g2_hi,
        h.pM20_g2, h.e2exc_e2, h.e2exc_ex, h.h16_new, h.tax_new, h.taxe2_e2, h.taxe2_ex,
        h.nn_n0, h.nn_n1, h.nn_n3, h.nn_nt, h.nn_p, h.nn_e1, h.nn_e2, h.nn_erem, h.nn_D1, h.nn_s2e,
        h.nn_exc, h.nn_Sb, h.nn_Hb, h.nn_e2exc, h.nn_text, h.nn_te2]

end B6411ZeroMiddleWronskian
end ProximityPrize.SubmissionBinaryLower
