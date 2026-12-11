import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileCoordinates1
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
set_option Elab.async false
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace B6407Table4NonK

private lemma char2_add_pow_two {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2]; ring

private lemma char2_add_pow_pow2 {R : Type*} [CommRing R] [CharP R 2] :
    ∀ (k : ℕ) (a b : R), (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k)
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ, pow_mul, char2_add_pow_pow2 k, char2_add_pow_two, ← pow_mul, ← pow_mul]

private lemma char2_derivative_derivative {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    p.derivative.derivative = 0 := by
  apply Polynomial.ext; intro n
  rw [coeff_derivative, coeff_derivative, coeff_zero]
  have h2 : (((n + 1 : ℕ) : R) + 1) * ((n : R) + 1) = 0 := by
    have hmul : (((n + 1 : ℕ) : R) + 1) * ((n : R) + 1) = (((n + 2) * (n + 1) : ℕ) : R) := by
      push_cast; ring
    rw [hmul]
    obtain ⟨m, hm⟩ : 2 ∣ (n + 1) * (n + 2) := Nat.two_dvd_mul_add_one (n + 1)
    have hm' : (n + 2) * (n + 1) = 2 * m := by rw [mul_comm]; exact hm
    rw [hm', Nat.cast_mul, Nat.cast_ofNat, @CharTwo.two_eq_zero R _ _, zero_mul]
  calc p.coeff (n + 1 + 1) * (((n + 1 : ℕ) : R) + 1) * ((n : R) + 1)
      = p.coeff (n + 1 + 1) * ((((n + 1 : ℕ) : R) + 1) * ((n : R) + 1)) := by ring
    _ = 0 := by rw [h2, mul_zero]

private lemma exists_sq_of_even_coeffs (p : Fld[X]) (heven : ∀ n, p.coeff n ≠ 0 → 2 ∣ n) :
    ∃ q : Fld[X], q ^ 2 = p := by
  let rt2 : Fld → Fld := fun a => (frobEquiv Fld).symm a
  have hrt2 : ∀ a : Fld, (rt2 a) ^ 2 = a := fun a => frobEquiv_symm_sq a
  let q : Fld[X] := ∑ k ∈ Finset.range (p.natDegree / 2 + 1), monomial k (rt2 (p.coeff (2 * k)))
  refine ⟨q, ?_⟩
  have hpow2_sum : ∀ (s : Finset ℕ) (g : ℕ → Fld),
      (∑ k ∈ s, monomial k (g k)) ^ 2 = ∑ k ∈ s, monomial (2 * k) ((g k) ^ 2) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, zero_pow (by norm_num : 2 ≠ 0)]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, char2_add_pow_two, ih, Finset.sum_insert ha, monomial_pow, mul_comm a 2]
  dsimp only [q]; rw [hpow2_sum]
  apply Polynomial.ext; intro n
  rw [finset_sum_coeff]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    by_cases hm : m < p.natDegree / 2 + 1
    · rw [Finset.sum_eq_single m]
      · rw [coeff_monomial, Finsupp.single_eq_same, hrt2]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr hm) h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      apply Finset.sum_eq_zero; intro k hk
      have := Finset.mem_range.mp hk
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  · have h0 : p.coeff n = 0 := by by_contra h; exact h2 (heven n h)
    rw [h0]
    apply Finset.sum_eq_zero; intro k _
    rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]

private lemma exists_sq_of_derivative_eq_zero (p : Fld[X]) (hp : p.derivative = 0) :
    ∃ q : Fld[X], q ^ 2 = p := by
  apply exists_sq_of_even_coeffs p
  intro n hne
  by_contra hodd
  have hn1 : 1 ≤ n := by omega
  have hcoeff := congrArg (fun f : Fld[X] => f.coeff (n - 1)) hp
  rw [coeff_derivative, coeff_zero, show n - 1 + 1 = n by omega] at hcoeff
  have hcast : ((n - 1 : ℕ) : Fld) + 1 = 1 := by
    have hmod : n - 1 = 2 * (n / 2) := by omega
    rw [hmod, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul, zero_add]
  rw [hcast, mul_one] at hcoeff
  exact hne hcoeff

private lemma linearized_derivative_eq_C (L : Fld[X])
    (hlin : ∀ n, L.coeff n ≠ 0 → ∃ j, n = 2 ^ j) :
    L.derivative = C (L.coeff 1) := by
  apply Polynomial.ext; intro n
  rw [coeff_derivative, coeff_C]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hev : 2 ∣ (m + 2)
    · obtain ⟨k, hk⟩ := hev
      have h0 : ((m + 1 : ℕ) : Fld) + 1 = 0 := by
        have h1 : (((m + 1 : ℕ) : Fld) + 1) = ((m + 2 : ℕ) : Fld) := by push_cast; ring
        rw [h1, hk, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
      rw [h0, mul_zero]
    · have h0 : L.coeff (m + 1 + 1) = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := hlin (m + 1 + 1) hne
        cases j with
        | zero => omega
        | succ j' =>
          apply hev
          exact ⟨2 ^ j', by rw [pow_succ'] at hj; omega⟩
      rw [h0, zero_mul]

private lemma exists_linearized_tail (p : Fld[X])
    (hlin : ∀ n, p.coeff n ≠ 0 → ∃ j, n = 2 ^ j) :
    ∃ L : Fld[X], p = C (p.coeff 1) * X + L ^ 2 ∧ (∀ n, L.coeff n ≠ 0 → ∃ j, n = 2 ^ j) := by
  let tail : Fld[X] := p + C (p.coeff 1) * X
  have htail_even : ∀ n, tail.coeff n ≠ 0 → 2 ∣ n := by
    intro n hne
    have hcoeff : tail.coeff n = p.coeff n + (if n = 1 then p.coeff 1 else 0) := by
      change (p + C (p.coeff 1) * X).coeff n = _
      rw [coeff_add, coeff_C_mul, coeff_X]
      by_cases h1 : n = 1
      · subst h1; simp
      · have h1' : (1 : ℕ) ≠ n := fun h => h1 h.symm
        simp [h1, h1']
    rw [hcoeff] at hne
    by_cases hn1 : n = 1
    · subst hn1; simp only [↓reduceIte, CharTwo.add_self_eq_zero, ne_eq, not_true_eq_false] at hne
    · rw [if_neg hn1, add_zero] at hne
      obtain ⟨j, hj⟩ := hlin n hne
      cases j with
      | zero => omega
      | succ j' => exact ⟨2 ^ j', by rw [pow_succ'] at hj; omega⟩
  obtain ⟨L, hL2⟩ := exists_sq_of_even_coeffs tail htail_even
  have hp_eq : p = C (p.coeff 1) * X + L ^ 2 := by
    rw [hL2]; dsimp [tail]
    rw [add_comm p, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hL_lin : ∀ n, L.coeff n ≠ 0 → ∃ j, n = 2 ^ j := by
    intro n hne
    have h2n : (L ^ 2).coeff (2 * n) = (L.coeff n) ^ 2 := by
      have hsum : L = ∑ k ∈ Finset.range (L.natDegree + 1), monomial k (L.coeff k) := by
        apply Polynomial.ext; intro m
        rw [finset_sum_coeff]
        by_cases hm : m < L.natDegree + 1
        · rw [Finset.sum_eq_single m]
          · rw [coeff_monomial, Finsupp.single_eq_same]
          · intro k _ hk; rw [coeff_monomial, Finsupp.single_eq_of_ne hk.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hm) h
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          symm; apply Finset.sum_eq_zero; intro k hk
          have := Finset.mem_range.mp hk
          rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
      have hpow2 : ∀ (s : Finset ℕ) (g : ℕ → Fld),
          (∑ k ∈ s, monomial k (g k)) ^ 2 = ∑ k ∈ s, monomial (2 * k) ((g k) ^ 2) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, zero_pow (by norm_num : 2 ≠ 0)]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, char2_add_pow_two, ih, Finset.sum_insert ha, monomial_pow, mul_comm a 2]
      conv_lhs => rw [hsum, hpow2]
      rw [finset_sum_coeff]
      have hn_lt : n < L.natDegree + 1 :=
        Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hne)
      rw [Finset.sum_eq_single n]
      · rw [coeff_monomial, Finsupp.single_eq_same]
      · intro k _ hk; rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr hn_lt) h
    have hne2 : (L ^ 2).coeff (2 * n) ≠ 0 := by rw [h2n]; exact pow_ne_zero 2 hne
    rw [hL2] at hne2
    have hcoeff : tail.coeff (2 * n) = p.coeff (2 * n) := by
      change (p + C (p.coeff 1) * X).coeff (2 * n) = _
      rw [coeff_add, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero, add_zero]
    rw [hcoeff] at hne2
    obtain ⟨j, hj⟩ := hlin (2 * n) hne2
    cases j with
    | zero => omega
    | succ j' => exact ⟨j', by rw [pow_succ'] at hj; omega⟩
  exact ⟨L, hp_eq, hL_lin⟩

private lemma linearized_decomp_pow8 (p : Fld[X])
    (hlin : IsLinearized p) :
    ∃ (P1 P2 P3 L1 L2 L3 : Fld[X]) (d1 d2 d3 : Fld),
      p = P1 + L1 ^ (2 ^ 1) ∧ P1.natDegree ≤ 2 ^ (1 - 1) ∧ L1.derivative = C d1 ∧
      p = P2 + L2 ^ (2 ^ 2) ∧ P2.natDegree ≤ 2 ^ (2 - 1) ∧ L2.derivative = C d2 ∧
      p = P3 + L3 ^ (2 ^ 3) ∧ P3.natDegree ≤ 2 ^ (3 - 1) ∧ L3.derivative = C d3 := by
  obtain ⟨L1, hN1_raw, hL1_lin⟩ := exists_linearized_tail p hlin
  obtain ⟨L2, hL1_eq, hL2_lin⟩ := exists_linearized_tail L1 hL1_lin
  obtain ⟨L3, hL2_eq, hL3_lin⟩ := exists_linearized_tail L2 hL2_lin
  let P1 : Fld[X] := C (p.coeff 1) * X
  let P2 : Fld[X] := P1 + C (L1.coeff 1 ^ 2) * X ^ 2
  let P3 : Fld[X] := P2 + C (L2.coeff 1 ^ 4) * X ^ 4
  have hN1 : p = P1 + L1 ^ (2 ^ 1) := by simpa [P1] using hN1_raw
  have hN2 : p = P2 + L2 ^ (2 ^ 2) := by
    have hsq : L1 ^ 2 = C (L1.coeff 1 ^ 2) * X ^ 2 + L2 ^ (2 ^ 2) := by
      conv_lhs => rw [hL1_eq]
      rw [char2_add_pow_two, mul_pow, ← map_pow]; ring
    calc p = P1 + L1 ^ 2 := hN1_raw
      _ = P1 + (C (L1.coeff 1 ^ 2) * X ^ 2 + L2 ^ (2 ^ 2)) := by rw [hsq]
      _ = P2 + L2 ^ (2 ^ 2) := by dsimp only [P2]; rw [← add_assoc]
  have hN3 : p = P3 + L3 ^ (2 ^ 3) := by
    have hpow4 : L2 ^ (2 ^ 2) = C (L2.coeff 1 ^ 4) * X ^ 4 + L3 ^ (2 ^ 3) := by
      conv_lhs => rw [hL2_eq]
      rw [show (2 ^ 2 : ℕ) = 4 by rfl, char2_add_pow_four, mul_pow, ← map_pow]; ring
    calc p = P2 + L2 ^ (2 ^ 2) := hN2
      _ = P2 + (C (L2.coeff 1 ^ 4) * X ^ 4 + L3 ^ (2 ^ 3)) := by rw [hpow4]
      _ = P3 + L3 ^ (2 ^ 3) := by dsimp only [P3]; rw [← add_assoc]
  have hP1deg : P1.natDegree ≤ 2 ^ (1 - 1) := by
    dsimp [P1]; exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hP2deg : P2.natDegree ≤ 2 ^ (2 - 1) := by
    dsimp [P2]
    exact (natDegree_add_le _ _).trans (max_le (hP1deg.trans (by norm_num))
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
  have hP3deg : P3.natDegree ≤ 2 ^ (3 - 1) := by
    dsimp [P3]
    exact (natDegree_add_le _ _).trans (max_le (hP2deg.trans (by norm_num))
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 4)))
  exact ⟨P1, P2, P3, L1, L2, L3, L1.coeff 1, L2.coeff 1, L3.coeff 1,
    hN1, hP1deg, linearized_derivative_eq_C L1 hL1_lin,
    hN2, hP2deg, linearized_derivative_eq_C L2 hL2_lin,
    hN3, hP3deg, linearized_derivative_eq_C L3 hL3_lin⟩

private lemma Ndom_decomp_pow8 :
    ∃ (P1 P2 P3 L1 L2 L3 : Fld[X]) (d1 d2 d3 : Fld),
      Ndom = P1 + L1 ^ (2 ^ 1) ∧ P1.natDegree ≤ 2 ^ (1 - 1) ∧ L1.derivative = C d1 ∧
      Ndom = P2 + L2 ^ (2 ^ 2) ∧ P2.natDegree ≤ 2 ^ (2 - 1) ∧ L2.derivative = C d2 ∧
      Ndom = P3 + L3 ^ (2 ^ 3) ∧ P3.natDegree ≤ 2 ^ (3 - 1) ∧ L3.derivative = C d3 := by
  have ⟨hlin, _⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at hlin
  exact linearized_decomp_pow8 Ndom hlin

private lemma natDegree_ne_zero_of_derivative_ne_zero {R : Type*} [CommRing R] {p : R[X]}
    (h : p.derivative ≠ 0) : p.natDegree ≠ 0 := by
  intro h0; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C] at h; exact h rfl

private lemma wronskian_zero_derivs_zero {F : Type*} [Field F] [CharP F 2]
    {k : ℕ} (hk : 1 ≤ k) {c0 : F} (hc0 : c0 ≠ 0)
    {H_b Np A B : F[X]} (hHb_sf : Squarefree H_b)
    (hA : H_b.derivative = A ^ (2 ^ k))
    (hB : C c0 * H_b + Np * H_b.derivative = B ^ (2 ^ k))
    (hAne : A ≠ 0)
    (hZ0 : A.derivative * B + A * B.derivative = 0) :
    A.derivative = 0 ∧ B.derivative = 0 := by
  classical
  have hgcd_all : ∃ g A1 B1 u v : F[X],
      g ≠ 0 ∧ A = g * A1 ∧ B = g * B1 ∧ g = A * u + B * v := by
    refine ⟨EuclideanDomain.gcd A B, ?_⟩
    obtain ⟨A1, hA1⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨B1, hB1⟩ := EuclideanDomain.gcd_dvd_right A B
    exact ⟨A1, B1, EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B,
      fun hg0 => hAne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1,
      hA1, hB1, EuclideanDomain.gcd_eq_gcd_ab A B⟩
  obtain ⟨g, A1, B1, u, v, hg_ne, hA1, hB1, hbez⟩ := hgcd_all
  have hcop : IsCoprime A1 B1 := by
    refine ⟨u, v, ?_⟩
    have hmul : g * (u * A1 + v * B1) = g * 1 := by
      rw [mul_one]
      calc g * (u * A1 + v * B1)
          = (g * A1) * u + (g * B1) * v := by ring
        _ = A * u + B * v := by rw [← hA1, ← hB1]
        _ = g := hbez.symm
    exact mul_left_cancel₀ hg_ne hmul
  have hZ1 : A1.derivative * B1 + A1 * B1.derivative = 0 := by
    have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    have hcalc : g ^ 2 * (A1.derivative * B1 + A1 * B1.derivative) =
        A.derivative * B + A * B.derivative := by
      rw [hA1, hB1, derivative_mul, derivative_mul]
      calc g ^ 2 * (A1.derivative * B1 + A1 * B1.derivative)
          = g ^ 2 * (A1.derivative * B1 + A1 * B1.derivative) + 2 * (g.derivative * A1 * (g * B1)) := by
            rw [h2, zero_mul, add_zero]
        _ = (g.derivative * A1 + g * A1.derivative) * (g * B1) +
            (g * A1) * (g.derivative * B1 + g * B1.derivative) := by ring
    rw [hZ0] at hcalc
    exact (mul_eq_zero.mp hcalc).resolve_left (pow_ne_zero 2 hg_ne)
  have hA1_eq : A1.derivative * B1 = A1 * B1.derivative := by
    have h1 := congrArg (· + A1 * B1.derivative) hZ1
    rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
    exact h1
  have hA1_dvd : A1 ∣ A1.derivative :=
    hcop.dvd_of_dvd_mul_right ⟨B1.derivative, hA1_eq⟩
  have hA1d : A1.derivative = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hA1_dvd hne
    have hlt := Polynomial.natDegree_derivative_lt (natDegree_ne_zero_of_derivative_ne_zero hne)
    omega
  have hB1_dvd : B1 ∣ B1.derivative :=
    hcop.symm.dvd_of_dvd_mul_left ⟨A1.derivative, hA1_eq.symm.trans (mul_comm _ _)⟩
  have hB1d : B1.derivative = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hB1_dvd hne
    have hlt := Polynomial.natDegree_derivative_lt (natDegree_ne_zero_of_derivative_ne_zero hne)
    omega
  have h2le : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; simpa using this
  have hg2_Hb' : g ^ 2 ∣ H_b.derivative :=
    (pow_dvd_pow g h2le).trans (by rw [hA, hA1, mul_pow]; exact dvd_mul_right _ _)
  have hg2_Wb : g ^ 2 ∣ C c0 * H_b + Np * H_b.derivative :=
    (pow_dvd_pow g h2le).trans (by rw [hB, hB1, mul_pow]; exact dvd_mul_right _ _)
  have hg2_Hb : g ^ 2 ∣ H_b := by
    have h1 : g ^ 2 ∣ C c0 * H_b := by
      have heq : C c0 * H_b = (C c0 * H_b + Np * H_b.derivative) + Np * H_b.derivative := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [heq]; exact dvd_add hg2_Wb (dvd_mul_of_dvd_right hg2_Hb' _)
    rcases h1 with ⟨w, hw⟩
    refine ⟨C c0⁻¹ * w, ?_⟩
    calc H_b = C c0⁻¹ * (C c0 * H_b) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      _ = C c0⁻¹ * (g ^ 2 * w) := by rw [hw]
      _ = g ^ 2 * (C c0⁻¹ * w) := by ring
  have hg_unit : IsUnit g := hHb_sf g (by rw [← sq]; exact hg2_Hb)
  have hg_deg0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hg_unit
  have hgd : g.derivative = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, derivative_C]
  exact ⟨by rw [hA1, derivative_mul, hgd, hA1d]; simp,
         by rw [hB1, derivative_mul, hgd, hB1d]; simp⟩

private lemma wronskian_zero_lifts {k : ℕ} (hk : 1 ≤ k) {c0 : Fld} (hc0 : c0 ≠ 0)
    {H_b Np A B : Fld[X]} (hHb_sf : Squarefree H_b)
    (hA : H_b.derivative = A ^ (2 ^ k))
    (hB : C c0 * H_b + Np * H_b.derivative = B ^ (2 ^ k))
    (hAne : A ≠ 0)
    (hZ0 : A.derivative * B + A * B.derivative = 0) :
    ∃ A' B' : Fld[X], A' ^ 2 = A ∧ B' ^ 2 = B := by
  obtain ⟨hAd, hBd⟩ := wronskian_zero_derivs_zero hk hc0 hHb_sf hA hB hAne hZ0
  obtain ⟨A', hA'⟩ := exists_sq_of_derivative_eq_zero A hAd
  obtain ⟨B', hB'⟩ := exists_sq_of_derivative_eq_zero B hBd
  exact ⟨A', B', hA', hB'⟩

private lemma wronskian_deg_le {F : Type*} [Field F] [CharP F 2]
    {k : ℕ} (hk : 1 ≤ k) {c0 d_k : F}
    {H_b Np A B P_k L_k : F[X]}
    (hA : H_b.derivative = A ^ (2 ^ k))
    (hB : C c0 * H_b + Np * H_b.derivative = B ^ (2 ^ k))
    (hAne : A ≠ 0)
    (hN : Np = P_k + L_k ^ (2 ^ k))
    (hPdeg : P_k.natDegree ≤ 2 ^ (k - 1))
    (hLd : L_k.derivative = C d_k) :
    2 ^ k * (A.derivative * B + A * B.derivative).natDegree ≤ 2 * H_b.natDegree := by
  have hHbd_ne : H_b.derivative ≠ 0 := by rw [hA]; exact pow_ne_zero _ hAne
  have hHb_deg_ne : H_b.natDegree ≠ 0 := natDegree_ne_zero_of_derivative_ne_zero hHbd_ne
  have hHb_lt : H_b.derivative.natDegree < H_b.natDegree := Polynomial.natDegree_derivative_lt hHb_deg_ne
  have hA_deg : 2 ^ k * A.natDegree ≤ H_b.natDegree - 1 := by
    have h1 := congrArg Polynomial.natDegree hA
    rw [natDegree_pow] at h1; omega
  let R_k : F[X] := B + L_k * A
  have hRk_pow : R_k ^ (2 ^ k) = C c0 * H_b + P_k * H_b.derivative := by
    have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    dsimp [R_k]
    rw [char2_add_pow_pow2, mul_pow, ← hB, ← hA, hN]
    calc C c0 * H_b + (P_k + L_k ^ 2 ^ k) * H_b.derivative + L_k ^ 2 ^ k * H_b.derivative
        = C c0 * H_b + P_k * H_b.derivative + 2 * (L_k ^ 2 ^ k * H_b.derivative) := by ring
      _ = C c0 * H_b + P_k * H_b.derivative := by rw [h2, zero_mul, add_zero]
  have hRk_deg : 2 ^ k * R_k.natDegree ≤ H_b.natDegree + 2 ^ (k - 1) - 1 := by
    rw [← natDegree_pow, hRk_pow]
    have h1 : (C c0 * H_b).natDegree ≤ H_b.natDegree := natDegree_C_mul_le _ _
    have h2 : (P_k * H_b.derivative).natDegree ≤ P_k.natDegree + H_b.derivative.natDegree := natDegree_mul_le
    have h2k : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have hadd := natDegree_add_le (C c0 * H_b) (P_k * H_b.derivative)
    omega
  have hZ_eq : A.derivative * B + A * B.derivative =
      A.derivative * R_k + A * R_k.derivative + C d_k * A ^ 2 := by
    have hB_eq : B = R_k + L_k * A := by
      dsimp [R_k]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    rw [hB_eq, derivative_add, derivative_mul, hLd]
    calc A.derivative * (R_k + L_k * A) + A * (R_k.derivative + (C d_k * A + L_k * A.derivative))
        = (A.derivative * R_k + A * R_k.derivative + C d_k * A ^ 2) + 2 * (A.derivative * L_k * A) := by ring
      _ = A.derivative * R_k + A * R_k.derivative + C d_k * A ^ 2 := by rw [h2, zero_mul, add_zero]
  rw [hZ_eq]
  have h2k_rel : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have ht1 : 2 ^ k * (A.derivative * R_k).natDegree ≤ 2 * H_b.natDegree := by
    by_cases hAd : A.derivative = 0
    · rw [hAd, zero_mul, natDegree_zero, mul_zero]; omega
    · have hlt := Polynomial.natDegree_derivative_lt (natDegree_ne_zero_of_derivative_ne_zero hAd)
      have hm := natDegree_mul_le (p := A.derivative) (q := R_k)
      have h1 : A.derivative.natDegree + 1 ≤ A.natDegree := hlt
      have hmul : 2 ^ k * A.derivative.natDegree + 2 ^ k ≤ 2 ^ k * A.natDegree := by
        simpa [mul_add, mul_one] using Nat.mul_le_mul_left (2 ^ k) h1
      have hmul2 : 2 ^ k * (A.derivative * R_k).natDegree ≤
          2 ^ k * A.derivative.natDegree + 2 ^ k * R_k.natDegree := by
        calc 2 ^ k * (A.derivative * R_k).natDegree
            ≤ 2 ^ k * (A.derivative.natDegree + R_k.natDegree) := Nat.mul_le_mul_left _ hm
          _ = 2 ^ k * A.derivative.natDegree + 2 ^ k * R_k.natDegree := mul_add _ _ _
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      omega
  have ht2 : 2 ^ k * (A * R_k.derivative).natDegree ≤ 2 * H_b.natDegree := by
    by_cases hRd : R_k.derivative = 0
    · rw [hRd, mul_zero, natDegree_zero, mul_zero]; omega
    · have hlt := Polynomial.natDegree_derivative_lt (natDegree_ne_zero_of_derivative_ne_zero hRd)
      have hm := natDegree_mul_le (p := A) (q := R_k.derivative)
      have h1 : R_k.derivative.natDegree + 1 ≤ R_k.natDegree := hlt
      have hmul : 2 ^ k * R_k.derivative.natDegree + 2 ^ k ≤ 2 ^ k * R_k.natDegree := by
        simpa [mul_add, mul_one] using Nat.mul_le_mul_left (2 ^ k) h1
      have hmul2 : 2 ^ k * (A * R_k.derivative).natDegree ≤
          2 ^ k * A.natDegree + 2 ^ k * R_k.derivative.natDegree := by
        calc 2 ^ k * (A * R_k.derivative).natDegree
            ≤ 2 ^ k * (A.natDegree + R_k.derivative.natDegree) := Nat.mul_le_mul_left _ hm
          _ = 2 ^ k * A.natDegree + 2 ^ k * R_k.derivative.natDegree := mul_add _ _ _
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      omega
  have ht3 : 2 ^ k * (C d_k * A ^ 2).natDegree ≤ 2 * H_b.natDegree := by
    have h1 : (C d_k * A ^ 2).natDegree ≤ 2 * A.natDegree :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow])
    have hmul : 2 ^ k * (C d_k * A ^ 2).natDegree ≤ 2 ^ k * (2 * A.natDegree) :=
      Nat.mul_le_mul_left _ h1
    have h2 : 2 ^ k * (2 * A.natDegree) = 2 * (2 ^ k * A.natDegree) := by ring
    omega
  have ha1 := natDegree_add_le (A.derivative * R_k + A * R_k.derivative) (C d_k * A ^ 2)
  have ha2 := natDegree_add_le (A.derivative * R_k) (A * R_k.derivative)
  have hmax : (A.derivative * R_k + A * R_k.derivative + C d_k * A ^ 2).natDegree ≤
      max (max (A.derivative * R_k).natDegree (A * R_k.derivative).natDegree) (C d_k * A ^ 2).natDegree :=
    ha1.trans (max_le_max_right _ ha2)
  rcases le_total (A.derivative * R_k).natDegree (A * R_k.derivative).natDegree with h12 | h12
  · rw [max_eq_right h12] at hmax
    rcases le_total (A * R_k.derivative).natDegree (C d_k * A ^ 2).natDegree with h23 | h23
    · rw [max_eq_right h23] at hmax; exact (Nat.mul_le_mul_left _ hmax).trans ht3
    · rw [max_eq_left h23] at hmax; exact (Nat.mul_le_mul_left _ hmax).trans ht2
  · rw [max_eq_left h12] at hmax
    rcases le_total (A.derivative * R_k).natDegree (C d_k * A ^ 2).natDegree with h13 | h13
    · rw [max_eq_right h13] at hmax; exact (Nat.mul_le_mul_left _ hmax).trans ht3
    · rw [max_eq_left h13] at hmax; exact (Nat.mul_le_mul_left _ hmax).trans ht1

private lemma wronskian_rootMultiplicity_ge {A B : Fld[X]}
    (hZne : A.derivative * B + A * B.derivative ≠ 0) (a : AlgebraicClosure Fld) :
    let ι : Fld →+* AlgebraicClosure Fld := algebraMap Fld (AlgebraicClosure Fld)
    (B.map ι).rootMultiplicity a - 1 ≤ ((A.derivative * B + A * B.derivative).map ι).rootMultiplicity a := by
  intro ι
  cases hr : (B.map ι).rootMultiplicity a with
  | zero => exact Nat.zero_le _
  | succ r' =>
    have hZE : (A.derivative * B + A * B.derivative).map ι ≠ 0 :=
      (Polynomial.map_ne_zero_iff ι.injective).mpr hZne
    have hBdvd : (X - C a) ^ (r' + 1) ∣ B.map ι := by
      rw [← hr]; exact pow_rootMultiplicity_dvd (B.map ι) a
    rcases hBdvd with ⟨q, hq⟩
    have hB'dvd : (X - C a) ^ r' ∣ (B.map ι).derivative := by
      rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      have h1 : (X - C a) ^ r' ∣ C ((r' + 1 : ℕ) : AlgebraicClosure Fld) * (X - C a) ^ r' * q :=
        ⟨C ((r' + 1 : ℕ) : AlgebraicClosure Fld) * q, by ring⟩
      have h2 : (X - C a) ^ r' ∣ (X - C a) ^ (r' + 1) * q.derivative := by
        rw [pow_succ]; exact ⟨(X - C a) * q.derivative, by ring⟩
      simpa [Nat.cast_add, Nat.cast_one] using dvd_add h1 h2
    have hBdvd' : (X - C a) ^ r' ∣ B.map ι :=
      (pow_dvd_pow _ (Nat.le_succ r')).trans ⟨q, hq⟩
    have hZdvd : (X - C a) ^ r' ∣ (A.derivative * B + A * B.derivative).map ι := by
      simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map]
      exact dvd_add (dvd_mul_of_dvd_right hBdvd' _) (dvd_mul_of_dvd_right hB'dvd _)
    simpa [Nat.add_sub_cancel] using (le_rootMultiplicity_iff hZE).mpr hZdvd

private theorem step0B_bound2_zm6410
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
    ((c : ℤ) - rF + 3 * ((if (nu = 0 ∨ e2 = 1) ∧ c = 1 then (1 : ℕ) else 0) : ℤ) +
        4 * ((if e2 = 1 ∧ c = 3 ∧ erem = 0 ∧ L = 0 then (1 : ℕ) else 0) : ℤ) ≤
      n0 - m1 + 4 * e1 + 5 * e2 + 3 * erem + 2 * L - d2) ∧
    ((if c = 1 then (1 : ℕ) else 0) ≤
      (if (nu = 0 ∨ e2 = 1) ∧ c = 1 then (1 : ℕ) else 0) + n0 + e1 + L / 2 + erem + d2) ∧
    ((if c = 3 then (1 : ℕ) else 0) ≤
      (if nu = 0 ∧ c = 3 ∧ erem = 0 then (1 : ℕ) else 0) +
      (if e2 = 1 ∧ c = 3 ∧ erem = 0 ∧ L = 0 then (1 : ℕ) else 0) + n0 + e1 + L / 2 + erem + d2) ∧
    (nu = 0 → c = 3 → erem = 0 → 1 ≤ a1 + d2 ∧ 3 ≤ g ∧ 2 * g ≤ rF + 3) := by
  rcases hpt with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hne3 : ¬ ((0 = 1) ∧ c = 3 ∧ erem = 0 ∧ 0 = 0) := by omega
      rw [if_neg hne3]
      by_cases hc1 : c = 1
      · rw [if_pos ⟨Or.inl rfl, hc1⟩]
        by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
        · have h5 := hext_simple rfl hc1 h; omega
        · rw [hc1] at hode_raw; omega
      · rw [if_neg (by omega : ¬((0 = 0 ∨ 0 = 1) ∧ c = 1))]
        by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
        · have htr := htri h
          simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
          omega
        · omega
    · by_cases hc1 : c = 1
      · rw [if_pos hc1, if_pos ⟨Or.inl rfl, hc1⟩]; omega
      · rw [if_neg hc1]; omega
    · split_ifs <;> omega
    · intro _ hc3 her0
      have hpos : 1 ≤ a1 + d2 := by omega
      have htr := htri (by omega)
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
      rw [hc3] at hode_raw
      omega
  · have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
    have hne3 : ¬ ((0 = 1) ∧ c = 3 ∧ erem = 0 ∧ 0 = 0) := by omega
    rw [if_neg hne, if_neg hne3]
    refine ⟨?_, by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩
    by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
    · have htr := htri h
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
      omega
    · omega
  · have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
    have hne3 : ¬ ((0 = 1) ∧ c = 3 ∧ erem = 0 ∧ 0 = 0) := by omega
    rw [if_neg hne, if_neg hne3]
    by_cases hd : d2 = 0
    · have ha0 := hirr_a1 (Or.inl rfl) hd
      by_cases he : erem = 0
      · have hc0 := hk1_c0 rfl hd he
        refine ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩
      · refine ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩
    · have htr := htri (Or.inr (by omega))
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
      refine ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩
  · have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
    have hne3 : ¬ ((0 = 1) ∧ c = 3 ∧ erem = 0 ∧ 0 = 0) := by omega
    rw [if_neg hne, if_neg hne3]
    refine ⟨?_, by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩
    by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
    · have htr := htri h
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
      omega
    · omega
  · have hne : ¬ ((1 = 0 ∨ 0 = 1) ∧ c = 1) := by omega
    have hne3 : ¬ ((0 = 1) ∧ c = 3 ∧ erem = 0 ∧ L = 0) := by omega
    rw [if_neg hne, if_neg hne3]
    have hrF := hrF_k2hit rfl rfl rfl rfl rfl
    by_cases hd : d2 = 0
    · have ha0 := hirr_a1 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hd
      refine ⟨by omega, ?_, ?_, by omega⟩
      · by_cases hc1 : c = 1
        · rw [if_pos hc1]; rw [hc1] at hode_raw; omega
        · rw [if_neg hc1]; omega
      · split_ifs <;> omega
    · have htr := htri (Or.inr (by omega))
      simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
      refine ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩
  · have hrF := hrF_k2mis rfl
    refine ⟨?_, ?_, ?_, by omega⟩
    · by_cases hc1 : c = 1
      · rw [if_pos ⟨Or.inr rfl, hc1⟩, if_neg (by omega : ¬(1 = 1 ∧ c = 3 ∧ erem = 0 ∧ L = 0))]; omega
      · rw [if_neg (by omega : ¬((1 = 0 ∨ 1 = 1) ∧ c = 1))]
        by_cases hs3 : c = 3 ∧ erem = 0 ∧ L = 0
        · rw [if_pos ⟨rfl, hs3⟩]
          rcases hs3 with ⟨hc3, her0, hL0⟩
          rw [hc3] at hode_raw
          by_cases hd : d2 = 0
          · omega
          · have htr := htri (Or.inr (by omega))
            simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
            omega
        · rw [if_neg (by tauto : ¬(1 = 1 ∧ c = 3 ∧ erem = 0 ∧ L = 0))]
          by_cases h : 1 ≤ a1 ∨ 1 ≤ d2
          · have htr := htri h
            simp only [↓reduceIte, true_and, and_true, false_and, and_false, or_true, true_or, false_or, or_false, one_ne_zero, zero_ne_one] at htr
            omega
          · have hsplit : (c : ℤ) - rF ≤ 5 + 3 * erem + 2 * L ∨ (c = 6 + 2 * L ∧ rF = 0 ∧ d2 = 0) := by omega
            rcases hsplit with hok | ⟨hc, hrF0, hd20⟩
            · omega
            · rw [hc, hrF0] at hode_raw; omega
    · by_cases hc1 : c = 1
      · rw [if_pos hc1, if_pos ⟨Or.inr rfl, hc1⟩]; omega
      · rw [if_neg hc1]; omega
    · split_ifs <;> omega

theorem table4_b1c1_sat_degrees {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0 = 0) (hM21 : S.M21 = 0)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    ∃ (rGt r4g4 : Bool) (bCase : ℕ), bCase < 6 ∧
      let br := T4ABranch.b1c1 rGt r4g4 bCase
      let rows := buildT4ARows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ (e1 e2 erem S2E S3EXT S3E2 : ℕ) (x : Fin (t4aNumVars br) → ℚ),
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by dsimp only [br, t4aNumVars]; omega⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨5, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a0 : ℚ) / (N : ℚ) ∧ x ⟨6, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a1 : ℚ) / (N : ℚ) ∧ x ⟨7, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a2 : ℚ) / (N : ℚ) ∧ x ⟨8, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a3 : ℚ) / (N : ℚ) ∧ x ⟨20, by dsimp only [br, t4aNumVars]; omega⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        x ⟨9, by change 9 < 21; decide⟩ = (2 * S.p.natDegree : ℚ) / (N : ℚ) ∧
        x ⟨10, by change 10 < 21; decide⟩ = ((D.gj 2).natDegree : ℚ) / (N : ℚ) ∧
        x ⟨11, by change 11 < 21; decide⟩ = (S.M20.natDegree : ℚ) / (N : ℚ) ∧
        x ⟨12, by change 12 < 21; decide⟩ = (S.R.natDegree : ℚ) / (N : ℚ) ∧
        x ⟨13, by change 13 < 21; decide⟩ = (S.UP.natDegree : ℚ) / (N : ℚ) ∧
        x ⟨14, by change 14 < 21; decide⟩ = (e1 : ℚ) / (N : ℚ) ∧
        x ⟨15, by change 15 < 21; decide⟩ = (e2 : ℚ) / (N : ℚ) ∧
        x ⟨16, by change 16 < 21; decide⟩ = (erem : ℚ) / (N : ℚ) ∧
        x ⟨17, by change 17 < 21; decide⟩ = (S.H1.natDegree : ℚ) / (N : ℚ) ∧
        x ⟨18, by change 18 < 21; decide⟩ = (S.D1.natDegree : ℚ) / (N : ℚ) ∧
        x ⟨19, by change 19 < 21; decide⟩ = 0 ∧
        (∀ r ∈ rows.1.toList, RowValid (t4aNumVars br) r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid (t4aNumVars br) r ∧ RowSatEq x r) ∧
        ((Finset.univ.filter fun i : Idx => D.k i = 1 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i) = 0).card ≤ e1 + erem + S.D1.natDegree) ∧
        ((bCase = 0 ∨ bCase = 2 ∨ bCase = 4) →
          ((((D.gj 2).natDegree : ℤ) - (S.H1.natDegree : ℤ) + 2 * (D.n1 : ℤ) + 3 * (D.n2 : ℤ) - (D.n3 : ℤ) -
            4 * (D.nt : ℤ) - (D.n0 : ℤ) - 6 * (e1 : ℤ) - 8 * (e2 : ℤ) - 3 * (erem : ℤ) +
            (S.D1.natDegree : ℤ) + 3 * (S2E : ℤ) + 4 * (S3E2 : ℤ) ≤ 0) ∧
          ((((D.gj 2).map (algebraMap Fld (AlgebraicClosure Fld))).roots.toFinset.filter fun a =>
            ((D.gj 2).map (algebraMap Fld (AlgebraicClosure Fld))).rootMultiplicity a = 1).card ≤
            S2E + D.n0 + e1 + D.n3 + D.nt + erem + S.D1.natDegree) ∧
          ((((D.gj 2).map (algebraMap Fld (AlgebraicClosure Fld))).roots.toFinset.filter fun a =>
            ((D.gj 2).map (algebraMap Fld (AlgebraicClosure Fld))).rootMultiplicity a = 3).card ≤
            S3EXT + S3E2 + D.n0 + e1 + D.n3 + D.nt + erem + S.D1.natDegree) ∧
          (S3EXT ≤ S.p.natDegree) ∧
          ((6 * (S.p.natDegree : ℤ) - 2 * (S.D1.natDegree : ℤ) ≤
              2 * (((D.gj 2).natDegree : ℤ) + (D.n0 : ℤ) + (e1 : ℤ) + (e2 : ℤ) +
                ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1 : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2 : ℤ)))) ∨
           (34 * (S3EXT : ℤ) ≤
              4 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1 : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2 : ℤ)) +
              2 * ((D.gj 2).natDegree : ℤ) + 2 * ((D.n0 : ℤ) + (e1 : ℤ) + (e2 : ℤ))) ∨
           (16 * (S3EXT : ℤ) ≤
              2 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1 : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2 : ℤ)) +
              2 * (S.p.natDegree : ℤ))))) := by
  classical
  -- Step 1: M10 = 0, M20 ≠ 0, Cj 1 = Bj 1 = Pj 1 = gj 1 = 0!
  have hM10 : S.M10 = 0 := by
    have h := hP0; unfold KerD45Syzygy.P0 at h; rw [hM21, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 S.hp)
  have hM20_ne : S.M20 ≠ 0 := by
    intro h0; apply S.Q2_ne_zero; unfold KerD45Syzygy.Q2; rw [h0, hM21]; simp
  have hpM20_ne : S.p * S.M20 ≠ 0 := mul_ne_zero S.hp hM20_ne
  have hBj1 : D.Bj 1 = 0 := by
    have h1 := S.p_mul_M21; rw [hM21, mul_zero] at h1
    have h2 := S.p_mul_M10; rw [hM10, mul_zero] at h2
    have hmul : (S.p * S.M20) * D.Bj 1 = 0 := by
      rw [S.p_mul_M20]
      have hz := CharTwo.add_self_eq_zero (D.Cj 1 * D.Bj 2 * D.Bj 0)
      linear_combination D.Bj 0 * h1.symm + D.Bj 2 * h2.symm - hz
    exact (mul_eq_zero.mp hmul).resolve_left hpM20_ne
  have hCj1 : D.Cj 1 = 0 := by
    have h1 := S.p_mul_M21; rw [hM21, mul_zero, hBj1, mul_zero, zero_add] at h1
    have h2 := S.p_mul_M10; rw [hM10, mul_zero, hBj1, mul_zero, add_zero] at h2
    have hmul : (S.p * S.M20) * D.Cj 1 = 0 := by
      rw [S.p_mul_M20]
      linear_combination D.Cj 2 * h2.symm + D.Cj 0 * h1.symm
    exact (mul_eq_zero.mp hmul).resolve_left hpM20_ne
  have hgj1 : D.gj 1 = 0 := by unfold KerD45Data.gj; rw [hCj1, hBj1]; simp
  have hH1_eq : S.H1 = S.p.comp (X ^ 2) ^ 4 * D.gj 0 + S.R ^ 4 * D.gj 2 := by
    unfold KerD45Syzygy.H1; rw [hgj1, mul_zero, add_zero]
  have hf1_eval_eq : D.f1.eval D.P = D.gj 0 + D.gj 2 * D.P ^ 4 := by
    rw [D.f1_eq_sum, Fin.sum_univ_three]
    simp [hgj1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hResY_eq : D.ResY = S.H1 * (S.M20.comp (X ^ 2)) ^ 4 := by
    rw [S.ResY_eq_H1_mul_Q2_sq]; unfold KerD45Syzygy.Q2
    rw [hM21, zero_mul, add_zero, pow_comp]; ring
  have hResY_deg : D.ResY.natDegree = S.H1.natDegree + 8 * S.M20.natDegree := by
    rw [hResY_eq, natDegree_mul S.H1_ne_zero (pow_ne_zero 4 (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne)),
      natDegree_pow, natDegree_comp_X_sq]; ring
  -- Master b1c1 identity: H1 + p(X^2)^4 * f1(X, P) = g2 * UP^4!
  have hb1c1_id : S.H1 + S.p.comp (X ^ 2) ^ 4 * D.f1.eval D.P = D.gj 2 * S.UP ^ 4 := by
    rw [hH1_eq, hf1_eval_eq]
    have hUP4 : S.UP ^ 4 = S.p.comp (X ^ 2) ^ 4 * D.P ^ 4 + S.R ^ 4 := by
      unfold KerD45Syzygy.UP; rw [char2_add_pow_four, mul_pow]
    rw [hUP4]
    have hz1 := CharTwo.add_self_eq_zero (S.p.comp (X ^ 2) ^ 4 * D.gj 0)
    linear_combination hz1
  -- Master b1c1 Wronskian identity: g2' * H1 + g2 * H1' = p(X^2)^5 * M20(X^2)!
  have hb1c1_wr : (D.gj 2 * S.H1).derivative = S.p.comp (X ^ 2) ^ 5 * S.M20.comp (X ^ 2) := by
    have hg0' : (D.gj 0).derivative = (D.Bj 0).comp (X ^ 2) := derivative_even_odd_char2 (D.Cj 0) (D.Bj 0)
    have hg2' : (D.gj 2).derivative = (D.Bj 2).comp (X ^ 2) := derivative_even_odd_char2 (D.Cj 2) (D.Bj 2)
    have hH1' : S.H1.derivative = S.p.comp (X ^ 2) ^ 4 * (D.Bj 0).comp (X ^ 2) + S.R ^ 4 * (D.Bj 2).comp (X ^ 2) := by
      rw [hH1_eq, derivative_add, derivative_mul, char2_derivative_pow_four, zero_mul, zero_add, hg0',
        derivative_mul, char2_derivative_pow_four, zero_mul, zero_add, hg2']
    rw [derivative_mul, hH1', hg2', hH1_eq]
    have hM20c : (S.p * S.M20).comp (X ^ 2) = (D.Cj 2).comp (X ^ 2) * (D.Bj 0).comp (X ^ 2) +
        (D.Cj 0).comp (X ^ 2) * (D.Bj 2).comp (X ^ 2) := by
      rw [S.p_mul_M20, add_comp, mul_comp, mul_comp]
    rw [mul_comp] at hM20c
    have hterm : D.gj 2 * (D.Bj 0).comp (X ^ 2) + (D.Bj 2).comp (X ^ 2) * D.gj 0 =
        S.p.comp (X ^ 2) * S.M20.comp (X ^ 2) := by
      unfold KerD45Data.gj
      have hz := CharTwo.add_self_eq_zero (X * (D.Bj 2).comp (X ^ 2) * (D.Bj 0).comp (X ^ 2))
      linear_combination -hM20c + hz
    have hzR := CharTwo.add_self_eq_zero ((D.Bj 2).comp (X ^ 2) * S.R ^ 4 * D.gj 2)
    calc (D.Bj 2).comp (X ^ 2) * (S.p.comp (X ^ 2) ^ 4 * D.gj 0 + S.R ^ 4 * D.gj 2) +
          D.gj 2 * (S.p.comp (X ^ 2) ^ 4 * (D.Bj 0).comp (X ^ 2) + S.R ^ 4 * (D.Bj 2).comp (X ^ 2))
        = S.p.comp (X ^ 2) ^ 4 * (D.gj 2 * (D.Bj 0).comp (X ^ 2) + (D.Bj 2).comp (X ^ 2) * D.gj 0) +
            ((D.Bj 2).comp (X ^ 2) * S.R ^ 4 * D.gj 2 + (D.Bj 2).comp (X ^ 2) * S.R ^ 4 * D.gj 2) := by ring
      _ = S.p.comp (X ^ 2) ^ 5 * S.M20.comp (X ^ 2) := by rw [hterm, hzR, add_zero]; ring
  -- Step 2: Partition Idx into the 5 domain buckets!
  let I0 : Finset Idx := Finset.univ.filter fun i => D.k i = 0
  let I1U : Finset Idx := Finset.univ.filter fun i => D.k i = 1 ∧ S.isU0 i
  let I1noU : Finset Idx := Finset.univ.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i
  let I2U : Finset Idx := Finset.univ.filter fun i => 2 ≤ D.k i ∧ S.isU0 i
  let I2noU : Finset Idx := Finset.univ.filter fun i => 2 ≤ D.k i ∧ ¬ S.isU0 i
  let e1_cnt : ℕ := I1noU.card
  let e2_cnt : ℕ := I2noU.card
  have he1_le : e1_cnt ≤ D.n1 := by
    unfold e1_cnt I1noU KerD45Data.n1
    exact Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
  have hI0_card : I0.card = D.n0 := by
    unfold I0 KerD45Data.n0
    apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hI1_sum : I1U.card + e1_cnt = D.n1 := by
    have hdisj : Disjoint I1U I1noU := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hunion : I1U ∪ I1noU = Finset.univ.filter fun i => D.k i = 1 := by
      ext i; simp only [I1U, I1noU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hU : S.isU0 i; exact Or.inl ⟨h, hU⟩; exact Or.inr ⟨h, hU⟩⟩
    unfold e1_cnt KerD45Data.n1
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hI2_sum : I2U.card + e2_cnt = D.n2 + D.n3 := by
    have hdisj : Disjoint I2U I2noU := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hunion : I2U ∪ I2noU = Finset.univ.filter fun i => 2 ≤ D.k i := by
      ext i; simp only [I2U, I2noU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hU : S.isU0 i; exact Or.inl ⟨h, hU⟩; exact Or.inr ⟨h, hU⟩⟩
    have h23 : (Finset.univ.filter fun i => 2 ≤ D.k i).card = D.n2 + D.n3 := by
      have hd23 : Disjoint (Finset.univ.filter fun i : Idx => D.k i = 2)
          (Finset.univ.filter fun i : Idx => 3 ≤ D.k i) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hu23 : (Finset.univ.filter fun i : Idx => D.k i = 2) ∪
          (Finset.univ.filter fun i : Idx => 3 ≤ D.k i) = Finset.univ.filter fun i => 2 ≤ D.k i := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      unfold KerD45Data.n2 KerD45Data.n3
      rw [← hu23, Finset.card_union_of_disjoint hd23]
    unfold e2_cnt
    rw [← Finset.card_union_of_disjoint hdisj, hunion, h23]
  have he2_le : e2_cnt ≤ D.n2 + D.n3 := by omega
  -- Base M20 order at each i : Idx!
  let baseM20 : Idx → ℕ := fun i =>
    if D.k i = 0 then 0
    else if D.k i = 1 then (if S.isU0 i then 0 else 1)
    else if S.isU0 i then 2 * D.k i - 3 else 2 * D.k i - 2
  have hbaseM20_dvd : ∀ i : Idx, (X - C (BinaryIRSProfile.domain i ^ 2)) ^ baseM20 i ∣ S.M20 := by
    intro i
    have hM20sh : S.M20sh (D.y i) = S.M20 := by unfold KerD45Syzygy.M20sh; rw [hM21, mul_zero, add_zero]
    have hloc := S.local_shifted_minor_ords i
    rw [hM20sh] at hloc
    dsimp [baseM20]
    split_ifs with h0 h1 hU hU2
    · simp
    · simp
    · have hle := (hloc.2 hU).2.1; rw [if_neg h0, if_pos h1] at hle; exact hle
    · have hle := hloc.1.2.1; rw [if_neg (by omega)] at hle; exact hle
    · have hle := (hloc.2 hU2).2.1; rw [if_neg h0, if_neg h1] at hle; exact hle
  have hbaseM20_sum : ∑ i : Idx, baseM20 i = D.n2 + 3 * D.n3 + 2 * D.nt + e1_cnt + e2_cnt := by
    have hgen : ∀ S0 : Finset Idx,
        ∑ i ∈ S0, baseM20 i =
          (S0.filter fun i => D.k i = 2).card + 3 * (S0.filter fun i => 3 ≤ D.k i).card +
          2 * ∑ i ∈ S0, (D.k i - 3) + (S0.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i).card +
          (S0.filter fun i => 2 ≤ D.k i ∧ ¬ S.isU0 i).card := by
      intro S0
      have hrew : (S0.filter fun i => D.k i = 2).card + 3 * (S0.filter fun i => 3 ≤ D.k i).card +
          2 * ∑ i ∈ S0, (D.k i - 3) + (S0.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i).card +
          (S0.filter fun i => 2 ≤ D.k i ∧ ¬ S.isU0 i).card =
          ∑ i ∈ S0, ((if D.k i = 2 then 1 else 0) + (if 3 ≤ D.k i then 3 else 0) +
            2 * (D.k i - 3) + (if D.k i = 1 ∧ ¬ S.isU0 i then 1 else 0) +
            (if 2 ≤ D.k i ∧ ¬ S.isU0 i then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, smul_eq_mul, mul_one]; ring
      rw [hrew]; apply Finset.sum_congr rfl; intro i _; dsimp [baseM20]
      by_cases hU : S.isU0 i <;> simp only [hU, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] <;> split_ifs <;> omega
    unfold KerD45Data.n2 KerD45Data.n3 KerD45Data.nt e1_cnt e2_cnt I1noU I2noU
    exact hgen Finset.univ
  have hbaseM20_le : D.n2 + 3 * D.n3 + 2 * D.nt + e1_cnt + e2_cnt ≤ S.M20.natDegree := by
    rw [← hbaseM20_sum]
    exact sum_ord_le_natDegree_of_dvd Finset.univ (fun i => BinaryIRSProfile.domain i ^ 2)
      domain_sq_injective S.M20 hM20_ne baseM20 (fun i _ => hbaseM20_dvd i)
  let erem_cnt : ℕ := S.M20.natDegree - (D.n2 + 3 * D.n3 + 2 * D.nt + e1_cnt + e2_cnt)
  -- Step 3: Build S_0, S_1U, S_1noU, S_2U, S_2noU, S_hit, S_mis, R_F, Q_raw, G_b, S_b, H_b!
  let linProd : Finset Idx → Fld[X] := fun s => ∏ i ∈ s, (X - C (BinaryIRSProfile.domain i))
  have hlin_monic : ∀ s : Finset Idx, (linProd s).Monic := fun s =>
    Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hlin_ne : ∀ s : Finset Idx, linProd s ≠ 0 := fun s => (hlin_monic s).ne_zero
  have hlin_deg : ∀ s : Finset Idx, (linProd s).natDegree = s.card := fun s => by
    unfold linProd; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C]
  have hlin_rm : ∀ (s : Finset Idx) (a : AlgebraicClosure Fld),
      ((linProd s).map (algebraMap Fld (AlgebraicClosure Fld))).rootMultiplicity a =
        if ∃ i ∈ s, a = algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i) then 1 else 0 := by
    intro s a
    let ι : Fld →+* AlgebraicClosure Fld := algebraMap Fld (AlgebraicClosure Fld)
    have hmap : (linProd s).map ι = ∏ i ∈ s, (X - C (ι (BinaryIRSProfile.domain i))) := by
      unfold linProd; rw [Polynomial.map_prod]; apply Finset.prod_congr rfl; intro i _; simp
    rw [hmap]
    split_ifs with h
    · obtain ⟨i, hi, rfl⟩ := h
      rw [← Finset.mul_prod_erase _ _ hi, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _)), rootMultiplicity_X_sub_C, if_pos rfl]
      have h0 : (∏ j ∈ s.erase i, (X - C (ι (BinaryIRSProfile.domain j)))).rootMultiplicity
          (ι (BinaryIRSProfile.domain i)) = 0 := by
        apply rootMultiplicity_eq_zero_iff.mpr; intro hr; exfalso
        rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
        obtain ⟨j, hj, hje⟩ := hr
        rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hje
        exact (Finset.mem_erase.mp hj).1 (BinaryIRSProfile.domain.injective (ι.injective hje)).symm
      rw [h0, add_zero]
    · apply rootMultiplicity_eq_zero_iff.mpr; intro hr; exfalso
      rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
      obtain ⟨i, hi, hie⟩ := hr
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hie
      exact h ⟨i, hi, hie⟩
  let S0 := linProd I0; let S1U := linProd I1U; let S1noU := linProd I1noU
  let S2U := linProd I2U; let S2noU := linProd I2noU
  let Smis : Fld[X] := S0 * S1noU * S2noU
  let Shit : Fld[X] := S1U * S2U ^ 3
  have hNdom_fac : Ndom = S0 * S1U * S1noU * S2U * S2noU := by
    have hdisj : ∀ s t : Finset Idx, Disjoint s t → linProd (s ∪ t) = linProd s * linProd t :=
      fun s t h => Finset.prod_union h
    have hd1 : Disjoint I0 I1U := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd2 : Disjoint (I0 ∪ I1U) I1noU := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [I0, I1U, I1noU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1
      · omega
      · exact h2.2 h1.2
    have hd3 : Disjoint (I0 ∪ I1U ∪ I1noU) I2U := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [I0, I1U, I1noU, I2U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hd4 : Disjoint (I0 ∪ I1U ∪ I1noU ∪ I2U) I2noU := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [I0, I1U, I1noU, I2U, I2noU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ((h1 | h1) | h1) | h1 <;> first | omega | exact h2.2 h1.2
    have huniv : I0 ∪ I1U ∪ I1noU ∪ I2U ∪ I2noU = Finset.univ := by
      ext i; simp only [I0, I1U, I1noU, I2U, I2noU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h0 : D.k i = 0
      · left; left; left; left; exact h0
      · by_cases h1 : D.k i = 1
        · by_cases hU : S.isU0 i
          · left; left; left; right; exact ⟨h1, hU⟩
          · left; left; right; exact ⟨h1, hU⟩
        · by_cases hU : S.isU0 i
          · left; right; exact ⟨by omega, hU⟩
          · right; exact ⟨by omega, hU⟩
    change linProd Finset.univ = _
    rw [← huniv, hdisj _ _ hd4, hdisj _ _ hd3, hdisj _ _ hd2, hdisj _ _ hd1]
  have hSmis_Shit : Smis * Shit = Ndom * S2U ^ 2 := by
    dsimp [Smis, Shit]; rw [hNdom_fac]; ring
  have hSmis_ne : Smis ≠ 0 := mul_ne_zero (mul_ne_zero (hlin_ne _) (hlin_ne _)) (hlin_ne _)
  have hShit_ne : Shit ≠ 0 := mul_ne_zero (hlin_ne _) (pow_ne_zero 3 (hlin_ne _))
  have hSmis_deg : Smis.natDegree = D.n0 + e1_cnt + e2_cnt := by
    dsimp [Smis]
    rw [natDegree_mul (mul_ne_zero (hlin_ne I0) (hlin_ne I1noU)) (hlin_ne I2noU),
      natDegree_mul (hlin_ne I0) (hlin_ne I1noU), hlin_deg, hlin_deg, hlin_deg, hI0_card]
  have hShit_deg : Shit.natDegree = I1U.card + 3 * I2U.card := by
    dsimp [Shit]; rw [natDegree_mul (hlin_ne _) (pow_ne_zero 3 (hlin_ne _)), natDegree_pow, hlin_deg, hlin_deg]
  -- Shit ∣ H1, so H1 = Shit * R_F!
  have hShit_dvd_H1 : Shit ∣ S.H1 := by
    have hcop_12 : IsCoprime S1U (S2U ^ 3) := by
      apply IsCoprime.pow_right
      dsimp [S1U, S2U, linProd]
      apply IsCoprime.prod_left; intro i hi
      apply IsCoprime.prod_right; intro j hj
      have hne : BinaryIRSProfile.domain j - BinaryIRSProfile.domain i ≠ 0 := by
        apply sub_ne_zero.mpr; intro heq
        have hij := BinaryIRSProfile.domain.injective heq
        subst hij
        simp only [I1U, I2U, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
      refine ⟨C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹,
              -C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹, ?_⟩
      calc C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ * (X - C (BinaryIRSProfile.domain i)) +
              -C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ * (X - C (BinaryIRSProfile.domain j))
          = C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ *
              C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i) := by rw [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have h1 : S1U ∣ S.H1 := by
      dsimp [S1U, linProd]
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        have hne : BinaryIRSProfile.domain j - BinaryIRSProfile.domain i ≠ 0 :=
          sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
        exact ⟨C _⁻¹, -C _⁻¹, by rw [show C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ *
          (X - C (BinaryIRSProfile.domain i)) + -C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ *
          (X - C (BinaryIRSProfile.domain j)) = C _⁻¹ * C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i) by
          rw [map_sub]; ring, ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
      · intro i hi
        simp only [I1U, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa [hi.1] using S.pow_dvd_H1_of_isU0 i hi.2
    have h2 : S2U ^ 3 ∣ S.H1 := by
      dsimp [S2U, linProd]; rw [← Finset.prod_pow]
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij; apply IsCoprime.pow
        have hne : BinaryIRSProfile.domain j - BinaryIRSProfile.domain i ≠ 0 :=
          sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
        exact ⟨C _⁻¹, -C _⁻¹, by rw [show C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ *
          (X - C (BinaryIRSProfile.domain i)) + -C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i)⁻¹ *
          (X - C (BinaryIRSProfile.domain j)) = C _⁻¹ * C (BinaryIRSProfile.domain j - BinaryIRSProfile.domain i) by
          rw [map_sub]; ring, ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
      · intro i hi
        simp only [I2U, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (pow_dvd_pow _ (by omega : 3 ≤ 2 * D.k i - 1)).trans (S.pow_dvd_H1_of_isU0 i hi.2)
    exact hcop_12.mul_dvd h1 h2
  rcases hShit_dvd_H1 with ⟨R_F, hRF_def⟩
  have hRF_ne : R_F ≠ 0 := by intro h0; rw [h0, mul_zero] at hRF_def; exact S.H1_ne_zero hRF_def
  have hRF_deg : R_F.natDegree + I1U.card + 3 * I2U.card = S.H1.natDegree := by
    have := congrArg Polynomial.natDegree hRF_def
    rw [natDegree_mul hShit_ne hRF_ne, hShit_deg] at this; omega
  -- Master ODE polynomials Q_raw, F1_raw, G_b, S_b, H_b!
  let Q_raw : Fld[X] := Smis ^ 3 * S1U ^ 2 * D.gj 2
  let F1_raw : Fld[X] := Smis ^ 3 * S1U ^ 2 * S.p.comp (X ^ 2) ^ 4 * D.f1.eval D.P
  have hQ_raw_ne : Q_raw ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hSmis_ne) (pow_ne_zero 2 (hlin_ne _))) D.g2_ne_zero
  have hF1_raw_ne : F1_raw ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hSmis_ne) (pow_ne_zero 2 (hlin_ne _)))
      (pow_ne_zero 4 (mt (comp_X_sq_eq_zero_iff _).mp S.hp))) D.f1_eval_P_ne_zero
  have hode_id : R_F * Ndom ^ 3 + F1_raw = Q_raw * S.UP ^ 4 := by
    have hmul := congrArg (· * (Smis ^ 3 * S1U ^ 2)) hb1c1_id
    rw [hRF_def] at hmul
    have hN3 : (Shit * R_F) * (Smis ^ 3 * S1U ^ 2) = R_F * Ndom ^ 3 := by
      dsimp [Shit, Smis]; rw [hNdom_fac]; ring
    dsimp [F1_raw, Q_raw]; linear_combination hmul - hN3
  -- Squarefree decomposition of G_b * R_F = S_b^2 * H_b!
  obtain ⟨c0, c1, L, hc0, hNdom_eq, hNdom_deg, hL4_deg, hNdom_ne, hd1, hd2, hNmult1, hNeval⟩ := Ndom_decomp
  let G_b : Fld[X] := D.gj 2 * Smis
  have hGb_ne : G_b ≠ 0 := mul_ne_zero D.g2_ne_zero hSmis_ne
  obtain ⟨S_b, H_b, hGbRF_eq, hHb_sf⟩ := exists_sq_mul_squarefree (G_b * R_F) (mul_ne_zero hGb_ne hRF_ne)
  have hSb_ne : S_b ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num), zero_mul] at hGbRF_eq; exact mul_ne_zero hGb_ne hRF_ne hGbRF_eq
  have hHb_ne : H_b ≠ 0 := hHb_sf.ne_zero
  -- Exact Wronskian-Hb identity: S2U^2 * S_b^2 * (C c0 * H_b + Ndom * H_b') = Smis^2 * p(X^2)^5 * M20(X^2)!
  have hHb_wr : S2U ^ 2 * S_b ^ 2 * (C c0 * H_b + Ndom * H_b.derivative) =
      Smis ^ 2 * S.p.comp (X ^ 2) ^ 5 * S.M20.comp (X ^ 2) := by
    have hbase : Ndom * S2U ^ 2 * (S_b ^ 2 * H_b) = Smis ^ 2 * (D.gj 2 * S.H1) := by
      rw [← hGbRF_eq, hRF_def, ← hSmis_Shit]; dsimp [G_b]; ring
    have hd := congrArg Polynomial.derivative hbase
    have hL : (Ndom * S2U ^ 2 * (S_b ^ 2 * H_b)).derivative =
        S2U ^ 2 * S_b ^ 2 * (C c0 * H_b + Ndom * H_b.derivative) := by
      rw [show Ndom * S2U ^ 2 * (S_b ^ 2 * H_b) = (S2U * S_b) ^ 2 * (Ndom * H_b) by ring,
        derivative_mul, char2_derivative_sq, zero_mul, zero_add, derivative_mul, hd1]; ring
    have hR : (Smis ^ 2 * (D.gj 2 * S.H1)).derivative =
        Smis ^ 2 * S.p.comp (X ^ 2) ^ 5 * S.M20.comp (X ^ 2) := by
      rw [derivative_mul, char2_derivative_sq, zero_mul, zero_add, hb1c1_wr]; ring
    rw [hL, hR] at hd; exact hd
  have hHb_rhs_ne : Smis ^ 2 * S.p.comp (X ^ 2) ^ 5 * S.M20.comp (X ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hSmis_ne) (pow_ne_zero 5 (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
      (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne)
  have hHb_op_ne : C c0 * H_b + Ndom * H_b.derivative ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hHb_wr; exact hHb_rhs_ne hHb_wr.symm
  -- Exact degree identity from hHb_wr!
  have hHb_deg_id : (C c0 * H_b + Ndom * H_b.derivative).natDegree +
      (D.gj 2).natDegree + S.H1.natDegree =
      H_b.natDegree + N + 10 * S.p.natDegree + 2 * S.M20.natDegree := by
    have h1 := congrArg Polynomial.natDegree hHb_wr
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 (hlin_ne _)) (pow_ne_zero 2 hSb_ne)) hHb_op_ne,
      natDegree_mul (pow_ne_zero 2 (hlin_ne _)) (pow_ne_zero 2 hSb_ne), natDegree_pow, natDegree_pow,
      hlin_deg, natDegree_mul (mul_ne_zero (pow_ne_zero 2 hSmis_ne) (pow_ne_zero 5 (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
        (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne),
      natDegree_mul (pow_ne_zero 2 hSmis_ne) (pow_ne_zero 5 (mt (comp_X_sq_eq_zero_iff _).mp S.hp)),
      natDegree_pow, natDegree_pow, natDegree_comp_X_sq, natDegree_comp_X_sq, hSmis_deg] at h1
    have h2 := congrArg Polynomial.natDegree hGbRF_eq
    rw [natDegree_mul hGb_ne hRF_ne, natDegree_mul D.g2_ne_zero hSmis_ne, hSmis_deg,
      natDegree_mul (pow_ne_zero 2 hSb_ne) hHb_ne, natDegree_pow] at h2
    have hNsum := D.n_sum_eq_N
    omega
  -- Step 4: Set up finite root set S_fin over E = AlgebraicClosure Fld for pointwise STEP 0B & ODE!
  let E := AlgebraicClosure Fld
  let ι : Fld →+* E := algebraMap Fld E
  let p1 : Fld[X] := S.p / S.D2
  have hp_fac : S.p = S.D2 * p1 := (EuclideanDomain.mul_div_cancel' S.D2_ne_zero S.D2_dvd_p).symm
  have hp1_ne : p1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hp_fac; exact S.hp hp_fac
  have hS_fin_def : ∃ S_fin : Finset E,
      (∀ i : Idx, ι (BinaryIRSProfile.domain i) ∈ S_fin) ∧
      ((D.gj 2).map ι).roots.toFinset ⊆ S_fin ∧
      (R_F.map ι).roots.toFinset ⊆ S_fin ∧
      (S.H1.map ι).roots.toFinset ⊆ S_fin ∧
      (S_b.map ι).roots.toFinset ⊆ S_fin ∧
      (H_b.map ι).roots.toFinset ⊆ S_fin ∧
      (S.D1.map ι).roots.toFinset ⊆ S_fin ∧
      ((S.M20.comp (X ^ 2)).map ι).roots.toFinset ⊆ S_fin ∧
      ((p1.comp (X ^ 2)).map ι).roots.toFinset ⊆ S_fin ∧
      ((S.p.comp (X ^ 2)).map ι).roots.toFinset ⊆ S_fin ∧
      ((D.ResY).map ι).roots.toFinset ⊆ S_fin := by
    refine ⟨Finset.univ.image (fun i : Idx => ι (BinaryIRSProfile.domain i)) ∪
        ((D.gj 2).map ι).roots.toFinset ∪ (R_F.map ι).roots.toFinset ∪ (S.H1.map ι).roots.toFinset ∪
        (S_b.map ι).roots.toFinset ∪ (H_b.map ι).roots.toFinset ∪ (S.D1.map ι).roots.toFinset ∪
        ((S.M20.comp (X ^ 2)).map ι).roots.toFinset ∪ ((p1.comp (X ^ 2)).map ι).roots.toFinset ∪
        ((S.p.comp (X ^ 2)).map ι).roots.toFinset ∪ (D.ResY.map ι).roots.toFinset, ?_⟩
    refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; left; left; left; left; left; left; left; left; left; exact ⟨i, rfl⟩
    all_goals intro a ha; simp [ha]
  obtain ⟨S_fin, hS_dom, hS_g2, hS_RF, hS_H1, hS_Sb, hS_Hb, hS_D1, hS_M20, hS_p1, hS_p, hS_Res⟩ := hS_fin_def
  let s2e_pred : E → Prop := fun a =>
    (((S0.map ι).rootMultiplicity a + (S1U.map ι).rootMultiplicity a +
      (S1noU.map ι).rootMultiplicity a + (S2U.map ι).rootMultiplicity a +
      (S2noU.map ι).rootMultiplicity a = 0) ∨
      (S2noU.map ι).rootMultiplicity a = 1) ∧
    ((D.gj 2).map ι).rootMultiplicity a = 1
  let s2e_cnt : ℕ := (S_fin.filter s2e_pred).card
  let s3ext_pred : E → Prop := fun a =>
    ((S0.map ι).rootMultiplicity a + (S1U.map ι).rootMultiplicity a +
      (S1noU.map ι).rootMultiplicity a + (S2U.map ι).rootMultiplicity a +
      (S2noU.map ι).rootMultiplicity a = 0) ∧
    ((D.gj 2).map ι).rootMultiplicity a = 3 ∧
    ((S.M20.map ι).rootMultiplicity (a ^ 2) -
      (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) = 0)
  let s3ext_cnt : ℕ := (S_fin.filter s3ext_pred).card
  let s3e2_pred : E → Prop := fun a =>
    (S2noU.map ι).rootMultiplicity a = 1 ∧
    ((D.gj 2).map ι).rootMultiplicity a = 3 ∧
    ((S.M20.map ι).rootMultiplicity (a ^ 2) -
      (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) = 0) ∧
    ((if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then
        let i := Classical.choose h
        if 3 ≤ D.k i then 2 * (D.k i - 2) else 0
      else 0) = 0)
  let s3e2_cnt : ℕ := (S_fin.filter s3e2_pred).card
  -- Key helper: D1^5 ∣ H1 implies 2*deg(D1) + (n1 - e1) + 3*(n2 + n3 - e2) ≤ deg(H1)!
  have hD1_H1_row183 : 2 * S.D1.natDegree + I1U.card + 3 * I2U.card ≤ S.H1.natDegree := by
    have hpt : ∀ a ∈ S_fin,
        2 * (S.D1.map ι).rootMultiplicity a +
          ((S1U.map ι).rootMultiplicity a + 3 * (S2U.map ι).rootMultiplicity a) ≤
        (S.H1.map ι).rootMultiplicity a := by
      intro a _
      have hd1 : (S.D1.map ι).rootMultiplicity a ≤ 1 := by
        have := S.D1_rootMultiplicity_le_one
        have hD1sf : Squarefree S.D1 := by
          intro r hr
          have hr2 : (r ^ 2).natDegree = 2 * r.natDegree := natDegree_pow r 2
          have hsq : r ^ 2 ∣ S.D1 := by rw [sq]; exact hr
          rcases hsq with ⟨w, hw⟩
          have hsq2 : (r ^ 2) ^ 2 ∣ S.D2.comp (X ^ 2) := by rw [← S.D1_sq, hw]; exact ⟨w ^ 2, by ring⟩
          have hr_ev : (r ^ 2) = (evenPart (r ^ 2)).comp (X ^ 2) := by
            have hdec := evenPart_add_X_oddPart (r ^ 2)
            have hodd : oddPart (r ^ 2) = 0 := by
              have h1 := congrArg Polynomial.derivative hdec
              rw [derivative_even_odd_char2, char2_derivative_sq] at h1
              exact (comp_X_sq_eq_zero_iff _).mp h1
            rw [hodd, zero_comp, mul_zero, add_zero] at hdec; exact hdec.symm
          have hD2d : (evenPart (r ^ 2)) ^ 2 ∣ S.D2 := by
            rcases hsq2 with ⟨W, hW⟩
            have hW_ev : W = (evenPart W).comp (X ^ 2) := by
              have hdec := evenPart_add_X_oddPart W
              have hodd : oddPart W = 0 := by
                have h1 := congrArg Polynomial.derivative hW
                rw [derivative_comp_X_sq_char2, derivative_mul, char2_derivative_sq, zero_mul, zero_add] at h1
                have hW' : W.derivative = 0 := (mul_eq_zero.mp h1.symm).resolve_left (by
                  intro h0; rw [h0, zero_mul] at hW; exact (mt (comp_X_sq_eq_zero_iff _).mp S.D2_ne_zero) hW)
                have h2 := congrArg Polynomial.derivative hdec
                rw [derivative_even_odd_char2, hW'] at h2
                exact (comp_X_sq_eq_zero_iff _).mp h2
              rw [hodd, zero_comp, mul_zero, add_zero] at hdec; exact hdec.symm
            refine ⟨evenPart W, ?_⟩
            apply sub_eq_zero.mp
            apply (comp_X_sq_eq_zero_iff _).mp
            rw [sub_comp, mul_comp, pow_comp, ← hr_ev, ← hW_ev, hW, sub_self]
          have hu := S.D2_squarefree (evenPart (r ^ 2)) (by rw [← sq]; exact hD2d)
          have h0 : (evenPart (r ^ 2)).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
          have hr0 : r.natDegree = 0 := by
            have := congrArg Polynomial.natDegree hr_ev
            rw [natDegree_pow, natDegree_comp_X_sq, h0] at this; omega
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hr0
          have hrne : r ≠ 0 := by intro h; subst h; simp at hw; exact S.D1_ne_zero hw
          have hc0 : r.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hC; exact hrne hC
          rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        exact rootMultiplicity_map_le_one_of_squarefree hD1sf a
      have h5 : 5 * (S.D1.map ι).rootMultiplicity a ≤ (S.H1.map ι).rootMultiplicity a := by
        rcases S.D1_pow5_dvd_H1 with ⟨w, hw⟩
        have hwE : S.H1.map ι = (S.D1.map ι) ^ 5 * w.map ι := by rw [hw, Polynomial.map_mul, Polynomial.map_pow]
        have hH1E : S.H1.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr S.H1_ne_zero
        have hD1E : S.D1.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero
        have hwne : w.map ι ≠ 0 := fun h0 => hH1E (by rw [hwE, h0, mul_zero])
        rw [hwE, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 hD1E) hwne), rootMultiplicity_pow_eq (S.D1.map ι) hD1E 5 a]
        omega
      have hshit_le : (S1U.map ι).rootMultiplicity a + 3 * (S2U.map ι).rootMultiplicity a ≤
          (S.H1.map ι).rootMultiplicity a := by
        have hwE : S.H1.map ι = S1U.map ι * (S2U.map ι) ^ 3 * R_F.map ι := by
          rw [hRF_def]; dsimp [Shit]; simp only [Polynomial.map_mul, Polynomial.map_pow]
        have hS1E : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1U)
        have hS2E : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2U)
        have hRFE : R_F.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hRF_ne
        rw [hwE, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)) hRFE),
          rootMultiplicity_mul (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)),
          rootMultiplicity_pow_eq (S2U.map ι) hS2E 3 a]
        exact Nat.le_add_right _ _
      have h1U : (S1U.map ι).rootMultiplicity a ≤ 1 := by rw [hlin_rm]; split_ifs <;> omega
      have h2U : (S2U.map ι).rootMultiplicity a ≤ 1 := by rw [hlin_rm]; split_ifs <;> omega
      have hdisj : (S1U.map ι).rootMultiplicity a = 0 ∨ (S2U.map ι).rootMultiplicity a = 0 := by
        rw [hlin_rm, hlin_rm]; split_ifs with h1 h2
        · exfalso; rcases h1 with ⟨i, hi, rfl⟩; rcases h2 with ⟨j, hj, heq⟩
          have hij := BinaryIRSProfile.domain.injective (ι.injective heq); subst hij
          simp only [I1U, I2U, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
        · right; rfl
        · left; rfl
        · left; rfl
      omega
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hS1U_sub : (S1U.map ι).roots.toFinset ⊆ S_fin := fun a ha => by
      have hne1 : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1U)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne1] at ha
      have hrm : (S1U.map ι).rootMultiplicity a ≠ 0 := fun h0 => hne1 ((rootMultiplicity_eq_zero_iff.mp h0) ha)
      rw [hlin_rm] at hrm; split_ifs at hrm with h
      · rcases h with ⟨i, _, rfl⟩; exact hS_dom i
      · exact absurd rfl hrm
    have hS2U_sub : (S2U.map ι).roots.toFinset ⊆ S_fin := fun a ha => by
      have hne2 : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2U)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne2] at ha
      have hrm : (S2U.map ι).rootMultiplicity a ≠ 0 := fun h0 => hne2 ((rootMultiplicity_eq_zero_iff.mp h0) ha)
      rw [hlin_rm] at hrm; split_ifs at hrm with h
      · rcases h with ⟨i, _, rfl⟩; exact hS_dom i
      · exact absurd rfl hrm
    rw [sum_rootMultiplicity_map_eq_natDegree S.D1 S.D1_ne_zero S_fin hS_D1,
      sum_rootMultiplicity_map_eq_natDegree S1U (hlin_ne I1U) S_fin hS1U_sub,
      sum_rootMultiplicity_map_eq_natDegree S2U (hlin_ne I2U) S_fin hS2U_sub,
      sum_rootMultiplicity_map_eq_natDegree S.H1 S.H1_ne_zero S_fin hS_H1,
      hlin_deg, hlin_deg] at hsum
    omega
  -- Step 5: Master `ODE_holds` theorem (proves BOTH `b1Rows` AND row 211/218 when `zRaw c0 c1 R_F Q_raw = 0`)!
  have hODE_holds_bounds : zRaw c0 c1 R_F Q_raw = 0 →
      (2 * ((D.gj 2).natDegree : ℤ) - 2 * (S.H1.natDegree : ℤ) + 2 * (D.n1 : ℤ) + 6 * (D.n2 : ℤ) -
        6 * (D.nt : ℤ) - 2 * (D.n0 : ℤ) - 10 * (e1_cnt : ℤ) - 22 * (e2_cnt : ℤ) - 14 * (erem_cnt : ℤ) ≤ 0) ∧
      (((D.gj 2).natDegree : ℤ) - (S.H1.natDegree : ℤ) + (D.n1 : ℤ) + 3 * (D.n2 : ℤ) - (D.n3 : ℤ) -
        4 * (D.nt : ℤ) - (D.n0 : ℤ) - 5 * (e1_cnt : ℤ) - 8 * (e2_cnt : ℤ) - 3 * (erem_cnt : ℤ) ≤ 0) ∧
      (2 * (I1U.card : ℤ) + 3 * (I2U.card : ℤ) - (erem_cnt : ℤ) ≤ (S.H1.natDegree : ℤ)) ∧
      ((((D.gj 2).natDegree : ℤ) - (S.H1.natDegree : ℤ) + 2 * (D.n1 : ℤ) + 3 * (D.n2 : ℤ) - (D.n3 : ℤ) -
        4 * (D.nt : ℤ) - (D.n0 : ℤ) - 6 * (e1_cnt : ℤ) - 8 * (e2_cnt : ℤ) - 3 * (erem_cnt : ℤ) +
        (S.D1.natDegree : ℤ) + 3 * (s2e_cnt : ℤ) + 4 * (s3e2_cnt : ℤ) ≤ 0) ∧
      ((((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 1).card ≤
        s2e_cnt + D.n0 + e1_cnt + D.n3 + D.nt + erem_cnt + S.D1.natDegree) ∧
      ((((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 3).card ≤
        s3ext_cnt + s3e2_cnt + D.n0 + e1_cnt + D.n3 + D.nt + erem_cnt + S.D1.natDegree) ∧
      (s3ext_cnt ≤ S.p.natDegree) ∧
      ((6 * (S.p.natDegree : ℤ) - 2 * (S.D1.natDegree : ℤ) ≤
          2 * (((D.gj 2).natDegree : ℤ) + (D.n0 : ℤ) + (e1_cnt : ℤ) + (e2_cnt : ℤ) +
            ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)))) ∨
       (34 * (s3ext_cnt : ℤ) ≤
          4 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)) +
          2 * ((D.gj 2).natDegree : ℤ) + 2 * ((D.n0 : ℤ) + (e1_cnt : ℤ) + (e2_cnt : ℤ))) ∨
       (16 * (s3ext_cnt : ℤ) ≤
          2 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)) +
          2 * (S.p.natDegree : ℤ)))) := by
    intro hz0
    have hzE : zRaw (ι c0) (ι c1) (R_F.map ι) (Q_raw.map ι) = 0 := by
      have hmap : zRaw (ι c0) (ι c1) (R_F.map ι) (Q_raw.map ι) = (zRaw c0 c1 R_F Q_raw).map ι := by
        unfold zRaw
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          derivative_map, hasse_map_eq]
      rw [hmap, hz0, Polynomial.map_zero]
    have hRF_E : R_F.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hRF_ne
    have hQ_E : Q_raw.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hQ_raw_ne
    have hc0E : ι c0 ≠ 0 := mt (fun h => ι.injective (by rw [map_zero]; exact h)) hc0
    -- Local quantities at every a ∈ S_fin!
    let n0_l : E → ℕ := fun a => (S0.map ι).rootMultiplicity a
    let m1_l : E → ℕ := fun a => (S1U.map ι).rootMultiplicity a
    let e1_l : E → ℕ := fun a => (S1noU.map ι).rootMultiplicity a
    let e2_l : E → ℕ := fun a => (S2noU.map ι).rootMultiplicity a
    let k2hit_l : E → ℕ := fun a => (S2U.map ι).rootMultiplicity a
    let nu_l : E → ℕ := fun a => n0_l a + m1_l a + e1_l a + k2hit_l a + e2_l a
    let L_l : E → ℕ := fun a =>
      if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then
        let i := Classical.choose h
        if 3 ≤ D.k i then 2 * (D.k i - 2) else 0
      else 0
    let erem_l : E → ℕ := fun a =>
      (S.M20.map ι).rootMultiplicity (a ^ 2) -
        (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0)
    let d2_l : E → ℕ := fun a => (S.D1.map ι).rootMultiplicity a
    let a1_l : E → ℕ := fun a => (p1.map ι).rootMultiplicity (a ^ 2)
    let g_l : E → ℕ := fun a => (S_b.map ι).rootMultiplicity a
    let b_l : E → ℕ := fun a => (H_b.map ι).rootMultiplicity a
    let rF_l : E → ℕ := fun a => (R_F.map ι).rootMultiplicity a
    let c_l : E → ℕ := fun a => ((D.gj 2).map ι).rootMultiplicity a
    let s2e_l : E → ℕ := fun a => if (nu_l a = 0 ∨ e2_l a = 1) ∧ c_l a = 1 then 1 else 0
    let s3ext_l : E → ℕ := fun a => if nu_l a = 0 ∧ c_l a = 3 ∧ erem_l a = 0 then 1 else 0
    let s3e2_l : E → ℕ := fun a => if e2_l a = 1 ∧ c_l a = 3 ∧ erem_l a = 0 ∧ L_l a = 0 then 1 else 0
    let W_b : Fld[X] := C c0 * H_b + Ndom * H_b.derivative
    let w_l : E → ℕ := fun a => (W_b.map ι).rootMultiplicity a
    -- Verify all hypotheses of step0B_bound1 & step0B_bound2 & k1U_row at EVERY a ∈ S_fin!
    have hpt_all : ∀ a ∈ S_fin,
        (2 * ((c_l a : ℤ) - (rF_l a : ℤ)) ≤
          2 * (n0_l a : ℤ) + 8 * (e1_l a : ℤ) + 16 * (e2_l a : ℤ) + 14 * (erem_l a : ℤ) + 3 * (L_l a : ℤ)) ∧
        (((c_l a : ℤ) - (rF_l a : ℤ)) ≤
          (n0_l a : ℤ) + 4 * (e1_l a : ℤ) + 5 * (e2_l a : ℤ) + 3 * (erem_l a : ℤ) + 2 * (L_l a : ℤ)) ∧
        (2 * (m1_l a : ℤ) + 3 * (k2hit_l a : ℤ) - (erem_l a : ℤ) ≤ ((S.H1.map ι).rootMultiplicity a : ℤ)) ∧
        (((c_l a : ℤ) - (rF_l a : ℤ) + 3 * (s2e_l a : ℤ) + 4 * (s3e2_l a : ℤ)) ≤
          (n0_l a : ℤ) - (m1_l a : ℤ) + 4 * (e1_l a : ℤ) + 5 * (e2_l a : ℤ) + 3 * (erem_l a : ℤ) + 2 * (L_l a : ℤ) - (d2_l a : ℤ)) ∧
        ((if c_l a = 1 then (1 : ℕ) else 0) ≤
          s2e_l a + n0_l a + e1_l a + L_l a / 2 + erem_l a + d2_l a) ∧
        ((if c_l a = 3 then (1 : ℕ) else 0) ≤
          s3ext_l a + s3e2_l a + n0_l a + e1_l a + L_l a / 2 + erem_l a + d2_l a) ∧
        (10 * (a1_l a + d2_l a) ≤ 2 * g_l a + w_l a) ∧
        (w_l a % 2 = 0) ∧
        (s3ext_l a = 1 → 1 ≤ a1_l a + d2_l a ∧ 3 ≤ g_l a ∧ 2 * g_l a ≤ rF_l a + 3 ∧ 2 * g_l a + w_l a = 10 * (a1_l a + d2_l a)) := by
      intro a _
      have hd2_le : d2_l a ≤ 1 := by
        dsimp [d2_l]
        -- D1^2 = D2(X^2) ⇒ D1.rootMultiplicity a = D2.rootMultiplicity (a^2) ≤ 1!
        have hD1_rm : (S.D1.map ι).rootMultiplicity a = (S.D2.map ι).rootMultiplicity (a ^ 2) := by
          have h2 : 2 * (S.D1.map ι).rootMultiplicity a = 2 * (S.D2.map ι).rootMultiplicity (a ^ 2) := by
            have hL : ((S.D1 ^ 2).map ι).rootMultiplicity a = 2 * (S.D1.map ι).rootMultiplicity a := by
              rw [Polynomial.map_pow, sq, rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero)
                ((Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero))]; ring
            have hR : ((S.D2.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * (S.D2.map ι).rootMultiplicity (a ^ 2) := by
              -- Use rootMultiplicity_map_eq if a in Fld, else directly from D2_squarefree!
              have hsq : (X - C a : E[X]) ^ 2 = X ^ 2 - C (a ^ 2) := by
                have h2 : (2 : E[X]) = 0 := CharTwo.two_eq_zero
                simp only [sub_eq_add_neg, CharTwo.neg_eq, map_pow]
                calc (X + C a) ^ 2 = X ^ 2 + 2 * X * C a + C a ^ 2 := by ring
                  _ = X ^ 2 + C a ^ 2 := by rw [h2]; ring
              rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
              have hD2E : S.D2.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D2_ne_zero
              have hD2cE : (S.D2.map ι).comp (X ^ 2) ≠ 0 := mt (comp_X_sq_eq_zero_iff _).mp hD2E
              have hd1 : (S.D2.map ι).rootMultiplicity (a ^ 2) ≤ 1 :=
                rootMultiplicity_map_le_one_of_squarefree S.D2_squarefree (a ^ 2)
              have hev : ((S.D2.map ι).comp (X ^ 2)).eval a = (S.D2.map ι).eval (a ^ 2) := by
                simp [eval_comp]
              by_cases h0 : (S.D2.map ι).eval (a ^ 2) = 0
              · have hrm1 : (S.D2.map ι).rootMultiplicity (a ^ 2) = 1 := by
                  have hge1 : 1 ≤ (S.D2.map ι).rootMultiplicity (a ^ 2) :=
                    (le_rootMultiplicity_iff hD2E).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr h0)
                  omega
                rw [hrm1, mul_one]
                have hd2 : (X - C a) ^ 2 ∣ (S.D2.map ι).comp (X ^ 2) := by
                  rcases dvd_iff_isRoot.mpr h0 with ⟨q, hq⟩
                  exact ⟨q.comp (X ^ 2), by rw [hq, mul_comp, sub_comp, X_comp, C_comp, hsq]⟩
                have hge2 : 2 ≤ ((S.D2.map ι).comp (X ^ 2)).rootMultiplicity a := (le_rootMultiplicity_iff hD2cE).mpr hd2
                have hle2 : ((S.D2.map ι).comp (X ^ 2)).rootMultiplicity a ≤ 2 := by
                  by_contra h3
                  have hd3 : (X - C a) ^ 3 ∣ (S.D2.map ι).comp (X ^ 2) :=
                    (pow_dvd_pow _ (by omega : 3 ≤ ((S.D2.map ι).comp (X ^ 2)).rootMultiplicity a)).trans
                      (pow_rootMultiplicity_dvd _ a)
                  rcases dvd_iff_isRoot.mpr h0 with ⟨q, hq⟩
                  have hq0 : q.eval (a ^ 2) ≠ 0 := by
                    intro hq0'
                    have hdq : (X - C (a ^ 2)) ^ 2 ∣ S.D2.map ι := by
                      rcases dvd_iff_isRoot.mpr hq0' with ⟨w, hw⟩; exact ⟨w, by rw [hq, hw]; ring⟩
                    have := (le_rootMultiplicity_iff hD2E).mpr hdq; omega
                  have hfac : (S.D2.map ι).comp (X ^ 2) = (X - C a) ^ 2 * q.comp (X ^ 2) := by
                    rw [hq, mul_comp, sub_comp, X_comp, C_comp, hsq]
                  rw [hfac, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one] at hd3
                  have hdq1 : X - C a ∣ q.comp (X ^ 2) :=
                    (mul_dvd_mul_iff_left (pow_ne_zero 2 (X_sub_C_ne_zero a))).mp hd3
                  exact hq0 (by simpa [IsRoot, eval_comp] using dvd_iff_isRoot.mp hdq1)
                omega
              · have hrm0 : (S.D2.map ι).rootMultiplicity (a ^ 2) = 0 :=
                  rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr h0)
                have hrm0' : ((S.D2.map ι).comp (X ^ 2)).rootMultiplicity a = 0 :=
                  rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd (by rwa [← hev]) h0)
                rw [hrm0, hrm0', mul_zero]
            rw [← hL, ← hR, S.D1_sq]
          omega
        rw [hD1_rm]; exact rootMultiplicity_map_le_one_of_squarefree S.D2_squarefree (a ^ 2)
      have hb_le : b_l a ≤ 1 := rootMultiplicity_map_le_one_of_squarefree hHb_sf a
      have hL_ev : L_l a % 2 = 0 := by dsimp [L_l]; split_ifs <;> omega
      have htot : c_l a + rF_l a + (n0_l a + e1_l a + e2_l a) = 2 * g_l a + b_l a := by
        have hEq := congrArg (fun f : Fld[X] => (f.map ι).rootMultiplicity a) hGbRF_eq
        have hSmisE : Smis.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hSmis_ne
        have hGbE : G_b.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hGb_ne
        have hSbE : S_b.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hSb_ne
        have hHbE : H_b.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hHb_ne
        have hS0E : S0.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hS1nE : S1noU.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hS2nE : S2noU.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hSmis_rm : (Smis.map ι).rootMultiplicity a = n0_l a + e1_l a + e2_l a := by
          dsimp [Smis, n0_l, e1_l, e2_l]
          rw [Polynomial.map_mul, Polynomial.map_mul,
            rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS0E hS1nE) hS2nE),
            rootMultiplicity_mul (mul_ne_zero hS0E hS1nE)]
        have hg2E : (D.gj 2).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
        simp only [Polynomial.map_mul, Polynomial.map_pow] at hEq
        rw [rootMultiplicity_mul (mul_ne_zero hGbE hRF_E),
          show (G_b.map ι).rootMultiplicity a = c_l a + (Smis.map ι).rootMultiplicity a by
            dsimp [G_b, c_l]; rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero hg2E hSmisE)],
          hSmis_rm, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hSbE) hHbE),
          sq, rootMultiplicity_mul (mul_ne_zero hSbE hSbE)] at hEq
        dsimp [rF_l, g_l, b_l] at hEq ⊢; omega
      have hwr_eq : 2 * k2hit_l a + 2 * g_l a + w_l a =
          2 * (n0_l a + e1_l a + e2_l a) + 10 * (a1_l a + d2_l a) + 2 * (S.M20.map ι).rootMultiplicity (a ^ 2) := by
        have hEq := congrArg (fun f : Fld[X] => (f.map ι).rootMultiplicity a) hHb_wr
        have hRHS_ne : (Smis.map ι) ^ 2 * ((S.p.comp (X ^ 2)).map ι) ^ 5 * ((S.M20.comp (X ^ 2)).map ι) ≠ 0 := by
          have := (Polynomial.map_ne_zero_iff ι.injective).mpr hHb_rhs_ne
          simpa [Polynomial.map_mul, Polynomial.map_pow] using this
        have hSmisE : Smis.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hSmis_ne
        have hpE : (S.p.comp (X ^ 2)).map ι ≠ 0 :=
          (Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
        have hM20E : (S.M20.comp (X ^ 2)).map ι ≠ 0 :=
          (Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne)
        have hS2UE : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hSbE : S_b.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hSb_ne
        have hWbE : W_b.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hHb_op_ne
        have hLHS_rm : ((S2U.map ι) ^ 2 * (S_b.map ι) ^ 2 * W_b.map ι).rootMultiplicity a = 2 * k2hit_l a + 2 * g_l a + w_l a := by
          rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hS2UE) (pow_ne_zero 2 hSbE)) hWbE),
            rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hS2UE) (pow_ne_zero 2 hSbE)),
            sq, sq, rootMultiplicity_mul (mul_ne_zero hS2UE hS2UE), rootMultiplicity_mul (mul_ne_zero hSbE hSbE)]
          dsimp [k2hit_l, g_l, w_l]; ring
        have hp_rm : ((S.p.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * (a1_l a + d2_l a) := by
          have hp_comp : S.p.comp (X ^ 2) = S.D1 ^ 2 * p1.comp (X ^ 2) := by
            rw [hp_fac, mul_comp, S.D1_sq]
          have hp1c_rm : ((p1.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * a1_l a :=
            rootMultiplicity_comp_X_sq_map_nonK p1 hp1_ne a
          rw [hp_comp, Polynomial.map_mul, Polynomial.map_pow,
            rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 ((Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero))
              ((Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp hp1_ne))),
            sq, rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero)
              ((Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero)), hp1c_rm]
          dsimp [d2_l]; ring
        have hM20_rm : ((S.M20.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * (S.M20.map ι).rootMultiplicity (a ^ 2) :=
          rootMultiplicity_comp_X_sq_map_nonK S.M20 hM20_ne a
        have hSmis_rm : (Smis.map ι).rootMultiplicity a = n0_l a + e1_l a + e2_l a := by
          dsimp [Smis, n0_l, e1_l, e2_l]
          rw [Polynomial.map_mul, Polynomial.map_mul,
            rootMultiplicity_mul (mul_ne_zero (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I0))
              ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1noU)))
              ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2noU))),
            rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I0))
              ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1noU)))]
        have hRHS_rm : ((Smis.map ι) ^ 2 * ((S.p.comp (X ^ 2)).map ι) ^ 5 * ((S.M20.comp (X ^ 2)).map ι)).rootMultiplicity a =
            2 * (n0_l a + e1_l a + e2_l a) + 10 * (a1_l a + d2_l a) + 2 * (S.M20.map ι).rootMultiplicity (a ^ 2) := by
          rw [rootMultiplicity_mul hRHS_ne, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hSmisE) (pow_ne_zero 5 hpE)),
            sq, rootMultiplicity_mul (mul_ne_zero hSmisE hSmisE), hSmis_rm, hM20_rm,
            rootMultiplicity_pow_eq ((S.p.comp (X ^ 2)).map ι) hpE 5 a, hp_rm]; ring
        simp only [Polynomial.map_mul, Polynomial.map_pow] at hEq
        change ((S2U.map ι) ^ 2 * (S_b.map ι) ^ 2 * W_b.map ι).rootMultiplicity a =
          ((Smis.map ι) ^ 2 * ((S.p.comp (X ^ 2)).map ι) ^ 5 * ((S.M20.comp (X ^ 2)).map ι)).rootMultiplicity a at hEq
        rw [hLHS_rm, hRHS_rm] at hEq
        exact hEq
      have hM20_rel : k2hit_l a ≤ (S.M20.map ι).rootMultiplicity (a ^ 2) ∧
          (S.M20.map ι).rootMultiplicity (a ^ 2) ≤ k2hit_l a + L_l a + e1_l a + 2 * e2_l a + erem_l a := by
        by_cases hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i)
        · have hi := Classical.choose_spec hdom
          set i := Classical.choose hdom
          have hbase_le : baseM20 i ≤ (S.M20.map ι).rootMultiplicity (a ^ 2) := by
            rw [hi, ← map_pow, rootMultiplicity_map_eq]
            exact (le_rootMultiplicity_iff hM20_ne).mpr (hbaseM20_dvd i)
          have herem_def : erem_l a = (S.M20.map ι).rootMultiplicity (a ^ 2) - baseM20 i := by
            dsimp [erem_l]; rw [dif_pos hdom]
          have hL_def : L_l a = if 3 ≤ D.k i then 2 * (D.k i - 2) else 0 := by
            dsimp [L_l]; rw [dif_pos hdom]
          have hk2h : k2hit_l a = if 2 ≤ D.k i ∧ S.isU0 i then 1 else 0 := by
            dsimp [k2hit_l]; rw [hlin_rm]
            by_cases h2 : 2 ≤ D.k i ∧ S.isU0 i
            · rw [if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hi⟩, if_pos h2]
            · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
              have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
              simp only [I2U, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact h2 hj
          have he1_def : e1_l a = if D.k i = 1 ∧ ¬ S.isU0 i then 1 else 0 := by
            dsimp [e1_l]; rw [hlin_rm]
            by_cases h2 : D.k i = 1 ∧ ¬ S.isU0 i
            · rw [if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hi⟩, if_pos h2]
            · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
              have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
              simp only [I1noU, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact h2 hj
          have he2_def : e2_l a = if 2 ≤ D.k i ∧ ¬ S.isU0 i then 1 else 0 := by
            dsimp [e2_l]; rw [hlin_rm]
            by_cases h2 : 2 ≤ D.k i ∧ ¬ S.isU0 i
            · rw [if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hi⟩, if_pos h2]
            · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
              have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
              simp only [I2noU, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact h2 hj
          rw [herem_def, hL_def, hk2h, he1_def, he2_def]
          dsimp [baseM20] at hbase_le ⊢
          by_cases hU : S.isU0 i <;>
            simp only [hU, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hbase_le ⊢ <;>
            split_ifs at hbase_le ⊢ <;> omega
        · have herem_def : erem_l a = (S.M20.map ι).rootMultiplicity (a ^ 2) := by
            dsimp [erem_l]; rw [dif_neg hdom, Nat.sub_zero]
          have hk2h0 : k2hit_l a = 0 := by
            dsimp [k2hit_l]; rw [hlin_rm, if_neg (fun ⟨i, _, hi⟩ => hdom ⟨i, hi⟩)]
          omega
      have hS_bound : g_l a ≤ (n0_l a + e1_l a + e2_l a) +
          (L_l a + e1_l a + 2 * e2_l a + erem_l a) + 5 * (a1_l a + d2_l a) := by
        omega
      -- ODE mod-4 condition at a!
      have hode_raw := ode_mod4_of_zRaw_zero hc0E hRF_E hQ_E hzE a
      have hQ_rm : (Q_raw.map ι).rootMultiplicity a = 3 * (n0_l a + e1_l a + e2_l a) + 2 * m1_l a + c_l a := by
        dsimp [Q_raw, Smis, n0_l, m1_l, e1_l, e2_l, c_l]
        have hS0E : S0.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hS1nE : S1noU.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hS2nE : S2noU.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hS1UE : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
        have hg2E : (D.gj 2).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
        have hSmE : (S0.map ι * S1noU.map ι * S2noU.map ι) ≠ 0 := mul_ne_zero (mul_ne_zero hS0E hS1nE) hS2nE
        simp only [Polynomial.map_mul, Polynomial.map_pow]
        rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hSmE) (pow_ne_zero 2 hS1UE)) hg2E),
          rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 hSmE) (pow_ne_zero 2 hS1UE)),
          show ((S0.map ι * S1noU.map ι * S2noU.map ι) ^ 3).rootMultiplicity a =
              3 * (S0.map ι * S1noU.map ι * S2noU.map ι).rootMultiplicity a by
            rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one,
              rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hSmE hSmE) hSmE),
              rootMultiplicity_mul (mul_ne_zero hSmE hSmE)]; ring,
          rootMultiplicity_mul hSmE, rootMultiplicity_mul (mul_ne_zero hS0E hS1nE),
          sq, rootMultiplicity_mul (mul_ne_zero hS1UE hS1UE)]
        ring
      rw [hQ_rm] at hode_raw
      have hode1 : (4 * d2_l a + 3 * (n0_l a + e1_l a + e2_l a) + 2 * m1_l a + c_l a - rF_l a) % 4 ≠ 1 := by
        dsimp [rF_l] at hode_raw ⊢; omega
      -- Now split on whether a is a domain point or non-domain point to verify hpt, hrF, hirr_a1, hk1_c0, htri!
      have hpt_cases :
          (n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0 ∧ nu_l a = 0 ∧ L_l a = 0) ∨
          (n0_l a = 1 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0 ∧ nu_l a = 1 ∧ L_l a = 0) ∨
          (n0_l a = 0 ∧ m1_l a = 1 ∧ e1_l a = 0 ∧ e2_l a = 0 ∧ nu_l a = 1 ∧ L_l a = 0) ∨
          (n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 1 ∧ e2_l a = 0 ∧ nu_l a = 1 ∧ L_l a = 0) ∨
          (n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0 ∧ nu_l a = 1) ∨
          (n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 1 ∧ nu_l a = 1) := by
        by_cases hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i)
        · have hi := Classical.choose_spec hdom
          set i := Classical.choose hdom
          have hmem_rm : ∀ s : Finset Idx, ((linProd s).map ι).rootMultiplicity a = if i ∈ s then 1 else 0 := fun s => by
            rw [hlin_rm]
            by_cases h2 : i ∈ s
            · rw [if_pos ⟨i, h2, hi⟩, if_pos h2]
            · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
              have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this; exact h2 hj
          have hn0 : n0_l a = if D.k i = 0 then 1 else 0 := by dsimp [n0_l, S0]; rw [hmem_rm]; simp [I0]
          have hm1 : m1_l a = if D.k i = 1 ∧ S.isU0 i then 1 else 0 := by dsimp [m1_l, S1U]; rw [hmem_rm]; simp [I1U]
          have he1 : e1_l a = if D.k i = 1 ∧ ¬ S.isU0 i then 1 else 0 := by dsimp [e1_l, S1noU]; rw [hmem_rm]; simp [I1noU]
          have hk2 : k2hit_l a = if 2 ≤ D.k i ∧ S.isU0 i then 1 else 0 := by dsimp [k2hit_l, S2U]; rw [hmem_rm]; simp [I2U]
          have he2 : e2_l a = if 2 ≤ D.k i ∧ ¬ S.isU0 i then 1 else 0 := by dsimp [e2_l, S2noU]; rw [hmem_rm]; simp [I2noU]
          have hL : L_l a = if 3 ≤ D.k i then 2 * (D.k i - 2) else 0 := by dsimp [L_l]; rw [dif_pos hdom]
          by_cases hk0 : D.k i = 0
          · right; left; dsimp [nu_l]; rw [hn0, hm1, he1, hk2, he2, hL]; simp [hk0]
          · by_cases hk1 : D.k i = 1
            · by_cases hU : S.isU0 i
              · right; right; left; dsimp [nu_l]; rw [hn0, hm1, he1, hk2, he2, hL]; simp [hk1, hU]
              · right; right; right; left; dsimp [nu_l]; rw [hn0, hm1, he1, hk2, he2, hL]; simp [hk1, hU]
            · by_cases hU : S.isU0 i
              · right; right; right; right; left; dsimp [nu_l]; rw [hn0, hm1, he1, hk2, he2]
                simp [show 2 ≤ D.k i by omega, show D.k i ≠ 0 by omega, show D.k i ≠ 1 by omega, hU]
              · right; right; right; right; right; dsimp [nu_l]; rw [hn0, hm1, he1, hk2, he2]
                simp [show 2 ≤ D.k i by omega, show D.k i ≠ 0 by omega, show D.k i ≠ 1 by omega, hU]
        · left
          have hzero : ∀ s : Finset Idx, ((linProd s).map ι).rootMultiplicity a = 0 := fun s => by
            rw [hlin_rm, if_neg (fun ⟨i, _, hi⟩ => hdom ⟨i, hi⟩)]
          dsimp [nu_l, n0_l, m1_l, e1_l, k2hit_l, e2_l, L_l, S0, S1U, S1noU, S2U, S2noU]
          rw [hzero, hzero, hzero, hzero, hzero, dif_neg hdom]; simp
      -- Verify hrF_k2hit, hrF_k2mis, hirr_a1, hk1_c0, htri!
      have hrF_k2hit : nu_l a = 1 → n0_l a = 0 → m1_l a = 0 → e1_l a = 0 → e2_l a = 0 →
          L_l a ≤ rF_l a + 8 * erem_l a := by
        intro hnu hn0 hm1 he1 he2
        have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
          by_contra h
          have : nu_l a = 0 := by
            dsimp [nu_l, n0_l, m1_l, e1_l, k2hit_l, e2_l, S0, S1U, S1noU, S2U, S2noU]
            repeat rw [hlin_rm, if_neg (fun ⟨i, _, hi⟩ => h ⟨i, hi⟩)]
          omega
        have hi := Classical.choose_spec hdom
        set i := Classical.choose hdom
        have hk2U : 2 ≤ D.k i ∧ S.isU0 i := by
          have hk21 : k2hit_l a = 1 := by dsimp [nu_l] at hnu; omega
          dsimp [k2hit_l] at hk21; rw [hlin_rm] at hk21; split_ifs at hk21 with h
          rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
          have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
          exact (Finset.mem_filter.mp hj).2
        have hH1_ge : 2 * D.k i - 1 ≤ (S.H1.map ι).rootMultiplicity a := by
          rw [hi, rootMultiplicity_map_eq]; exact (le_rootMultiplicity_iff S.H1_ne_zero).mpr (S.pow_dvd_H1_of_isU0 i hk2U.2)
        have hH1_eq_rF : (S.H1.map ι).rootMultiplicity a = 3 + rF_l a := by
          have hwE : S.H1.map ι = S1U.map ι * (S2U.map ι) ^ 3 * R_F.map ι := by
            rw [hRF_def]; dsimp [Shit]; simp only [Polynomial.map_mul, Polynomial.map_pow]
          have hS1E : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          have hS2E : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          rw [hwE, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)) hRF_E),
            rootMultiplicity_mul (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)),
            rootMultiplicity_pow_eq (S2U.map ι) hS2E 3 a]
          change m1_l a + 3 * k2hit_l a + rF_l a = 3 + rF_l a
          have : k2hit_l a = 1 := by dsimp [nu_l] at hnu; omega
          omega
        have hL_def : L_l a = if 3 ≤ D.k i then 2 * (D.k i - 2) else 0 := by dsimp [L_l]; rw [dif_pos hdom]
        rw [hL_def]; split_ifs <;> omega
      have hrF_k2mis : e2_l a = 1 → L_l a ≤ rF_l a + 5 + 8 * erem_l a := by
        intro he2
        have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
          dsimp [e2_l] at he2; rw [hlin_rm] at he2; split_ifs at he2 with h
          rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
        have hi := Classical.choose_spec hdom
        set i := Classical.choose hdom
        have hk2nU : 2 ≤ D.k i ∧ ¬ S.isU0 i := by
          dsimp [e2_l] at he2; rw [hlin_rm] at he2; split_ifs at he2 with h
          rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
          have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
          exact (Finset.mem_filter.mp hj).2
        have hL_def : L_l a = if 3 ≤ D.k i then 2 * (D.k i - 2) else 0 := by dsimp [L_l]; rw [dif_pos hdom]
        rw [hL_def]
        by_cases hk3 : 3 ≤ D.k i
        · rw [if_pos hk3]
          have hRes_ge : 34 + 18 * (D.k i - 3) ≤ D.ResY.rootMultiplicity (BinaryIRSProfile.domain i) := by
            have := (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (S.pow_dvd_ResY_U1 i hk2nU.2)
            unfold KerD45Data.resOrdU1 at this
            simpa [show D.k i ≠ 0 by omega, show D.k i ≠ 1 by omega, show D.k i ≠ 2 by omega] using this
          have hRes_fac : D.ResY.rootMultiplicity (BinaryIRSProfile.domain i) =
              S.H1.rootMultiplicity (BinaryIRSProfile.domain i) +
              8 * S.M20.rootMultiplicity (BinaryIRSProfile.domain i ^ 2) := by
            rw [hResY_eq, rootMultiplicity_mul (by rw [← hResY_eq]; exact D.ResY_ne_zero)]
            have hMne := mt (comp_X_sq_eq_zero_iff _).mp hM20_ne
            rw [rootMultiplicity_pow_eq (S.M20.comp (X ^ 2)) hMne 4 _, rootMultiplicity_comp_X_sq S.M20 hM20_ne]; ring
          have hH1_eq_rF : S.H1.rootMultiplicity (BinaryIRSProfile.domain i) = rF_l a := by
            rw [← rootMultiplicity_map_eq, ← hi]
            have hwE : S.H1.map ι = S1U.map ι * (S2U.map ι) ^ 3 * R_F.map ι := by
              rw [hRF_def]; dsimp [Shit]; simp only [Polynomial.map_mul, Polynomial.map_pow]
            have hS1E : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
            have hS2E : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
            rw [hwE, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)) hRF_E),
              rootMultiplicity_mul (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)),
              rootMultiplicity_pow_eq (S2U.map ι) hS2E 3 a]
            change m1_l a + 3 * k2hit_l a + rF_l a = rF_l a
            have hm0 : m1_l a = 0 := by rcases hpt_cases with h | h | h | h | h | h <;> omega
            have hk0 : k2hit_l a = 0 := by rcases hpt_cases with h | h | h | h | h | h <;> dsimp [nu_l] at h <;> omega
            omega
          have hM20_eq : S.M20.rootMultiplicity (BinaryIRSProfile.domain i ^ 2) = (2 * D.k i - 2) + erem_l a := by
            have h1 : (S.M20.map ι).rootMultiplicity (a ^ 2) = S.M20.rootMultiplicity (BinaryIRSProfile.domain i ^ 2) := by
              rw [hi, ← map_pow, rootMultiplicity_map_eq]
            have hbase : baseM20 i = 2 * D.k i - 2 := by
              dsimp [baseM20]; simp [show D.k i ≠ 0 by omega, show D.k i ≠ 1 by omega, hk2nU.2]
            have hbase_le : baseM20 i ≤ S.M20.rootMultiplicity (BinaryIRSProfile.domain i ^ 2) :=
              (le_rootMultiplicity_iff hM20_ne).mpr (hbaseM20_dvd i)
            have herem_def : erem_l a = (S.M20.map ι).rootMultiplicity (a ^ 2) - baseM20 i := by
              dsimp [erem_l]; rw [dif_pos hdom]
            rw [h1, hbase] at herem_def; rw [hbase] at hbase_le; omega
          omega
        · rw [if_neg hk3]; omega
      have hirr_a1 : (m1_l a = 1 ∨ (nu_l a = 1 ∧ n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0)) →
          d2_l a = 0 → a1_l a = 0 := by
        intro hUcase hd20
        have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
          by_contra h
          have : m1_l a = 0 ∧ nu_l a = 0 := by
            rcases hpt_cases with h' | h' | h' | h' | h' | h'
            · exact ⟨h'.2.1, h'.2.2.2.2.1⟩
            all_goals
              exfalso; apply h
              have hsum : n0_l a + m1_l a + e1_l a + k2hit_l a + e2_l a = 1 := by dsimp [nu_l] at h'; omega
              have hzero : ∀ s : Finset Idx, ((linProd s).map ι).rootMultiplicity a = 0 := fun s => by
                rw [hlin_rm, if_neg (fun ⟨i, _, hi⟩ => h ⟨i, hi⟩)]
              dsimp [n0_l, m1_l, e1_l, k2hit_l, e2_l, S0, S1U, S1noU, S2U, S2noU] at hsum
              repeat rw [hzero] at hsum
              omega
          rcases hUcase with h1 | h2 <;> omega
        have hi := Classical.choose_spec hdom
        set i := Classical.choose hdom
        have hU0 : S.isU0 i := by
          rcases hUcase with hm1 | h2
          · dsimp [m1_l] at hm1; rw [hlin_rm] at hm1; split_ifs at hm1 with h
            rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
            have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
            exact (Finset.mem_filter.mp hj).2.2
          · have hk2 : k2hit_l a = 1 := by dsimp [nu_l] at h2; omega
            dsimp [k2hit_l] at hk2; rw [hlin_rm] at hk2; split_ifs at hk2 with h
            rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
            have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
            exact (Finset.mem_filter.mp hj).2.2
        have hp_ne : S.p.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0 := by
          intro hp0
          have hD20 : S.D2.eval (BinaryIRSProfile.domain i ^ 2) = 0 := (S.D2_eval_eq_zero_iff i).mpr ⟨hp0, hU0⟩
          have hD10 : S.D1.eval (BinaryIRSProfile.domain i) = 0 := (sqrtPoly_eval_eq_zero_iff S.D2 _).mpr hD20
          have h1 : 1 ≤ d2_l a := by
            dsimp [d2_l]; rw [hi, rootMultiplicity_map_eq]
            exact (le_rootMultiplicity_iff S.D1_ne_zero).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr hD10)
          omega
        have hp1_ne_ev : p1.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0 := by
          intro h0; apply hp_ne; rw [hp_fac, eval_mul, h0, mul_zero]
        dsimp [a1_l]; rw [hi, ← map_pow, rootMultiplicity_map_eq]
        exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hp1_ne_ev)
      have hk1_c0 : m1_l a = 1 → d2_l a = 0 → erem_l a = 0 → c_l a = 0 := by
        intro hm1 hd20 herem0
        have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
          dsimp [m1_l] at hm1; rw [hlin_rm] at hm1; split_ifs at hm1 with h
          rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
        have hi := Classical.choose_spec hdom
        set i := Classical.choose hdom
        have hk1U : D.k i = 1 ∧ S.isU0 i := by
          dsimp [m1_l] at hm1; rw [hlin_rm] at hm1; split_ifs at hm1 with h
          rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
          have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
          exact (Finset.mem_filter.mp hj).2
        have hp_ne : S.p.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0 := by
          intro hp0
          have hD20 := (S.D2_eval_eq_zero_iff i).mpr ⟨hp0, hk1U.2⟩
          have hD10 := (sqrtPoly_eval_eq_zero_iff S.D2 _).mpr hD20
          have h1 : 1 ≤ d2_l a := by
            dsimp [d2_l]; rw [hi, rootMultiplicity_map_eq]
            exact (le_rootMultiplicity_iff S.D1_ne_zero).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr hD10)
          omega
        have hM20_ev_ne : S.M20.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0 := by
          intro h0
          have h1 : 1 ≤ (S.M20.map ι).rootMultiplicity (a ^ 2) := by
            rw [hi, ← map_pow, rootMultiplicity_map_eq]
            exact (le_rootMultiplicity_iff hM20_ne).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr h0)
          have hb0 : baseM20 i = 0 := by dsimp [baseM20]; simp [hk1U.1, hk1U.2]
          dsimp [erem_l] at herem0; rw [dif_pos hdom, hb0, Nat.sub_zero] at herem0; omega
        -- Evaluate p * M20 = A1sh 2 * Bsh 0 + A1sh 0 * Bsh 2 at t_i = x_i^2!
        set x0 := BinaryIRSProfile.domain i
        set y0 := D.y i
        set t0 := x0 ^ 2
        have hA10 : (D.A1sh x0 y0 0).eval t0 = 0 := by
          have hd := (D.local_shifted_ords i 0).2.1
          rw [hk1U.1, Fin.val_zero, Nat.sub_zero, pow_one] at hd
          exact dvd_iff_isRoot.mp hd
        have hpM20_id : S.p * S.M20 = D.A1sh x0 y0 2 * D.Bsh y0 0 + D.A1sh x0 y0 0 * D.Bsh y0 2 := by
          have h := (S.shifted_minor_identities x0 y0).2.1.1
          unfold KerD45Syzygy.M20sh at h; rw [hM21, mul_zero, add_zero] at h; exact h
        have hA12_ne : (D.A1sh x0 y0 2).eval t0 ≠ 0 := by
          intro h0
          have hev := congrArg (Polynomial.eval t0) hpM20_id
          rw [eval_mul, eval_add, eval_mul, eval_mul, h0, zero_mul, hA10, zero_mul, add_zero] at hev
          exact mul_ne_zero hp_ne hM20_ev_ne hev
        have hg2_ne_ev : (D.gj 2).eval x0 ≠ 0 := by
          have hg2_sh : D.gj 2 = (D.A1sh x0 y0 2).comp (X ^ 2) + (X - C x0) * (D.Bsh y0 2).comp (X ^ 2) := by
            simp only [KerD45Data.gj, KerD45Data.A1sh, KerD45Data.Bsh, Fin.val_two, add_comp, mul_comp, C_comp,
              sub_eq_add_neg, CharTwo.neg_eq]
            have hz := CharTwo.add_self_eq_zero (C x0 * (D.Bj 2).comp (X ^ 2))
            linear_combination -hz
          rw [hg2_sh, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
            eval_comp, eval_pow, eval_X]
          exact hA12_ne
        dsimp [c_l]; rw [hi, rootMultiplicity_map_eq]
        exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hg2_ne_ev)
      have htri : 1 ≤ a1_l a ∨ 1 ≤ d2_l a →
          let m0 := n0_l a + e1_l a + e2_l a
          let vc0 :=
            if nu_l a = 1 ∧ ((n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0) ∨ e2_l a = 1) then min (c_l a) (L_l a + 3)
            else if m1_l a = 1 ∨ e1_l a = 1 then min (c_l a) 1
            else 0
          let t1 := 8 * a1_l a + 8 * d2_l a + 3 * m0 + 2 * m1_l a + vc0
          let t3 := 3 * nu_l a + rF_l a
          let t4 := 4 * d2_l a + 3 * m0 + 2 * m1_l a + c_l a
          t4 > t3 → t1 ≤ t3 := by
        intro _ m0 vc0 t1 t3 t4 hgt
        -- From hode_id: R_F * Ndom^3 + F1_raw = Q_raw * UP^4!
        have hF1_eq : F1_raw.map ι = Q_raw.map ι * (S.UP.map ι) ^ 4 + R_F.map ι * (Ndom.map ι) ^ 3 := by
          have hidE := congrArg (Polynomial.map ι) hode_id
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] at hidE
          have hadd := congrArg (· + R_F.map ι * (Ndom.map ι) ^ 3) hidE
          have hz := CharTwo.add_self_eq_zero (R_F.map ι * (Ndom.map ι) ^ 3)
          linear_combination hadd - hz
        have hQUP_ge : t4 ≤ (Q_raw.map ι * (S.UP.map ι) ^ 4).rootMultiplicity a := by
          have hUPE : S.UP.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr S.UP_ne_zero
          rw [rootMultiplicity_mul (mul_ne_zero hQ_E (pow_ne_zero 4 hUPE)), hQ_rm]
          have hD1_UP : 4 * d2_l a ≤ ((S.UP.map ι) ^ 4).rootMultiplicity a := by
            rcases S.D1_dvd_UP with ⟨w, hw⟩
            have hd : (S.D1.map ι) ^ 4 ∣ (S.UP.map ι) ^ 4 :=
              ⟨(w.map ι) ^ 4, by rw [hw, Polynomial.map_mul, mul_pow]⟩
            have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 4 hUPE) hd a
            have h4 : ((S.D1.map ι) ^ 4).rootMultiplicity a = 4 * d2_l a := by
              have hD1E := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero
              exact rootMultiplicity_pow_eq (S.D1.map ι) hD1E 4 a
            omega
          dsimp [t4, m0]; omega
        have hRFN_eq : (R_F.map ι * (Ndom.map ι) ^ 3).rootMultiplicity a = t3 := by
          have hNE : Ndom.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hNdom_ne
          rw [rootMultiplicity_mul (mul_ne_zero hRF_E (pow_ne_zero 3 hNE)),
            rootMultiplicity_pow_eq (Ndom.map ι) hNE 3 a]
          have hN_rm : (Ndom.map ι).rootMultiplicity a = nu_l a := by
            rw [hNdom_fac]
            simp only [Polynomial.map_mul]
            have h0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I0)
            have h1 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1U)
            have h2 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1noU)
            have h3 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2U)
            have h4 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2noU)
            rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4),
                rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3),
                rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h0 h1) h2),
                rootMultiplicity_mul (mul_ne_zero h0 h1)]
          rw [hN_rm]; dsimp [t3, rF_l]; ring
        -- Ultrametric equality: since v(Q*UP^4) ≥ t4 > t3 = v(R_F*Ndom^3), v(F1_raw) = t3!
        have hF1_le : (F1_raw.map ι).rootMultiplicity a ≤ t3 := by
          by_contra hlt
          have ht3_1 : t3 + 1 ≤ (F1_raw.map ι).rootMultiplicity a := by omega
          have hd1 : (X - C a) ^ (t3 + 1) ∣ F1_raw.map ι :=
            (pow_dvd_pow _ ht3_1).trans (pow_rootMultiplicity_dvd _ a)
          have hd2 : (X - C a) ^ (t3 + 1) ∣ Q_raw.map ι * (S.UP.map ι) ^ 4 :=
            (pow_dvd_pow _ (by omega : t3 + 1 ≤ (Q_raw.map ι * (S.UP.map ι) ^ 4).rootMultiplicity a)).trans
              (pow_rootMultiplicity_dvd _ a)
          have hd3 : (X - C a) ^ (t3 + 1) ∣ R_F.map ι * (Ndom.map ι) ^ 3 := by
            have heq : R_F.map ι * (Ndom.map ι) ^ 3 = F1_raw.map ι + Q_raw.map ι * (S.UP.map ι) ^ 4 := by
              rw [hF1_eq, add_comm (Q_raw.map ι * (S.UP.map ι) ^ 4), add_assoc, CharTwo.add_self_eq_zero, add_zero]
            rw [heq]; exact dvd_add hd1 hd2
          have hle := (le_rootMultiplicity_iff (mul_ne_zero hRF_E (pow_ne_zero 3 ((Polynomial.map_ne_zero_iff ι.injective).mpr hNdom_ne)))).mpr hd3
          omega
        -- Lower bound v(F1_raw) ≥ t1!
        have hF1_ge : t1 ≤ (F1_raw.map ι).rootMultiplicity a := by
          have hSmisE : Smis.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hSmis_ne
          have hS1UE : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          have hpE : (S.p.comp (X ^ 2)).map ι ≠ 0 :=
            (Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
          have hf1E : (D.f1.eval D.P).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr D.f1_eval_P_ne_zero
          have hF1_rm : (F1_raw.map ι).rootMultiplicity a =
              3 * m0 + 2 * m1_l a + 8 * a1_l a + 8 * d2_l a + ((D.f1.eval D.P).map ι).rootMultiplicity a := by
            dsimp [F1_raw]; simp only [Polynomial.map_mul, Polynomial.map_pow]
            rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hSmisE) (pow_ne_zero 2 hS1UE)) (pow_ne_zero 4 hpE)) hf1E),
              rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hSmisE) (pow_ne_zero 2 hS1UE)) (pow_ne_zero 4 hpE)),
              rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 hSmisE) (pow_ne_zero 2 hS1UE))]
            have h3 : ((Smis.map ι) ^ 3).rootMultiplicity a = 3 * m0 := by
              have hS0E : S0.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
              have hS1nE : S1noU.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
              have hS2nE : S2noU.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
              rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one,
                rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hSmisE hSmisE) hSmisE),
                rootMultiplicity_mul (mul_ne_zero hSmisE hSmisE)]
              have hsm : (Smis.map ι).rootMultiplicity a = m0 := by
                dsimp [Smis, m0, n0_l, e1_l, e2_l]; simp only [Polynomial.map_mul]
                rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS0E hS1nE) hS2nE),
                  rootMultiplicity_mul (mul_ne_zero hS0E hS1nE)]
              rw [hsm]; ring
            have h2 : ((S1U.map ι) ^ 2).rootMultiplicity a = 2 * m1_l a := by
              rw [sq, rootMultiplicity_mul (mul_ne_zero hS1UE hS1UE)]; dsimp [m1_l]; ring
            have h4 : (((S.p.comp (X ^ 2)).map ι) ^ 4).rootMultiplicity a = 8 * a1_l a + 8 * d2_l a := by
              have hp_comp : S.p.comp (X ^ 2) = S.D1 ^ 2 * p1.comp (X ^ 2) := by rw [hp_fac, mul_comp, S.D1_sq]
              have hd : ((S.p.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * (a1_l a + d2_l a) := by
                have hD1E := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero
                have hp1cE := (Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp hp1_ne)
                rw [hp_comp, Polynomial.map_mul, Polynomial.map_pow,
                  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hD1E) hp1cE),
                  rootMultiplicity_pow_eq (S.D1.map ι) hD1E 2 a,
                  rootMultiplicity_comp_X_sq_map_nonK p1 hp1_ne a]
                dsimp [a1_l, d2_l]; ring
              rw [rootMultiplicity_pow_eq ((S.p.comp (X ^ 2)).map ι) hpE 4 a, hd]; ring
            rw [h3, h2, h4]; ring
          -- Prove vc0 ≤ ((D.f1.eval D.P).map ι).rootMultiplicity a!
          have hvc0_le : vc0 ≤ ((D.f1.eval D.P).map ι).rootMultiplicity a := by
            dsimp [vc0]
            split_ifs with h1 h2
            · -- k ≥ 2 domain point: f1(X, P) = (g0 + y_i^4 g2) + (P + y_i)^4 g2!
              have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
                by_contra h
                have : nu_l a = 0 := by
                  dsimp [nu_l, n0_l, m1_l, e1_l, k2hit_l, e2_l, S0, S1U, S1noU, S2U, S2noU]
                  repeat rw [hlin_rm, if_neg (fun ⟨i, _, hi⟩ => h ⟨i, hi⟩)]
                omega
              have hi := Classical.choose_spec hdom
              set i := Classical.choose hdom
              have hk2 : 2 ≤ D.k i := by
                have hk0 : D.k i ≠ 0 := by
                  intro h0; have : n0_l a = 1 := by dsimp [n0_l, S0]; rw [hlin_rm, if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, hi⟩]
                  rcases h1.2 with h' | he2
                  · omega
                  · rcases hpt_cases with hp | hp | hp | hp | hp | hp <;> omega
                have hk1 : D.k i ≠ 1 := by
                  intro h1'
                  by_cases hU : S.isU0 i
                  · have : m1_l a = 1 := by dsimp [m1_l, S1U]; rw [hlin_rm, if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', hU⟩, hi⟩]
                    rcases h1.2 with h' | he2
                    · omega
                    · rcases hpt_cases with hp | hp | hp | hp | hp | hp <;> omega
                  · have : e1_l a = 1 := by dsimp [e1_l, S1noU]; rw [hlin_rm, if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', hU⟩, hi⟩]
                    rcases h1.2 with h' | he2
                    · omega
                    · rcases hpt_cases with hp | hp | hp | hp | hp | hp <;> omega
                omega
              have hL_eq : L_l a + 3 = 2 * D.k i - 1 := by
                dsimp [L_l]; rw [dif_pos hdom]
                change (if 3 ≤ D.k i then 2 * (D.k i - 2) else 0) + 3 = 2 * D.k i - 1
                split_ifs <;> omega
              have hc_eq : c_l a = (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) := by
                dsimp [c_l]; rw [hi, rootMultiplicity_map_eq]
              rw [hc_eq, hL_eq, hi, rootMultiplicity_map_eq]
              have hsplit : D.f1.eval D.P = (D.gj 0 + C (D.y i ^ 4) * D.gj 2) + (D.P + C (D.y i)) ^ 4 * D.gj 2 := by
                rw [hf1_eval_eq, char2_add_pow_four, ← map_pow]
                have hz := CharTwo.add_self_eq_zero (C (D.y i ^ 4) * D.gj 2)
                linear_combination -hz
              have hpart1 : (X - C (BinaryIRSProfile.domain i)) ^ (2 * D.k i - 1) ∣
                  D.gj 0 + C (D.y i ^ 4) * D.gj 2 := by
                have hgsh : D.gj 0 + C (D.y i ^ 4) * D.gj 2 =
                    (D.A1sh (BinaryIRSProfile.domain i) (D.y i) 0).comp (X ^ 2) +
                      (X - C (BinaryIRSProfile.domain i)) * (D.Bsh (D.y i) 0).comp (X ^ 2) := by
                  simp only [KerD45Data.gj, KerD45Data.A1sh, KerD45Data.Bsh, Fin.val_zero, hCj1, hBj1,
                    mul_zero, add_zero, add_comp, mul_comp, C_comp, sub_eq_add_neg, CharTwo.neg_eq]
                  have hz := CharTwo.add_self_eq_zero (C (BinaryIRSProfile.domain i) *
                    ((D.Bj 0).comp (X ^ 2) + C (D.y i ^ 4) * (D.Bj 2).comp (X ^ 2)))
                  linear_combination -hz
                rw [hgsh]
                have hloc := D.local_shifted_ords i 0
                apply dvd_add
                · exact (pow_dvd_pow _ (by omega : 2 * D.k i - 1 ≤ 2 * (D.k i - 0))).trans
                    ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.1)
                · exact (pow_dvd_pow _ (by omega : 2 * D.k i - 1 ≤ 1 + 2 * (D.k i - 1 - 0))).trans
                    (by rw [pow_add, pow_one]; exact mul_dvd_mul dvd_rfl ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.2))
              have hpart2 : (X - C (BinaryIRSProfile.domain i)) ^ (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) ∣
                  (D.P + C (D.y i)) ^ 4 * D.gj 2 :=
                dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd _ _) _
              refine (le_rootMultiplicity_iff D.f1_eval_P_ne_zero).mpr ?_
              rw [hsplit]
              exact dvd_add ((pow_dvd_pow _ (min_le_right _ _)).trans hpart1)
                ((pow_dvd_pow _ (min_le_left _ _)).trans hpart2)
            · -- k = 1 domain point: min c 1!
              have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
                rcases h2 with hm1 | he1
                · dsimp [m1_l] at hm1; rw [hlin_rm] at hm1; split_ifs at hm1 with h
                  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
                · dsimp [e1_l] at he1; rw [hlin_rm] at he1; split_ifs at he1 with h
                  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
              have hi := Classical.choose_spec hdom
              set i := Classical.choose hdom
              have hk1 : D.k i = 1 := by
                rcases h2 with hm1 | he1
                · dsimp [m1_l] at hm1; rw [hlin_rm] at hm1; split_ifs at hm1 with h
                  rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
                  have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
                  exact (Finset.mem_filter.mp hj).2.1
                · dsimp [e1_l] at he1; rw [hlin_rm] at he1; split_ifs at he1 with h
                  rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
                  have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
                  exact (Finset.mem_filter.mp hj).2.1
              have hc_eq : c_l a = (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) := by
                dsimp [c_l]; rw [hi, rootMultiplicity_map_eq]
              rw [hc_eq, hi, rootMultiplicity_map_eq]
              have hsplit : D.f1.eval D.P = (D.gj 0 + C (D.y i ^ 4) * D.gj 2) + (D.P + C (D.y i)) ^ 4 * D.gj 2 := by
                rw [hf1_eval_eq, char2_add_pow_four, ← map_pow]
                have hz := CharTwo.add_self_eq_zero (C (D.y i ^ 4) * D.gj 2)
                linear_combination -hz
              have hpart1 : (X - C (BinaryIRSProfile.domain i)) ^ 1 ∣ D.gj 0 + C (D.y i ^ 4) * D.gj 2 := by
                have hgsh : D.gj 0 + C (D.y i ^ 4) * D.gj 2 =
                    (D.A1sh (BinaryIRSProfile.domain i) (D.y i) 0).comp (X ^ 2) +
                      (X - C (BinaryIRSProfile.domain i)) * (D.Bsh (D.y i) 0).comp (X ^ 2) := by
                  simp only [KerD45Data.gj, KerD45Data.A1sh, KerD45Data.Bsh, Fin.val_zero, hCj1, hBj1,
                    mul_zero, add_zero, add_comp, mul_comp, C_comp, sub_eq_add_neg, CharTwo.neg_eq]
                  have hz := CharTwo.add_self_eq_zero (C (BinaryIRSProfile.domain i) *
                    ((D.Bj 0).comp (X ^ 2) + C (D.y i ^ 4) * (D.Bj 2).comp (X ^ 2)))
                  linear_combination -hz
                rw [hgsh]
                have hloc := D.local_shifted_ords i 0
                apply dvd_add
                · exact (pow_dvd_pow _ (by omega : 1 ≤ 2 * (D.k i - 0))).trans
                    ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.1)
                · rw [pow_one]; exact dvd_mul_right _ _
              have hpart2 : (X - C (BinaryIRSProfile.domain i)) ^ (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) ∣
                  (D.P + C (D.y i)) ^ 4 * D.gj 2 :=
                dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd _ _) _
              refine (le_rootMultiplicity_iff D.f1_eval_P_ne_zero).mpr ?_
              rw [hsplit]
              exact dvd_add ((pow_dvd_pow _ (min_le_right _ _)).trans hpart1)
                ((pow_dvd_pow _ (min_le_left _ _)).trans hpart2)
            · omega
          rw [hF1_rm]; dsimp [t1]; omega
        omega
      -- Call step0B_bound1 and step0B_bound2!
      have hb1 := step0B_bound1 (n0_l a) (m1_l a) (e1_l a) (e2_l a) (erem_l a) (d2_l a) (L_l a)
        (nu_l a) (a1_l a) (g_l a) (b_l a) (rF_l a) (c_l a) hL_ev
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        hd2_le (by rcases hpt_cases with h | h | h | h | h | h <;> omega) hb_le
        hpt_cases hS_bound htot hrF_k2hit hrF_k2mis hirr_a1 hk1_c0 hode1 htri
      have hb2 := step0B_bound2 (n0_l a) (m1_l a) (e1_l a) (e2_l a) (erem_l a) (d2_l a) (L_l a)
        (nu_l a) (a1_l a) (g_l a) (b_l a) (rF_l a) (c_l a) hL_ev
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        hd2_le (by rcases hpt_cases with h | h | h | h | h | h <;> omega) hb_le
        hpt_cases hS_bound htot hrF_k2hit hrF_k2mis hirr_a1 hk1_c0 hode1 htri
      -- Also prove local bound for row 211/218: 2 m1 + 3 k2hit - erem ≤ v_a(H1)!
      have hrow211 : 2 * (m1_l a : ℤ) + 3 * (k2hit_l a : ℤ) - (erem_l a : ℤ) ≤ ((S.H1.map ι).rootMultiplicity a : ℤ) := by
        have hH1_rm : (S.H1.map ι).rootMultiplicity a = m1_l a + 3 * k2hit_l a + rF_l a := by
          have hwE : S.H1.map ι = S1U.map ι * (S2U.map ι) ^ 3 * R_F.map ι := by
            rw [hRF_def]; dsimp [Shit]; simp only [Polynomial.map_mul, Polynomial.map_pow]
          have hS1E : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          have hS2E : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          rw [hwE, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)) hRF_E),
            rootMultiplicity_mul (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)),
            rootMultiplicity_pow_eq (S2U.map ι) hS2E 3 a]
        rw [hH1_rm]
        by_cases hm1 : m1_l a = 1
        · by_cases hd2 : d2_l a = 1
          · -- D1^5 ∣ H1 ⇒ v_a(H1) ≥ 5!
            have h5 : 5 ≤ (S.H1.map ι).rootMultiplicity a := by
              rcases S.D1_pow5_dvd_H1 with ⟨w, hw⟩
              have hd : (S.D1.map ι) ^ 5 ∣ S.H1.map ι := ⟨w.map ι, by rw [hw, Polynomial.map_mul, Polynomial.map_pow]⟩
              have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd ((Polynomial.map_ne_zero_iff ι.injective).mpr S.H1_ne_zero) hd a
              have hD1E := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero
              have hpow : ((S.D1.map ι) ^ 5).rootMultiplicity a = 5 * d2_l a :=
                rootMultiplicity_pow_eq (S.D1.map ι) hD1E 5 a
              omega
            have hk0 : k2hit_l a = 0 := by rcases hpt_cases with h | h | h | h | h | h <;> dsimp [nu_l] at h <;> omega
            rw [hH1_rm] at h5; omega
          · by_cases her : erem_l a = 0
            · have hc0 := hk1_c0 hm1 (by omega) her
              have hm0z : n0_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0 := by
                rcases hpt_cases with h | h | h | h | h | h <;> omega
              have hrF_pos : 1 ≤ rF_l a := by
                -- hode_raw: (rF_l a + 3 * (0 + 2 + 0)) % 4 ∈ {0, 1} ⇒ (rF_l a + 6) % 4 ∈ {0, 1} ⇒ rF_l a ≠ 0!
                rw [hm0z.1, hm0z.2.1, hm0z.2.2, hm1, hc0] at hode_raw
                dsimp [rF_l] at hode_raw ⊢; omega
              omega
            · omega
        · have hm0 : m1_l a = 0 := by rcases hpt_cases with h | h | h | h | h | h <;> omega
          omega
      have hext_simple : nu_l a = 0 → c_l a = 1 → (1 ≤ a1_l a ∨ 1 ≤ d2_l a) → 5 ≤ rF_l a := by
        intro hnu hc1 hp_pos
        have hp_rm2 : ((S.p.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * (a1_l a + d2_l a) := by
          have hp_comp : S.p.comp (X ^ 2) = S.D1 ^ 2 * p1.comp (X ^ 2) := by
            rw [hp_fac, mul_comp, S.D1_sq]
          have hD1E : S.D1.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero
          have hp1cE : (p1.comp (X ^ 2)).map ι ≠ 0 :=
            (Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp hp1_ne)
          rw [hp_comp, Polynomial.map_mul, Polynomial.map_pow,
            rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hD1E) hp1cE),
            rootMultiplicity_pow_eq (S.D1.map ι) hD1E 2 a,
            rootMultiplicity_comp_X_sq_map_nonK p1 hp1_ne a]
          dsimp [a1_l, d2_l]; ring
        have hp_dvd2 : (X - C a) ^ 2 ∣ (S.p.comp (X ^ 2)).map ι :=
          (pow_dvd_pow _ (by omega : 2 ≤ ((S.p.comp (X ^ 2)).map ι).rootMultiplicity a)).trans
            (pow_rootMultiplicity_dvd _ a)
        have hp_ev0 : (S.p.map ι).eval (a ^ 2) = 0 := by
          have hd1 : (X - C a) ^ 1 ∣ (S.p.comp (X ^ 2)).map ι :=
            (pow_dvd_pow (X - C a) (by omega : 1 ≤ 2)).trans hp_dvd2
          rw [pow_one] at hd1
          have hr : ((S.p.comp (X ^ 2)).map ι).eval a = 0 := dvd_iff_isRoot.mp hd1
          rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, eval_comp, eval_pow, eval_X] at hr
          exact hr
        have hg2E : (D.gj 2).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
        have hg2_dvd1 : X - C a ∣ (D.gj 2).map ι := by
          have h1 : (X - C a) ^ 1 ∣ (D.gj 2).map ι :=
            (pow_dvd_pow (X - C a) (by omega : 1 ≤ c_l a)).trans (pow_rootMultiplicity_dvd ((D.gj 2).map ι) a)
          rwa [pow_one] at h1
        have hg2_ev0 : ((D.gj 2).map ι).eval a = 0 := dvd_iff_isRoot.mp hg2_dvd1
        have hB2_ne : ((D.Bj 2).map ι).eval (a ^ 2) ≠ 0 := by
          intro hB0
          rcases hg2_dvd1 with ⟨q, hq⟩
          have hg2d : (D.gj 2).derivative = (D.Bj 2).comp (X ^ 2) := derivative_even_odd_char2 (D.Cj 2) (D.Bj 2)
          have hg2' : ((D.gj 2).map ι).derivative = ((D.Bj 2).map ι).comp (X ^ 2) := by
            rw [derivative_map, hg2d, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
          have hq' := congrArg Polynomial.derivative hq
          rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, hg2'] at hq'
          have hev := congrArg (Polynomial.eval a) hq'
          rw [eval_comp, eval_pow, eval_X, hB0, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
          rcases dvd_iff_isRoot.mpr hev.symm with ⟨w, hw⟩
          have hd2 : (X - C a) ^ 2 ∣ (D.gj 2).map ι := ⟨w, by rw [hq, hw]; ring⟩
          have hge2 : 2 ≤ c_l a := (le_rootMultiplicity_iff hg2E).mpr hd2
          omega
        have hC2_eq : ((D.Cj 2).map ι).eval (a ^ 2) = a * ((D.Bj 2).map ι).eval (a ^ 2) := by
          have hdef : (D.gj 2).map ι = ((D.Cj 2).map ι).comp (X ^ 2) + X * ((D.Bj 2).map ι).comp (X ^ 2) := by
            unfold KerD45Data.gj
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
          rw [hdef, eval_add, eval_mul, eval_X, eval_comp, eval_comp, eval_pow, eval_X] at hg2_ev0
          have hz := CharTwo.add_self_eq_zero (a * ((D.Bj 2).map ι).eval (a ^ 2))
          linear_combination hg2_ev0 - hz
        have hR_ev0 : (S.R.map ι).eval a = 0 := by
          have hsyzE := congrArg (fun f : Fld[X] => (f.map ι).eval (a ^ 2)) (S.hsyz 2)
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero,
            eval_add, eval_mul, eval_zero, hp_ev0, zero_mul, zero_add, hC2_eq] at hsyzE
          have hfac : ((S.b.map ι).eval (a ^ 2) + a * (S.c.map ι).eval (a ^ 2)) * ((D.Bj 2).map ι).eval (a ^ 2) = 0 := by
            linear_combination hsyzE
          have hR_eq : (S.R.map ι).eval a = (S.b.map ι).eval (a ^ 2) + a * (S.c.map ι).eval (a ^ 2) := by
            unfold KerD45Syzygy.R
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
              eval_add, eval_mul, eval_X, eval_comp, eval_pow]
          rw [hR_eq]
          exact (mul_eq_zero.mp hfac).resolve_right hB2_ne
        have hR_dvd1 : X - C a ∣ S.R.map ι := dvd_iff_isRoot.mpr hR_ev0
        have hH1_dvd5 : (X - C a) ^ 5 ∣ S.H1.map ι := by
          have hH1E_eq : S.H1.map ι = ((S.p.comp (X ^ 2)).map ι) ^ 4 * (D.gj 0).map ι + (S.R.map ι) ^ 4 * (D.gj 2).map ι := by
            rw [hH1_eq]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
          rw [hH1E_eq]
          apply dvd_add
          · have h8 : (X - C a) ^ 8 ∣ ((S.p.comp (X ^ 2)).map ι) ^ 4 := by
              rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; exact pow_dvd_pow_of_dvd hp_dvd2 4
            exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : 5 ≤ 8)).trans h8) _
          · rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one]
            exact mul_dvd_mul (pow_dvd_pow_of_dvd hR_dvd1 4) hg2_dvd1
        have hH1_ge5 : 5 ≤ (S.H1.map ι).rootMultiplicity a :=
          (le_rootMultiplicity_iff ((Polynomial.map_ne_zero_iff ι.injective).mpr S.H1_ne_zero)).mpr hH1_dvd5
        have hH1_rm : (S.H1.map ι).rootMultiplicity a = m1_l a + 3 * k2hit_l a + rF_l a := by
          have hwE : S.H1.map ι = S1U.map ι * (S2U.map ι) ^ 3 * R_F.map ι := by
            rw [hRF_def]; dsimp [Shit]; simp only [Polynomial.map_mul, Polynomial.map_pow]
          have hS1E : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          have hS2E : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)
          rw [hwE, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)) hRF_E),
            rootMultiplicity_mul (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)),
            rootMultiplicity_pow_eq (S2U.map ι) hS2E 3 a]
        dsimp [nu_l] at hnu
        omega
      have hb2_zm := step0B_bound2_zm6410 (n0_l a) (m1_l a) (e1_l a) (e2_l a) (erem_l a) (d2_l a) (L_l a)
        (nu_l a) (a1_l a) (g_l a) (b_l a) (rF_l a) (c_l a) hL_ev
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        (by rcases hpt_cases with h | h | h | h | h | h <;> omega)
        hd2_le (by rcases hpt_cases with h | h | h | h | h | h <;> omega) hb_le
        hpt_cases hS_bound htot hrF_k2hit hrF_k2mis hirr_a1 hk1_c0 (by simpa [rF_l] using hode_raw) htri hext_simple
      have hb2_zm1 : ((c_l a : ℤ) - (rF_l a : ℤ) + 3 * (s2e_l a : ℤ) + 4 * (s3e2_l a : ℤ)) ≤
          (n0_l a : ℤ) - (m1_l a : ℤ) + 4 * (e1_l a : ℤ) + 5 * (e2_l a : ℤ) + 3 * (erem_l a : ℤ) + 2 * (L_l a : ℤ) - (d2_l a : ℤ) := by
        have h1 := hb2_zm.1
        dsimp only [s2e_l, s3e2_l]
        split_ifs at h1 ⊢ <;> omega
      have hb2_zm2 : (if c_l a = 1 then (1 : ℕ) else 0) ≤
          s2e_l a + n0_l a + e1_l a + L_l a / 2 + erem_l a + d2_l a := by
        have h2 := hb2_zm.2.1
        dsimp only [s2e_l]
        split_ifs at h2 ⊢ <;> omega
      have hb2_zm3 : (if c_l a = 3 then (1 : ℕ) else 0) ≤
          s3ext_l a + s3e2_l a + n0_l a + e1_l a + L_l a / 2 + erem_l a + d2_l a := by
        have h3 := hb2_zm.2.2.1
        dsimp only [s3ext_l, s3e2_l]
        split_ifs at h3 ⊢ <;> omega
      have h10p : 10 * (a1_l a + d2_l a) ≤ 2 * g_l a + w_l a := by omega
      have hwev : w_l a % 2 = 0 := by omega
      have hs3ext_props : s3ext_l a = 1 →
          1 ≤ a1_l a + d2_l a ∧ 3 ≤ g_l a ∧ 2 * g_l a ≤ rF_l a + 3 ∧ 2 * g_l a + w_l a = 10 * (a1_l a + d2_l a) := by
        intro hs
        have hcond : nu_l a = 0 ∧ c_l a = 3 ∧ erem_l a = 0 := by
          by_contra hnc; dsimp only [s3ext_l] at hs; rw [if_neg hnc] at hs; omega
        rcases hcond with ⟨hnu0, hc3, her0⟩
        have hprops := hb2_zm.2.2.2 hnu0 hc3 her0
        have hzero_all : n0_l a = 0 ∧ m1_l a = 0 ∧ e1_l a = 0 ∧ e2_l a = 0 ∧ k2hit_l a = 0 ∧ L_l a = 0 := by
          have hnu_def : nu_l a = n0_l a + m1_l a + e1_l a + k2hit_l a + e2_l a := rfl
          rcases hpt_cases with h | h | h | h | h | h <;> omega
        have hM20z : (S.M20.map ι).rootMultiplicity (a ^ 2) = 0 := by omega
        refine ⟨hprops.1, hprops.2.1, hprops.2.2, ?_⟩
        omega
      exact ⟨hb1, hb2, hrow211, hb2_zm1, hb2_zm2, hb2_zm3, h10p, hwev, hs3ext_props⟩
    -- Sum hpt_all over a ∈ S_fin!
    have hsum_dom : ∀ (s : Finset Idx), ∑ a ∈ S_fin, ((linProd s).map ι).rootMultiplicity a = s.card := fun s => by
      have hsub : ((linProd s).map ι).roots.toFinset ⊆ S_fin := fun a ha => by
        have hne_s : (linProd s).map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne s)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_s] at ha
        have hrm : ((linProd s).map ι).rootMultiplicity a ≠ 0 := fun h0 => hne_s ((rootMultiplicity_eq_zero_iff.mp h0) ha)
        rw [hlin_rm] at hrm; split_ifs at hrm with h
        · rcases h with ⟨i, _, rfl⟩; exact hS_dom i
        · exact absurd rfl hrm
      rw [sum_rootMultiplicity_map_eq_natDegree _ (hlin_ne _) S_fin hsub, hlin_deg]
    have hsum_L : ∑ a ∈ S_fin, L_l a = 2 * D.n3 + 2 * D.nt := by
      have himg : Finset.univ.image (fun i : Idx => ι (BinaryIRSProfile.domain i)) ⊆ S_fin := fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact hS_dom i
      rw [← Finset.sum_subset himg (fun a _ hna => by
        dsimp [L_l]; rw [dif_neg]; intro ⟨i, hi⟩; apply hna; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)]
      rw [Finset.sum_image (fun i _ j _ h => BinaryIRSProfile.domain.injective (ι.injective h))]
      have hterm : ∀ i : Idx, L_l (ι (BinaryIRSProfile.domain i)) = (if 3 ≤ D.k i then 2 else 0) + 2 * (D.k i - 3) := fun i => by
        dsimp [L_l]; rw [dif_pos ⟨i, rfl⟩]
        have heq : Classical.choose (⟨i, rfl⟩ : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j)) = i :=
          BinaryIRSProfile.domain.injective (ι.injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j))).symm)
        rw [heq]; split_ifs <;> omega
      have hgen : ∀ S0 : Finset Idx,
          ∑ i ∈ S0, L_l (ι (BinaryIRSProfile.domain i)) =
            2 * (S0.filter fun i => 3 ≤ D.k i).card + 2 * ∑ i ∈ S0, (D.k i - 3) := by
        intro S0
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul]; ring
      unfold KerD45Data.n3 KerD45Data.nt; exact hgen Finset.univ
    have hsum_erem : ∑ a ∈ S_fin, erem_l a = erem_cnt := by
      have hle_pt : ∀ a ∈ S_fin,
          (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) ≤
          (S.M20.map ι).rootMultiplicity (a ^ 2) := fun a _ => by
        split_ifs with h
        · set i := Classical.choose h
          have hi : a = ι (BinaryIRSProfile.domain i) := Classical.choose_spec h
          have h1 : (S.M20.map ι).rootMultiplicity (a ^ 2) = S.M20.rootMultiplicity (BinaryIRSProfile.domain i ^ 2) := by
            rw [hi, ← map_pow, rootMultiplicity_map_eq]
          rw [h1]
          exact (le_rootMultiplicity_iff hM20_ne).mpr (hbaseM20_dvd i)
        · exact Nat.zero_le _
      have hadd : (∑ a ∈ S_fin, erem_l a) +
          (∑ a ∈ S_fin, if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) =
          ∑ a ∈ S_fin, (S.M20.map ι).rootMultiplicity (a ^ 2) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a ha
        have := hle_pt a ha; dsimp [erem_l]; omega
      have hbase_tot : (∑ a ∈ S_fin, if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) =
          D.n2 + 3 * D.n3 + 2 * D.nt + e1_cnt + e2_cnt := by
        have himg : Finset.univ.image (fun i : Idx => ι (BinaryIRSProfile.domain i)) ⊆ S_fin := fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact hS_dom i
        rw [← Finset.sum_subset himg (fun a _ hna => by
          rw [dif_neg]; intro ⟨i, hi⟩; apply hna; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)]
        rw [Finset.sum_image (fun i _ j _ h => BinaryIRSProfile.domain.injective (ι.injective h))]
        have hterm : ∀ i : Idx,
            (if h : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j) then baseM20 (Classical.choose h) else 0) =
            baseM20 i := fun i => by
          rw [dif_pos ⟨i, rfl⟩]
          have heq : Classical.choose (⟨i, rfl⟩ : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j)) = i :=
            BinaryIRSProfile.domain.injective (ι.injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j))).symm)
          rw [heq]
        simp_rw [hterm]; exact hbaseM20_sum
      rw [hbase_tot, sum_rootMultiplicity_sq_map_eq_natDegree S.M20 hM20_ne S_fin hS_M20] at hadd
      dsimp [erem_cnt]; omega
    have hsum_c : ∑ a ∈ S_fin, c_l a = (D.gj 2).natDegree :=
      sum_rootMultiplicity_map_eq_natDegree (D.gj 2) D.g2_ne_zero S_fin hS_g2
    have hsum_rF : ∑ a ∈ S_fin, rF_l a = R_F.natDegree :=
      sum_rootMultiplicity_map_eq_natDegree R_F hRF_ne S_fin hS_RF
    have hsum_H1 : ∑ a ∈ S_fin, (S.H1.map ι).rootMultiplicity a = S.H1.natDegree :=
      sum_rootMultiplicity_map_eq_natDegree S.H1 S.H1_ne_zero S_fin hS_H1
    have hsum_D1 : ∑ a ∈ S_fin, d2_l a = S.D1.natDegree :=
      sum_rootMultiplicity_map_eq_natDegree S.D1 S.D1_ne_zero S_fin hS_D1
    have hsum_g : ∑ a ∈ S_fin, g_l a = S_b.natDegree :=
      sum_rootMultiplicity_map_eq_natDegree S_b hSb_ne S_fin hS_Sb
    have hsum_p : ∑ a ∈ S_fin, (a1_l a + d2_l a) = S.p.natDegree := by
      have hp_sum2 := sum_rootMultiplicity_map_eq_natDegree (S.p.comp (X ^ 2))
        (mt (comp_X_sq_eq_zero_iff _).mp S.hp) S_fin hS_p
      rw [natDegree_comp_X_sq] at hp_sum2
      have hterm : ∀ a ∈ S_fin, ((S.p.comp (X ^ 2)).map ι).rootMultiplicity a = 2 * (a1_l a + d2_l a) := fun a _ => by
        have hp_comp : S.p.comp (X ^ 2) = S.D1 ^ 2 * p1.comp (X ^ 2) := by rw [hp_fac, mul_comp, S.D1_sq]
        have hD1E : S.D1.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr S.D1_ne_zero
        have hp1cE : (p1.comp (X ^ 2)).map ι ≠ 0 :=
          (Polynomial.map_ne_zero_iff ι.injective).mpr (mt (comp_X_sq_eq_zero_iff _).mp hp1_ne)
        rw [hp_comp, Polynomial.map_mul, Polynomial.map_pow,
          rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hD1E) hp1cE),
          rootMultiplicity_pow_eq (S.D1.map ι) hD1E 2 a,
          rootMultiplicity_comp_X_sq_map_nonK p1 hp1_ne a]
        dsimp [a1_l, d2_l]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hp_sum2
      omega
    have hsum_le_deg : ∀ (P : Fld[X]), P ≠ 0 → ∑ a ∈ S_fin, (P.map ι).rootMultiplicity a ≤ P.natDegree := fun P hP => by
      have h1 := sum_rootMultiplicity_map_eq_natDegree P hP (S_fin ∪ (P.map ι).roots.toFinset) Finset.subset_union_right
      exact (Finset.sum_le_sum_of_subset Finset.subset_union_left).trans h1.le
    have hsum_s2e : ∑ a ∈ S_fin, s2e_l a = s2e_cnt := by
      have hcongr : ∑ a ∈ S_fin, s2e_l a = ∑ a ∈ S_fin, if s2e_pred a then (1 : ℕ) else 0 := rfl
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_s3ext : ∑ a ∈ S_fin, s3ext_l a = s3ext_cnt := by
      have hcongr : ∑ a ∈ S_fin, s3ext_l a = ∑ a ∈ S_fin, if s3ext_pred a then (1 : ℕ) else 0 := rfl
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_s3e2 : ∑ a ∈ S_fin, s3e2_l a = s3e2_cnt := by
      have hcongr : ∑ a ∈ S_fin, s3e2_l a = ∑ a ∈ S_fin, if s3e2_pred a then (1 : ℕ) else 0 := rfl
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_L_div2 : ∑ a ∈ S_fin, L_l a / 2 = D.n3 + D.nt := by
      have h2 : 2 * ∑ a ∈ S_fin, L_l a / 2 = ∑ a ∈ S_fin, L_l a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        have hL_ev : L_l a % 2 = 0 := by dsimp [L_l]; split_ifs <;> omega
        omega
      omega
    have hsum_c1 : (∑ a ∈ S_fin, if c_l a = 1 then (1 : ℕ) else 0) = (S_fin.filter fun a => c_l a = 1).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_c3 : (∑ a ∈ S_fin, if c_l a = 3 then (1 : ℕ) else 0) = (S_fin.filter fun a => c_l a = 3).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsimple_le :
        (((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 1).card ≤
          (S_fin.filter fun a => c_l a = 1).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨hS_g2 ha.1, ha.2⟩
    have htriple_le :
        (((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 3).card ≤
          (S_fin.filter fun a => c_l a = 3).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨hS_g2 ha.1, ha.2⟩
    have h1 := Finset.sum_le_sum fun a ha => (hpt_all a ha).1
    have h2 := Finset.sum_le_sum fun a ha => (hpt_all a ha).2.1
    have h3 := Finset.sum_le_sum fun a ha => (hpt_all a ha).2.2.1
    have h4 := Finset.sum_le_sum fun a ha => (hpt_all a ha).2.2.2.1
    have h5 := Finset.sum_le_sum fun a ha => (hpt_all a ha).2.2.2.2.1
    have h6 := Finset.sum_le_sum fun a ha => (hpt_all a ha).2.2.2.2.2.1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at h1 h2 h3 h4
    simp only [Finset.sum_add_distrib] at h5 h6
    rw [hsum_c, hsum_rF, hsum_dom I0, hsum_dom I1noU, hsum_dom I2noU, hsum_erem, hsum_L] at h1 h2
    rw [hsum_c, hsum_rF, hsum_s2e, hsum_s3e2, hsum_dom I0, hsum_dom I1U, hsum_dom I1noU, hsum_dom I2noU, hsum_erem, hsum_L, hsum_D1] at h4
    rw [hsum_c1, hsum_s2e, hsum_dom I0, hsum_dom I1noU, hsum_L_div2, hsum_erem, hsum_D1, hI0_card] at h5
    rw [hsum_c3, hsum_s3ext, hsum_s3e2, hsum_dom I0, hsum_dom I1noU, hsum_L_div2, hsum_erem, hsum_D1, hI0_card] at h6
    rw [hsum_dom I1U, hsum_dom I2U, hsum_erem, hsum_H1] at h3
    change _ ≤ _ at h1 h2 h3 h4
    rw [hI0_card] at h1 h2 h4
    have h5' : (((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 1).card ≤
        s2e_cnt + D.n0 + e1_cnt + D.n3 + D.nt + erem_cnt + S.D1.natDegree := by
      change (S_fin.filter fun a => c_l a = 1).card ≤
        s2e_cnt + D.n0 + e1_cnt + (D.n3 + D.nt) + erem_cnt + S.D1.natDegree at h5
      omega
    have h6' : (((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 3).card ≤
        s3ext_cnt + s3e2_cnt + D.n0 + e1_cnt + D.n3 + D.nt + erem_cnt + S.D1.natDegree := by
      change (S_fin.filter fun a => c_l a = 3).card ≤
        s3ext_cnt + s3e2_cnt + D.n0 + e1_cnt + (D.n3 + D.nt) + erem_cnt + S.D1.natDegree at h6
      omega
    have hs3_p : s3ext_cnt ≤ S.p.natDegree := by
      have hle : ∑ a ∈ S_fin, s3ext_l a ≤ ∑ a ∈ S_fin, (a1_l a + d2_l a) := by
        apply Finset.sum_le_sum; intro a ha
        by_cases hs : s3ext_l a = 1
        · have hp := (hpt_all a ha).2.2.2.2.2.2.2.2 hs; omega
        · have h0 : s3ext_l a = 0 := by dsimp [s3ext_l] at hs ⊢; split_ifs at hs ⊢ <;> omega
          omega
      rw [hsum_s3ext, hsum_p] at hle; exact hle
    -- 3-Disjunct Ndom-Linearized W_b Elimination!
    have hGbRF_deg : (D.gj 2).natDegree + Smis.natDegree + R_F.natDegree = 2 * S_b.natDegree + H_b.natDegree := by
      have hdeg := congrArg Polynomial.natDegree hGbRF_eq
      rw [natDegree_mul hGb_ne hRF_ne, natDegree_mul D.g2_ne_zero hSmis_ne,
        natDegree_mul (pow_ne_zero 2 hSb_ne) hHb_ne, natDegree_pow] at hdeg
      exact hdeg
    have hwb_elim :
        (6 * (S.p.natDegree : ℤ) - 2 * (S.D1.natDegree : ℤ) ≤
            2 * (((D.gj 2).natDegree : ℤ) + (D.n0 : ℤ) + (e1_cnt : ℤ) + (e2_cnt : ℤ) +
              ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)))) ∨
         (34 * (s3ext_cnt : ℤ) ≤
            4 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)) +
            2 * ((D.gj 2).natDegree : ℤ) + 2 * ((D.n0 : ℤ) + (e1_cnt : ℤ) + (e2_cnt : ℤ))) ∨
         (16 * (s3ext_cnt : ℤ) ≤
            2 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)) +
            2 * (S.p.natDegree : ℤ)) := by
      -- Linearized Ndom tower up to 2^3 = 8!
      obtain ⟨P1, P2, P3, L1, L2, L3, d1, d2, d3,
        hN1, hP1deg, hL1d, hN2, hP2deg, hL2d, hN3, hP3deg, hL3d⟩ := Ndom_decomp_pow8
      by_cases hHbd0 : H_b.derivative = 0
      · -- Case 0: H_b' = 0 ⇒ w_l a = 0 everywhere ⇒ 10*deg(p) ≤ 2*deg(S_b)!
        left
        have hpt0 : ∀ a ∈ S_fin, 10 * (a1_l a + d2_l a) ≤ 2 * g_l a := fun a ha => by
          have hw0 : w_l a = 0 := by
            have hW_eq : W_b = C c0 * H_b := by dsimp [W_b]; rw [hHbd0, mul_zero, add_zero]
            have hle1 : w_l a ≤ 1 := by
              dsimp [w_l]; rw [hW_eq, Polynomial.map_mul, Polynomial.map_C]
              have hCne : (C (ι c0) : E[X]) ≠ 0 := C_ne_zero.mpr hc0E
              have hHbE : H_b.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hHb_ne
              rw [rootMultiplicity_mul (mul_ne_zero hCne hHbE),
                rootMultiplicity_eq_zero_iff.mpr (fun hr => (hc0E (by simpa [IsRoot] using hr)).elim), zero_add]
              exact rootMultiplicity_map_le_one_of_squarefree hHb_sf a
            have hev := (hpt_all a ha).2.2.2.2.2.2.2.1
            omega
          have h10 := (hpt_all a ha).2.2.2.2.2.2.1
          omega
        have hsum0 := Finset.sum_le_sum hpt0
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_p, hsum_g] at hsum0
        omega
      · -- H_b' ≠ 0: both H_b' and W_b have derivative 0, hence are squares!
        have hWbd0 : W_b.derivative = 0 := by
          dsimp [W_b]
          rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_mul, hd1, char2_derivative_derivative, mul_zero, add_zero]
          exact CharTwo.add_self_eq_zero _
        obtain ⟨A1, hA1_sq⟩ := exists_sq_of_derivative_eq_zero H_b.derivative (char2_derivative_derivative H_b)
        obtain ⟨B1, hB1_sq⟩ := exists_sq_of_derivative_eq_zero W_b hWbd0
        have hA1_ne : A1 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hA1_sq; exact hHbd0 hA1_sq.symm
        have hB1_ne : B1 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hB1_sq; exact hHb_op_ne hB1_sq.symm
        let Z1 : Fld[X] := A1.derivative * B1 + A1 * B1.derivative
        by_cases hZ1 : Z1 ≠ 0
        · -- Case 1: Z1 ≠ 0 ⇒ Disj 1!
          left
          have hZ1_deg : 2 * Z1.natDegree ≤ 2 * H_b.natDegree := by
            simpa [Z1] using wronskian_deg_le (k := 1) le_rfl hA1_sq.symm hB1_sq.symm hA1_ne hN1 hP1deg hL1d
          have hpt1 : ∀ a ∈ S_fin, 6 * (a1_l a + d2_l a) ≤ 2 * g_l a + 2 * (Z1.map ι).rootMultiplicity a := fun a ha => by
            have hw_eq : w_l a = 2 * (B1.map ι).rootMultiplicity a := by
              dsimp [w_l]; rw [← hB1_sq, Polynomial.map_pow]
              exact rootMultiplicity_pow_eq (B1.map ι) ((Polynomial.map_ne_zero_iff ι.injective).mpr hB1_ne) 2 a
            have hz_ge : (B1.map ι).rootMultiplicity a - 1 ≤ (Z1.map ι).rootMultiplicity a :=
              wronskian_rootMultiplicity_ge hZ1 a
            have h10 := (hpt_all a ha).2.2.2.2.2.2.1
            clear * - hw_eq hz_ge h10; omega
          have hsum1 := Finset.sum_le_sum hpt1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_p, hsum_g] at hsum1
          have hZ1s := hsum_le_deg Z1 hZ1
          omega
        · push_neg at hZ1
          obtain ⟨A2, B2, hA2_sq, hB2_sq⟩ := wronskian_zero_lifts (k := 1) le_rfl hc0 hHb_sf hA1_sq.symm hB1_sq.symm hA1_ne hZ1
          have hA2_4 : H_b.derivative = A2 ^ (2 ^ 2) := by rw [← hA1_sq, ← hA2_sq]; ring
          have hB2_4 : W_b = B2 ^ (2 ^ 2) := by rw [← hB1_sq, ← hB2_sq]; ring
          have hA2_ne : A2 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hA2_4; exact hHbd0 hA2_4
          have hB2_ne : B2 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hB2_4; exact hHb_op_ne hB2_4
          let Z2 : Fld[X] := A2.derivative * B2 + A2 * B2.derivative
          by_cases hZ2 : Z2 ≠ 0
          · -- Case 2: Z2 ≠ 0 ⇒ Disj 1!
            left
            have hZ2_deg : 4 * Z2.natDegree ≤ 2 * H_b.natDegree := by
              simpa [Z2] using wronskian_deg_le (k := 2) (by omega) hA2_4 hB2_4 hA2_ne hN2 hP2deg hL2d
            have hpt2 : ∀ a ∈ S_fin, 6 * (a1_l a + d2_l a) ≤ 2 * g_l a + 4 * (Z2.map ι).rootMultiplicity a := fun a ha => by
              have hw_eq : w_l a = 4 * (B2.map ι).rootMultiplicity a := by
                dsimp [w_l]; rw [hB2_4, Polynomial.map_pow]
                exact rootMultiplicity_pow_eq (B2.map ι) ((Polynomial.map_ne_zero_iff ι.injective).mpr hB2_ne) 4 a
              have hz_ge : (B2.map ι).rootMultiplicity a - 1 ≤ (Z2.map ι).rootMultiplicity a :=
                wronskian_rootMultiplicity_ge hZ2 a
              have h10 := (hpt_all a ha).2.2.2.2.2.2.1
              clear * - hw_eq hz_ge h10; omega
            have hsum2 := Finset.sum_le_sum hpt2
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_p, hsum_g] at hsum2
            have hZ2s := hsum_le_deg Z2 hZ2
            omega
          · push_neg at hZ2
            obtain ⟨A3, B3, hA3_sq, hB3_sq⟩ := wronskian_zero_lifts (k := 2) (by omega) hc0 hHb_sf hA2_4 hB2_4 hA2_ne hZ2
            have hA3_8 : H_b.derivative = A3 ^ (2 ^ 3) := by rw [hA2_4, ← hA3_sq]; ring
            have hB3_8 : W_b = B3 ^ (2 ^ 3) := by rw [hB2_4, ← hB3_sq]; ring
            have hA3_ne : A3 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hA3_8; exact hHbd0 hA3_8
            have hB3_ne : B3 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hB3_8; exact hHb_op_ne hB3_8
            let Z3 : Fld[X] := A3.derivative * B3 + A3 * B3.derivative
            by_cases hZ3 : Z3 ≠ 0
            · -- Case 3: Z3 ≠ 0 ⇒ Disj 2!
              right; left
              have hZ3_deg : 8 * Z3.natDegree ≤ 2 * H_b.natDegree := by
                simpa [Z3] using wronskian_deg_le (k := 3) (by omega) hA3_8 hB3_8 hA3_ne hN3 hP3deg hL3d
              have hpt3 : ∀ a ∈ S_fin,
                  34 * s3ext_l a ≤ 2 * rF_l a + 4 * g_l a + 8 * (Z3.map ι).rootMultiplicity a := fun a ha => by
                by_cases hs : s3ext_l a = 1
                · have hw_eq : w_l a = 8 * (B3.map ι).rootMultiplicity a := by
                    dsimp [w_l]; rw [hB3_8, Polynomial.map_pow]
                    exact rootMultiplicity_pow_eq (B3.map ι) ((Polynomial.map_ne_zero_iff ι.injective).mpr hB3_ne) 8 a
                  have hz_ge : (B3.map ι).rootMultiplicity a - 1 ≤ (Z3.map ι).rootMultiplicity a :=
                    wronskian_rootMultiplicity_ge hZ3 a
                  have ⟨hm1, hg3, hrf, hwr⟩ := (hpt_all a ha).2.2.2.2.2.2.2.2 hs
                  clear * - hs hw_eq hz_ge hm1 hg3 hrf hwr
                  rcases (show g_l a = 3 ∨ g_l a = 4 ∨ 5 ≤ g_l a by omega) with h | h | h <;> omega
                · have h0 : s3ext_l a = 0 := by dsimp [s3ext_l] at hs ⊢; split_ifs at hs ⊢ <;> omega
                  omega
              have hsum3 := Finset.sum_le_sum hpt3
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum, hsum_s3ext, hsum_rF, hsum_g] at hsum3
              have hZ3s := hsum_le_deg Z3 hZ3
              omega
            · -- Case 4: Z3 = 0 ⇒ W_b = B4^16 ⇒ Disj 3!
              push_neg at hZ3
              right; right
              obtain ⟨_, B4, _, hB4_sq⟩ := wronskian_zero_lifts (k := 3) (by omega) hc0 hHb_sf hA3_8 hB3_8 hA3_ne hZ3
              have hB4_16 : W_b = B4 ^ 16 := by rw [hB3_8, ← hB4_sq]; ring
              have hB4_ne : B4 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hB4_16; exact hHb_op_ne hB4_16
              have hpt4 : ∀ a ∈ S_fin, 8 * s3ext_l a ≤ rF_l a + (a1_l a + d2_l a) := fun a ha => by
                by_cases hs : s3ext_l a = 1
                · have hw_eq : w_l a = 16 * (B4.map ι).rootMultiplicity a := by
                    dsimp [w_l]; rw [hB4_16, Polynomial.map_pow]
                    exact rootMultiplicity_pow_eq (B4.map ι) ((Polynomial.map_ne_zero_iff ι.injective).mpr hB4_ne) 16 a
                  have ⟨hm1, hg3, hrf, hwr⟩ := (hpt_all a ha).2.2.2.2.2.2.2.2 hs
                  clear * - hs hw_eq hm1 hg3 hrf hwr
                  rcases (show g_l a = 3 ∨ g_l a = 4 ∨ 5 ≤ g_l a by omega) with h | h | h <;> omega
                · have h0 : s3ext_l a = 0 := by dsimp [s3ext_l] at hs ⊢; split_ifs at hs ⊢ <;> omega
                  omega
              have hsum4 := Finset.sum_le_sum hpt4
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_s3ext, hsum_rF, hsum_p] at hsum4
              omega
    refine ⟨by omega, by omega, by omega, by omega, h5', h6', hs3_p, hwb_elim⟩
  -- Step 6: Master `ODE_fail` bound (proves row 214/222 when `zRaw c0 c1 R_F Q_raw ≠ 0`)!
  have hODE_fail_bound : zRaw c0 c1 R_F Q_raw ≠ 0 →
      8 * S.p.natDegree + 3 * D.n2 + 3 * D.n3 ≤
        2 * D.n0 + D.n1 + 4 * e2_cnt + 2 * (D.gj 2).natDegree + S.H1.natDegree := by
    intro hzne
    obtain ⟨Z_ode, hZ_eq⟩ := pow5_mul_sq_dvd_zRaw c0 c1 R_F Smis S1U (D.gj 2)
    have hZ_ne : Z_ode ≠ 0 := by intro h0; rw [h0, mul_zero] at hZ_eq; exact hzne hZ_eq
    have hZ_deg := natDegree_zOde_pow5_le hSmis_ne (hlin_ne _) D.g2_ne_zero hZ_ne hZ_eq
    rw [hSmis_deg, hlin_deg] at hZ_deg
    -- Lower bound Z_ode.natDegree ≥ 4 * (2 * S.p.natDegree) - D.n0 via rootMultiplicity_zOde_ge + δ^4 shift!
    let S_finZ : Finset E := S_fin ∪ (Z_ode.map ι).roots.toFinset
    have hZ_sub : (Z_ode.map ι).roots.toFinset ⊆ S_finZ := Finset.subset_union_right
    have hp_sub : ((S.p.comp (X ^ 2)).map ι).roots.toFinset ⊆ S_finZ :=
      hS_p.trans Finset.subset_union_left
    have hS0_sub : (S0.map ι).roots.toFinset ⊆ S_finZ := by
      have hS0_fin : (S0.map ι).roots.toFinset ⊆ S_fin := fun a ha => by
        have hne0 : S0.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I0)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0] at ha
        have hrm : (S0.map ι).rootMultiplicity a ≠ 0 := fun h0 => hne0 ((rootMultiplicity_eq_zero_iff.mp h0) ha)
        rw [hlin_rm] at hrm; split_ifs at hrm with h
        · rcases h with ⟨i, _, rfl⟩; exact hS_dom i
        · exact absurd rfl hrm
      exact hS0_fin.trans Finset.subset_union_left
    have hNdom_E : Ndom.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hNdom_ne
    have hd1E : (Ndom.map ι).derivative = C (ι c0) := by rw [derivative_map, hd1, Polynomial.map_C]
    have hd2E : hasse 2 (Ndom.map ι) = C (ι c1) := by
      rw [hasse_map_eq, hd2, Polynomial.map_C]
    have hdivE : zRaw (ι c0) (ι c1) (R_F.map ι) ((Smis.map ι) ^ 3 * (S1U.map ι) ^ 2 * (D.gj 2).map ι) =
        (Smis.map ι) ^ 5 * (S1U.map ι) ^ 2 * Z_ode.map ι := by
      rw [show (Smis.map ι) ^ 3 * (S1U.map ι) ^ 2 * (D.gj 2).map ι = (Smis ^ 3 * S1U ^ 2 * D.gj 2).map ι by
        simp only [Polynomial.map_mul, Polynomial.map_pow]]
      rw [zRaw_map, hZ_eq]
      simp only [Polynomial.map_mul, Polynomial.map_pow]
    have hptZ : ∀ a ∈ S_finZ,
        4 * ((S.p.comp (X ^ 2)).map ι).rootMultiplicity a ≤
          (Z_ode.map ι).rootMultiplicity a + (S0.map ι).rootMultiplicity a := by
      intro a _
      by_cases hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i)
      · rcases hdom with ⟨i, rfl⟩
        set x0 := BinaryIRSProfile.domain i
        set δ : Fld := D.P.eval x0 + D.y i
        -- Shifted identity: R_F * Ndom^3 + p(X^2)^4 * (Smis^3 * S1U^2 * E_i) = (Smis^3 * S1U^2 * g2) * (UP + C δ * p(X^2))^4!
        let E_i : Fld[X] := D.f1.eval D.P + C (δ ^ 4) * D.gj 2
        let Q0_i : Fld[X] := S.UP + C δ * S.p.comp (X ^ 2)
        have hode_i : R_F * Ndom ^ 3 + S.p.comp (X ^ 2) ^ 4 * (Smis ^ 3 * S1U ^ 2 * E_i) =
            (Smis ^ 3 * S1U ^ 2 * D.gj 2) * Q0_i ^ 4 := by
          have hQ04 : Q0_i ^ 4 = S.UP ^ 4 + C (δ ^ 4) * S.p.comp (X ^ 2) ^ 4 := by
            dsimp [Q0_i]; rw [char2_add_pow_four, mul_pow, ← map_pow]
          rw [hQ04]; dsimp [E_i, F1_raw, Q_raw] at hode_id ⊢
          linear_combination hode_id
        have hode_iE : R_F.map ι * (Ndom.map ι) ^ 3 +
            ((S.p.comp (X ^ 2)).map ι) ^ 4 * ((Smis.map ι) ^ 3 * (S1U.map ι) ^ 2 * E_i.map ι) =
            ((Smis.map ι) ^ 3 * (S1U.map ι) ^ 2 * (D.gj 2).map ι) * (Q0_i.map ι) ^ 4 := by
          have h := congrArg (Polynomial.map ι) hode_i
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] at h
          exact h
        have hrm := (rootMultiplicity_zOde_ge
          ((Polynomial.map_ne_zero_iff ι.injective).mpr hSmis_ne)
          ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _))
          ((Polynomial.map_ne_zero_iff ι.injective).mpr hZ_ne)
          hNdom_E hd1E hd2E hdivE hode_iE (ι x0)).2
          (by rw [rootMultiplicity_map_eq]; exact hNmult1 i)
        -- Evaluate E_i order at x0: E_i = (g0 + y_i^4 g2) + (P + y_i + δ)^4 * g2!
        have hEi_eq : E_i = (D.gj 0 + C (D.y i ^ 4) * D.gj 2) + (D.P + C (D.y i) + C δ) ^ 4 * D.gj 2 := by
          dsimp [E_i]; rw [hf1_eval_eq, char2_add_pow_four, char2_add_pow_four, ← map_pow, ← map_pow]
          have hz := CharTwo.add_self_eq_zero (C (D.y i ^ 4) * D.gj 2)
          linear_combination -hz
        have hEi_dvd : (X - C x0) ^ min (2 * D.k i - 1) (4 + (D.gj 2).rootMultiplicity x0) ∣ E_i := by
          rw [hEi_eq]
          have h1 : (X - C x0) ^ (2 * D.k i - 1) ∣ D.gj 0 + C (D.y i ^ 4) * D.gj 2 := by
            by_cases hk0 : D.k i = 0
            · simp [hk0]
            · have hgsh : D.gj 0 + C (D.y i ^ 4) * D.gj 2 =
                  (D.A1sh x0 (D.y i) 0).comp (X ^ 2) + (X - C x0) * (D.Bsh (D.y i) 0).comp (X ^ 2) := by
                simp only [KerD45Data.gj, KerD45Data.A1sh, KerD45Data.Bsh, Fin.val_zero, hCj1, hBj1,
                  mul_zero, add_zero, add_comp, mul_comp, C_comp, sub_eq_add_neg, CharTwo.neg_eq]
                have hz := CharTwo.add_self_eq_zero (C x0 * ((D.Bj 0).comp (X ^ 2) + C (D.y i ^ 4) * (D.Bj 2).comp (X ^ 2)))
                linear_combination -hz
              rw [hgsh]; have hloc := D.local_shifted_ords i 0
              apply dvd_add
              · exact (pow_dvd_pow _ (by omega : 2 * D.k i - 1 ≤ 2 * (D.k i - 0))).trans
                  ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.1)
              · exact (pow_dvd_pow _ (by omega : 2 * D.k i - 1 ≤ 1 + 2 * (D.k i - 1 - 0))).trans
                  (by rw [pow_add, pow_one]; exact mul_dvd_mul dvd_rfl ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.2))
          have h2 : (X - C x0) ^ (4 + (D.gj 2).rootMultiplicity x0) ∣ (D.P + C (D.y i) + C δ) ^ 4 * D.gj 2 := by
            have hlin : X - C x0 ∣ D.P + C (D.y i) + C δ := by
              rw [dvd_iff_isRoot, IsRoot, eval_add, eval_add, eval_C, eval_C]
              dsimp [δ]; exact CharTwo.add_self_eq_zero _
            rw [pow_add]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hlin 4) (pow_rootMultiplicity_dvd _ x0)
          exact dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans h1) ((pow_dvd_pow _ (min_le_right _ _)).trans h2)
        have hEi_ne : E_i ≠ 0 := by
          intro h0
          -- If E_i = 0, then R_F * Ndom^3 = Q_raw * Q0_i^4, hence zRaw R_F Q_raw = 0, contradiction!
          rw [h0, mul_zero, mul_zero, add_zero] at hode_i
          have hz0 := zRaw_ode_fail_identity (E := Fld) hd1 hd2
            (show R_F * Ndom ^ 3 + 1 ^ 4 * (0 : Fld[X]) = Q_raw * Q0_i ^ 4 by simpa [Q_raw] using hode_i)
          have hzr0 : zRaw c0 c1 (0 : Fld[X]) (Q_raw * Ndom ^ 3) = 0 := by
            unfold zRaw; simp [hasse]
          rw [hzr0, mul_zero] at hz0
          exact hzne ((mul_eq_zero.mp hz0).resolve_left (pow_ne_zero 9 hNdom_ne))
        have hEi_rm : min (2 * D.k i - 1) (4 + (D.gj 2).rootMultiplicity x0) ≤ (E_i.map ι).rootMultiplicity (ι x0) := by
          rw [rootMultiplicity_map_eq]; exact (le_rootMultiplicity_iff hEi_ne).mpr hEi_dvd
        have hg2_rm : ((D.gj 2).map ι).rootMultiplicity (ι x0) = (D.gj 2).rootMultiplicity x0 :=
          rootMultiplicity_map_eq _ _
        have hSmis_rm : (Smis.map ι).rootMultiplicity (ι x0) =
            (if D.k i = 0 then 1 else 0) + (if D.k i = 1 ∧ ¬ S.isU0 i then 1 else 0) +
            (if 2 ≤ D.k i ∧ ¬ S.isU0 i then 1 else 0) := by
          dsimp [Smis]; simp only [Polynomial.map_mul]
          rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _))
            ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _))) ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _))),
            rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _))
              ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _)))]
          have hmem : ∀ s : Finset Idx, ((linProd s).map ι).rootMultiplicity (ι x0) = if i ∈ s then 1 else 0 := fun s => by
            rw [hlin_rm]
            by_cases h2 : i ∈ s
            · rw [if_pos ⟨i, h2, rfl⟩, if_pos h2]
            · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this; exact h2 hj
          rw [hmem, hmem, hmem]; simp [I0, I1noU, I2noU]
        have hS1U_rm : (S1U.map ι).rootMultiplicity (ι x0) = if D.k i = 1 ∧ S.isU0 i then 1 else 0 := by
          rw [hlin_rm]
          by_cases h2 : D.k i = 1 ∧ S.isU0 i
          · rw [if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩, if_pos h2]
          · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
            exact h2 (Finset.mem_filter.mp hj).2
        have hS0_rm : (S0.map ι).rootMultiplicity (ι x0) = if D.k i = 0 then 1 else 0 := by
          rw [hlin_rm]
          by_cases h2 : D.k i = 0
          · rw [if_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩, if_pos h2]
          · rw [if_neg h2, if_neg]; rintro ⟨j, hj, heq⟩; have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
            exact h2 (Finset.mem_filter.mp hj).2
        rw [hSmis_rm, hS1U_rm, hg2_rm] at hrm
        rw [hS0_rm]
        by_cases hk0 : D.k i = 0
        · simp [hk0] at hrm ⊢; omega
        · by_cases hk1 : D.k i = 1
          · by_cases hU : S.isU0 i
            · simp [hk1, hU] at hrm hEi_rm ⊢; omega
            · simp [hk1, hU] at hrm hEi_rm ⊢; omega
          · by_cases hU : S.isU0 i
            · by_cases hs0 : (D.gj 2).rootMultiplicity x0 = 0
              · -- g2(x0) ≠ 0 ⇒ D1(x0) ≠ 0 ⇒ D2(x0^2) ≠ 0 ⇒ (since U = 0) p(x0^2) ≠ 0!
                have hp_ne : S.p.eval (x0 ^ 2) ≠ 0 := by
                  intro hp0
                  have hD20 := (S.D2_eval_eq_zero_iff i).mpr ⟨hp0, hU⟩
                  have hD10 := (sqrtPoly_eval_eq_zero_iff S.D2 x0).mpr hD20
                  have hg20 : (D.gj 2).eval x0 = 0 := by
                    rcases S.D1_dvd_gj 2 with ⟨w, hw⟩
                    rw [hw, eval_mul]; unfold KerD45Syzygy.D1; rw [hD10, zero_mul]
                  have hge1 : 1 ≤ (D.gj 2).rootMultiplicity x0 :=
                    (le_rootMultiplicity_iff D.g2_ne_zero).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr hg20)
                  omega
                have hp0 : ((S.p.comp (X ^ 2)).map ι).rootMultiplicity (ι x0) = 0 := by
                  rw [rootMultiplicity_map_eq, rootMultiplicity_comp_X_sq S.p S.hp,
                    rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hp_ne), mul_zero]
                rw [hp0]; omega
              · simp [show D.k i ≠ 0 by omega, show D.k i ≠ 1 by omega, hU] at hrm hEi_rm ⊢; omega
            · simp [show D.k i ≠ 0 by omega, show D.k i ≠ 1 by omega, show 2 ≤ D.k i by omega, hU] at hrm hEi_rm ⊢; omega
      · -- Non-domain point: Ndom.map ι eval a ≠ 0!
        have hodeE : R_F.map ι * (Ndom.map ι) ^ 3 +
            ((S.p.comp (X ^ 2)).map ι) ^ 4 * ((Smis.map ι) ^ 3 * (S1U.map ι) ^ 2 * (D.f1.eval D.P).map ι) =
            ((Smis.map ι) ^ 3 * (S1U.map ι) ^ 2 * (D.gj 2).map ι) * (S.UP.map ι) ^ 4 := by
          dsimp [F1_raw, Q_raw] at hode_id
          have := congrArg (Polynomial.map ι) hode_id
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] at this
          linear_combination this
        have hrm := (rootMultiplicity_zOde_ge
          ((Polynomial.map_ne_zero_iff ι.injective).mpr hSmis_ne)
          ((Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne _))
          ((Polynomial.map_ne_zero_iff ι.injective).mpr hZ_ne)
          hNdom_E hd1E hd2E hdivE hodeE a).1 (mt (hNeval a).mp hdom)
        omega
    have hsumZ := Finset.sum_le_sum hptZ
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_rootMultiplicity_map_eq_natDegree (S.p.comp (X ^ 2)) (mt (comp_X_sq_eq_zero_iff _).mp S.hp) S_finZ hp_sub,
      sum_rootMultiplicity_map_eq_natDegree Z_ode hZ_ne S_finZ hZ_sub,
      sum_rootMultiplicity_map_eq_natDegree S0 (hlin_ne I0) S_finZ hS0_sub,
      natDegree_comp_X_sq, hlin_deg, hI0_card] at hsumZ
    omega
  -- Step 7: Pick exact (rGt, r4g4, bCase) and construct x : Fin 21 → ℚ!
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let r4g4 : Bool := decide (S.R ≠ 0 ∧ 8 * S.p.natDegree + D.W_F - wY + 1 < 4 * S.R.natDegree + (D.gj 2).natDegree)
  let thr_B1 : Bool := decide (6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N)
  let hb_const : Bool := decide (H_b.derivative = 0)
  let ode_holds : Bool := decide (zRaw c0 c1 R_F Q_raw = 0)
  let d2_holds : Bool :=
    decide (6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + (D.gj 2).natDegree +
      D.W_F - wY + 1 + 8 * S.p.natDegree < 3 * N)
  let bCase : ℕ :=
    if thr_B1 then
      if hb_const then (if d2_holds then 0 else 1)
      else (if ode_holds then 4 else 5)
    else
      (if ode_holds then 2 else 3)
  have hbCase_lt : bCase < 6 := by dsimp [bCase]; split_ifs <;> omega
  refine ⟨rGt, r4g4, bCase, hbCase_lt, ?_⟩
  let x : Fin 21 → ℚ := b1c1Vec D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3
    S.p.natDegree (D.gj 2).natDegree S.M20.natDegree S.R.natDegree S.UP.natDegree
    e1_cnt e2_cnt erem_cnt S.H1.natDegree S.D1.natDegree D.W_F
  refine ⟨e1_cnt, e2_cnt, erem_cnt, s2e_cnt, s3ext_cnt, s3e2_cnt, x, b1c1Vec_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hBS := D.baseT4Rows_sat (nv := 21) (ic := 20) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcLo hcHi hloG hhiG
  have h5 := D.hWF_lo; have hw := D.hwY_pos
  have hUP_a12 : D.a1 + D.a2 ≤ e1_cnt + e2_cnt + erem_cnt + S.UP.natDegree := by
    have h1 : D.a1 ≤ S.a1U + e1_cnt := by
      have hs1 : S.a1U = (D.Az.filter fun i => D.k i = 1 ∧ S.isU0 i).card := by
        unfold KerD45Syzygy.a1U; congr 1
      have ha1 : D.a1 = (D.Az.filter fun i => D.k i = 1).card := by
        unfold KerD45Data.a1; congr 1
      have hd : Disjoint (D.Az.filter fun i => D.k i = 1 ∧ S.isU0 i)
          (D.Az.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
      have hu : (D.Az.filter fun i => D.k i = 1 ∧ S.isU0 i) ∪ (D.Az.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i) =
          D.Az.filter fun i => D.k i = 1 := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hA, hk, _⟩ | ⟨hA, hk, _⟩) <;> exact ⟨hA, hk⟩
        · rintro ⟨hA, hk⟩; by_cases hU : S.isU0 i
          · exact Or.inl ⟨hA, hk, hU⟩
          · exact Or.inr ⟨hA, hk, hU⟩
      have ha1_split : D.a1 = S.a1U + (D.Az.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i).card := by
        rw [ha1, hs1, ← Finset.card_union_of_disjoint hd, hu]
      have hle : (D.Az.filter fun i => D.k i = 1 ∧ ¬ S.isU0 i).card ≤ e1_cnt :=
        Finset.card_le_card fun i hi => by
          simp only [I1noU, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      omega
    have h2 : D.a2 ≤ S.a2U + e2_cnt := by
      have hs2 : S.a2U = (D.Az.filter fun i => D.k i = 2 ∧ S.isU0 i).card := by
        unfold KerD45Syzygy.a2U; congr 1
      have ha2 : D.a2 = (D.Az.filter fun i => D.k i = 2).card := by
        unfold KerD45Data.a2; congr 1
      have hd : Disjoint (D.Az.filter fun i => D.k i = 2 ∧ S.isU0 i)
          (D.Az.filter fun i => D.k i = 2 ∧ ¬ S.isU0 i) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
      have hu : (D.Az.filter fun i => D.k i = 2 ∧ S.isU0 i) ∪ (D.Az.filter fun i => D.k i = 2 ∧ ¬ S.isU0 i) =
          D.Az.filter fun i => D.k i = 2 := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hA, hk, _⟩ | ⟨hA, hk, _⟩) <;> exact ⟨hA, hk⟩
        · rintro ⟨hA, hk⟩; by_cases hU : S.isU0 i
          · exact Or.inl ⟨hA, hk, hU⟩
          · exact Or.inr ⟨hA, hk, hU⟩
      have ha2_split : D.a2 = S.a2U + (D.Az.filter fun i => D.k i = 2 ∧ ¬ S.isU0 i).card := by
        rw [ha2, hs2, ← Finset.card_union_of_disjoint hd, hu]
      have hle : (D.Az.filter fun i => D.k i = 2 ∧ ¬ S.isU0 i).card ≤ e2_cnt :=
        Finset.card_le_card fun i hi => by
          simp only [I2noU, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by omega, hi.2.2⟩
      omega
    have hUP := S.aU_sum_le_UP
    omega
  have hR_2M20 : S.R.natDegree + 2 * S.M20.natDegree ≤ 2 * D.W_F - 5 * wY + 1 := by
    by_cases hR0 : S.R = 0
    · rw [hR0, natDegree_zero, zero_add]; have := S.natDegree_p_add_M20_le hM20_ne; omega
    · have h := S.natDegree_R_mul_M20_le
      rw [natDegree_mul hR0 (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne), natDegree_comp_X_sq] at h; exact h
  have hUP_2M20 : S.UP.natDegree + 2 * S.M20.natDegree ≤ 2 * D.W_F - 5 * wY + 1 := by
    have h := S.natDegree_UP_mul_M20_le
    rw [natDegree_mul S.UP_ne_zero (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne), natDegree_comp_X_sq] at h; exact h
  have hRes_ord := D.resOrdU0_le_natDegree
  have hH1_fH : ∀ i : Idx, (X - C (BinaryIRSProfile.domain i)) ^ (if S.isU0 i then 2 * D.k i - 1 else 2 * D.k i - 5) ∣ S.H1 := by
    intro i; split_ifs with hU
    · exact S.pow_dvd_H1_of_isU0 i hU
    · by_cases hk3 : 3 ≤ D.k i
      · set x0 := BinaryIRSProfile.domain i
        have hrew : S.H1 = S.p.comp (X ^ 2) ^ 4 * (D.gj 0 + C (D.y i ^ 4) * D.gj 2) +
            (S.R + C (D.y i) * S.p.comp (X ^ 2)) ^ 4 * D.gj 2 := by
          rw [hH1_eq, char2_add_pow_four, mul_pow, ← map_pow]
          have hz := CharTwo.add_self_eq_zero (S.p.comp (X ^ 2) ^ 4 * C (D.y i ^ 4) * D.gj 2)
          linear_combination -hz
        have hg0y : (X - C x0) ^ (2 * D.k i - 1) ∣ D.gj 0 + C (D.y i ^ 4) * D.gj 2 := by
          have hgsh : D.gj 0 + C (D.y i ^ 4) * D.gj 2 =
              (D.A1sh x0 (D.y i) 0).comp (X ^ 2) + (X - C x0) * (D.Bsh (D.y i) 0).comp (X ^ 2) := by
            simp only [KerD45Data.gj, KerD45Data.A1sh, KerD45Data.Bsh, Fin.val_zero, hCj1, hBj1,
              mul_zero, add_zero, add_comp, mul_comp, C_comp, sub_eq_add_neg, CharTwo.neg_eq]
            have hz := CharTwo.add_self_eq_zero (C x0 * ((D.Bj 0).comp (X ^ 2) + C (D.y i ^ 4) * (D.Bj 2).comp (X ^ 2)))
            linear_combination -hz
          rw [hgsh]; have hloc := D.local_shifted_ords i 0
          apply dvd_add
          · exact (pow_dvd_pow _ (by omega : 2 * D.k i - 1 ≤ 2 * (D.k i - 0))).trans
              ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.1)
          · exact (pow_dvd_pow _ (by omega : 2 * D.k i - 1 ≤ 1 + 2 * (D.k i - 1 - 0))).trans
              (by rw [pow_add, pow_one]; exact mul_dvd_mul dvd_rfl ((pow_dvd_comp_X_sq_iff _ _ _).mpr hloc.2.2))
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans hg0y) _)
          (dvd_mul_of_dvd_right (D.pow_dvd_g2_of_k i) _)
      · rw [show 2 * D.k i - 5 = 0 by omega, pow_zero]; exact one_dvd _
  have hH1_sum_fH : ∑ i : Idx, (if S.isU0 i then 2 * D.k i - 1 else 2 * D.k i - 5) ≤ S.H1.natDegree :=
    sum_ord_le_natDegree_of_dvd Finset.univ BinaryIRSProfile.domain
      BinaryIRSProfile.domain.injective S.H1 S.H1_ne_zero _ (fun i _ => hH1_fH i)
  have hRes_ord2 : D.n1 + 8 * D.n2 + 20 * D.n3 + 10 * D.nt ≤ 5 * S.M20.natDegree + S.H1.natDegree := by
    have hgen : ∀ S0 : Finset Idx,
        (S0.filter fun i => D.k i = 1).card + 8 * (S0.filter fun i => D.k i = 2).card +
          20 * (S0.filter fun i => 3 ≤ D.k i).card + 10 * ∑ i ∈ S0, (D.k i - 3) =
        ∑ i ∈ S0, ((if D.k i = 1 then 1 else 0) + 8 * (if D.k i = 2 then 1 else 0) +
          20 * (if 3 ≤ D.k i then 1 else 0) + 10 * (D.k i - 3)) := by
      intro S0
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hlhs : D.n1 + 8 * D.n2 + 20 * D.n3 + 10 * D.nt ≤
        ∑ i : Idx, (5 * baseM20 i + (if S.isU0 i then 2 * D.k i - 1 else 2 * D.k i - 5)) := by
      unfold KerD45Data.n1 KerD45Data.n2 KerD45Data.n3 KerD45Data.nt
      rw [hgen Finset.univ]
      apply Finset.sum_le_sum; intro i _; dsimp [baseM20]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlhs
    omega
  have hRes_ord3 : D.n1 + 6 * D.n2 + 12 * D.n3 + 6 * D.nt ≤ 3 * S.M20.natDegree + S.H1.natDegree := by
    have hgen : ∀ S0 : Finset Idx,
        (S0.filter fun i => D.k i = 1).card + 6 * (S0.filter fun i => D.k i = 2).card +
          12 * (S0.filter fun i => 3 ≤ D.k i).card + 6 * ∑ i ∈ S0, (D.k i - 3) =
        ∑ i ∈ S0, ((if D.k i = 1 then 1 else 0) + 6 * (if D.k i = 2 then 1 else 0) +
          12 * (if 3 ≤ D.k i then 1 else 0) + 6 * (D.k i - 3)) := by
      intro S0
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hlhs : D.n1 + 6 * D.n2 + 12 * D.n3 + 6 * D.nt ≤
        ∑ i : Idx, (3 * baseM20 i + (if S.isU0 i then 2 * D.k i - 1 else 2 * D.k i - 5)) := by
      unfold KerD45Data.n1 KerD45Data.n2 KerD45Data.n3 KerD45Data.nt
      rw [hgen Finset.univ]
      apply Finset.sum_le_sum; intro i _; dsimp [baseM20]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlhs
    omega
  have hRes_col1 := D.natDegree_ResY_le_col1
  have h5D1_H1 : 5 * S.D1.natDegree ≤ S.H1.natDegree := by
    have h := natDegree_le_of_dvd S.D1_pow5_dvd_H1 S.H1_ne_zero
    rwa [natDegree_pow] at h
  have hg2_lo : D.n3 + 2 * D.nt ≤ (D.gj 2).natDegree := by
    have hsum : D.n3 + 2 * D.nt = ∑ i : Idx, (2 * D.k i - 5) := by
      have hgen : ∀ S0 : Finset Idx,
          (S0.filter fun i => 3 ≤ D.k i).card + 2 * ∑ i ∈ S0, (D.k i - 3) = ∑ i ∈ S0, (2 * D.k i - 5) := by
        intro S0
        have hrew : (S0.filter fun i => 3 ≤ D.k i).card + 2 * ∑ i ∈ S0, (D.k i - 3) =
            ∑ i ∈ S0, ((if 3 ≤ D.k i then 1 else 0) + 2 * (D.k i - 3)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hrew]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      unfold KerD45Data.n3 KerD45Data.nt; exact hgen Finset.univ
    rw [hsum]; exact sum_ord_le_natDegree_of_dvd Finset.univ BinaryIRSProfile.domain
      BinaryIRSProfile.domain.injective (D.gj 2) D.g2_ne_zero _ (fun i _ => D.pow_dvd_g2_of_k i)
  have hg2_hi := D.natDegree_gj_le 2
  have hpM20_g2 : 2 * S.p.natDegree + 2 * S.M20.natDegree ≤ (D.gj 2).natDegree + D.W_F - wY := by
    have hB := S.two_mul_natDegree_p_mul_M20_le_with_g2
    rw [natDegree_mul S.hp hM20_ne] at hB; omega
  have hD1_le_p : S.D1.natDegree ≤ S.p.natDegree := by rw [S.D1_natDegree]; exact S.D2_natDegree_le_p
  have hW2b_ineq : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N →
      H_b.derivative ≠ 0 →
      2 * (D.n1 : ℤ) + 4 * (D.n2 : ℤ) + 4 * (D.n3 : ℤ) - 2 * (e1_cnt : ℤ) - 4 * (e2_cnt : ℤ) ≤
        (S.H1.natDegree : ℤ) + ((D.gj 2).natDegree : ℤ) := by
    intro hthr hHb'
    have h1 := congrArg Polynomial.natDegree hHb_wr
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 (hlin_ne _)) (pow_ne_zero 2 hSb_ne)) hHb_op_ne,
      natDegree_mul (pow_ne_zero 2 (hlin_ne _)) (pow_ne_zero 2 hSb_ne), natDegree_pow, natDegree_pow, hlin_deg,
      natDegree_mul (mul_ne_zero (pow_ne_zero 2 hSmis_ne) (pow_ne_zero 5 (mt (comp_X_sq_eq_zero_iff _).mp S.hp)))
        (mt (comp_X_sq_eq_zero_iff _).mp hM20_ne),
      natDegree_mul (pow_ne_zero 2 hSmis_ne) (pow_ne_zero 5 (mt (comp_X_sq_eq_zero_iff _).mp S.hp)),
      natDegree_pow, natDegree_pow, natDegree_comp_X_sq, natDegree_comp_X_sq, hSmis_deg] at h1
    have hNsum := D.n_sum_eq_N
    have hop_lt : (C c0 * H_b + Ndom * H_b.derivative).natDegree < N := by omega
    have hHb_ge_N : N ≤ H_b.natDegree := by
      by_contra hlt
      have hterm2 : (Ndom * H_b.derivative).natDegree = N + H_b.derivative.natDegree := by
        rw [natDegree_mul hNdom_ne hHb', hNdom_deg]
      have hterm1 : (C c0 * H_b).natDegree < (Ndom * H_b.derivative).natDegree := by
        have := natDegree_C_mul_le c0 H_b; omega
      have heq := natDegree_add_eq_right_of_natDegree_lt hterm1
      omega
    have hHb_le : H_b.natDegree ≤ (D.gj 2).natDegree + Smis.natDegree + R_F.natDegree := by
      have h2 := congrArg Polynomial.natDegree hGbRF_eq
      rw [natDegree_mul hGb_ne hRF_ne, natDegree_mul D.g2_ne_zero hSmis_ne,
        natDegree_mul (pow_ne_zero 2 hSb_ne) hHb_ne] at h2
      omega
    rw [hSmis_deg] at hHb_le; omega
  have hB1_nat : H_b.derivative = 0 →
      ((D.gj 2).natDegree + S.H1.natDegree =
        D.n0 + D.n1 + 3 * D.n2 + 7 * D.n3 + 4 * D.nt + 10 * S.p.natDegree + 2 * e1_cnt + 2 * e2_cnt + 2 * erem_cnt) ∧
      H_b.natDegree = 0 := by
    intro hHb'
    obtain ⟨qH, hqH⟩ := (derivative_eq_zero_iff_sq H_b).mp hHb'
    have hqH_u : IsUnit qH := hHb_sf qH (by rw [hqH, sq])
    have hHb_deg0 : H_b.natDegree = 0 := by
      rw [hqH, natDegree_pow, natDegree_eq_zero_of_isUnit hqH_u, mul_zero]
    have hop_deg0 : (C c0 * H_b + Ndom * H_b.derivative).natDegree = 0 := by
      rw [hHb', mul_zero, add_zero]
      have hle := natDegree_C_mul_le c0 H_b; omega
    rw [hHb_deg0, hop_deg0, zero_add, zero_add] at hHb_deg_id
    have hNsum := D.n_sum_eq_N
    have herem_id : D.n2 + 3 * D.n3 + 2 * D.nt + e1_cnt + e2_cnt + erem_cnt = S.M20.natDegree := by
      dsimp [erem_cnt]; omega
    exact ⟨by omega, hHb_deg0⟩
  have hB0_proof : H_b.derivative = 0 →
      6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + (D.gj 2).natDegree + D.W_F - wY + 1 + 8 * S.p.natDegree < 3 * N →
      zRaw c0 c1 R_F Q_raw = 0 ∧
      3 * (D.n1 : ℤ) + 3 * (D.n2 : ℤ) + 3 * (D.n3 : ℤ) - 3 * (e1_cnt : ℤ) -
        3 * (e2_cnt : ℤ) - 2 * (erem_cnt : ℤ) - 2 * (S.D1.natDegree : ℤ) ≤ (S.H1.natDegree : ℤ) := by
    intro hhb hd2h
    have hHb0 := (hB1_nat hhb).2
    have hQF_deg_lt : (Q_raw * F1_raw).natDegree < 3 * N := by
      have hQ_deg : Q_raw.natDegree = 3 * Smis.natDegree + 2 * S1U.natDegree + (D.gj 2).natDegree := by
        dsimp [Q_raw]
        rw [natDegree_mul (mul_ne_zero (pow_ne_zero 3 hSmis_ne) (pow_ne_zero 2 (hlin_ne _))) D.g2_ne_zero,
          natDegree_mul (pow_ne_zero 3 hSmis_ne) (pow_ne_zero 2 (hlin_ne _)),
          natDegree_pow, natDegree_pow]
      have hF1_deg : F1_raw.natDegree ≤ 3 * Smis.natDegree + 2 * S1U.natDegree +
          8 * S.p.natDegree + (D.W_F - wY + 1) := by
        dsimp [F1_raw]
        have hp4 : (S.p.comp (X ^ 2) ^ 4).natDegree = 8 * S.p.natDegree := by
          rw [natDegree_pow, natDegree_comp_X_sq]; ring
        refine natDegree_mul_le.trans (Nat.add_le_add ?_ D.natDegree_f1_eval_P_le)
        refine natDegree_mul_le.trans (Nat.add_le_add ?_ (le_of_eq hp4))
        exact natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le natDegree_pow_le)
      have hmul := natDegree_mul_le (p := Q_raw) (q := F1_raw)
      rw [hQ_deg, hSmis_deg, hlin_deg] at hmul
      rw [hSmis_deg, hlin_deg] at hF1_deg
      omega
    have hQ_RF_sq : ∃ Sq : Fld[X], Q_raw * R_F = Sq ^ 2 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hHb0
      set rtH : Fld := (frobEquiv Fld).symm (H_b.coeff 0)
      refine ⟨C rtH * Smis * S1U * S_b, ?_⟩
      have hsqC : (C rtH : Fld[X]) ^ 2 = H_b := by
        rw [← map_pow, frobEquiv_symm_sq, ← hC]
      calc Q_raw * R_F = (Smis * S1U) ^ 2 * (G_b * R_F) := by dsimp [Q_raw, G_b]; ring
        _ = (Smis * S1U) ^ 2 * (S_b ^ 2 * H_b) := by rw [hGbRF_eq]
        _ = (C rtH * Smis * S1U * S_b) ^ 2 := by rw [← hsqC]; ring
    obtain ⟨Sq, hSq⟩ := hQ_RF_sq
    obtain ⟨A0, B0, H0, hRF4, hQ4⟩ := char2_fourth_power_of_sq_ratio hQ_raw_ne hRF_ne hF1_raw_ne hSq hode_id hQF_deg_lt
    have hz0_B1 : zRaw c0 c1 R_F Q_raw = 0 := by
      rw [hRF4, hQ4, zRaw_mul_common]
      have h1 : zRaw c0 c1 (A0 ^ 4) (B0 ^ 4) = 0 := by
        unfold zRaw
        rw [char2_hasse_two_pow_four, char2_derivative_pow_four, char2_hasse_two_pow_four, char2_derivative_pow_four]
        ring
      rw [h1, mul_zero]
    refine ⟨hz0_B1, ?_⟩
    have hA0_ne : A0 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num), zero_mul] at hRF4; exact hRF_ne hRF4
    have hB0_ne : B0 ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num), zero_mul] at hQ4; exact hQ_raw_ne hQ4
    have hH0_ne : H0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hRF4; exact hRF_ne hRF4
    have hpt203 : ∀ a ∈ S_fin,
        3 * ((S1U.map ι).rootMultiplicity a : ℤ) + 3 * ((S2U.map ι).rootMultiplicity a : ℤ) -
          2 * (((S.M20.map ι).rootMultiplicity (a ^ 2) -
            (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) : ℕ) : ℤ) -
          2 * ((S.D1.map ι).rootMultiplicity a : ℤ) ≤
        ((S.H1.map ι).rootMultiplicity a : ℤ) := by
      intro a _
      have hH1_ge : (S1U.map ι).rootMultiplicity a + 3 * (S2U.map ι).rootMultiplicity a ≤
          (S.H1.map ι).rootMultiplicity a := by
        have hwE : S.H1.map ι = S1U.map ι * (S2U.map ι) ^ 3 * R_F.map ι := by
          rw [hRF_def]; dsimp [Shit]; simp only [Polynomial.map_mul, Polynomial.map_pow]
        have hS1E := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1U)
        have hS2E := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2U)
        have hRFE := (Polynomial.map_ne_zero_iff ι.injective).mpr hRF_ne
        rw [hwE, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)) hRFE),
          rootMultiplicity_mul (mul_ne_zero hS1E (pow_ne_zero 3 hS2E)),
          rootMultiplicity_pow_eq (S2U.map ι) hS2E 3 a]
        exact Nat.le_add_right _ _
      by_cases hm1 : (S1U.map ι).rootMultiplicity a = 1
      · have hk2z : (S2U.map ι).rootMultiplicity a = 0 := by
          rw [hlin_rm] at hm1 ⊢; split_ifs at hm1 with h1
          split_ifs with h2
          · exfalso; rcases h1 with ⟨i, hi, rfl⟩; rcases h2 with ⟨j, hj, heq⟩
            have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
            simp only [I1U, I2U, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
          · rfl
        rw [hm1, hk2z]
        by_cases hd1 : 1 ≤ (S.D1.map ι).rootMultiplicity a
        · omega
        · have hd1z : (S.D1.map ι).rootMultiplicity a = 0 := by omega
          have hdom : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) := by
            rw [hlin_rm] at hm1; split_ifs at hm1 with h
            rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩
          have hi := Classical.choose_spec hdom
          set i := Classical.choose hdom
          have hk1U : D.k i = 1 ∧ S.isU0 i := by
            rw [hlin_rm] at hm1; split_ifs at hm1 with h
            rcases h with ⟨j, hj, heq⟩; rw [hi] at heq
            have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
            exact (Finset.mem_filter.mp hj).2
          have herem_pos : 1 ≤ (S.M20.map ι).rootMultiplicity (a ^ 2) -
              (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) := by
            by_contra h0
            have hb0 : baseM20 i = 0 := by dsimp [baseM20]; simp [hk1U.1, hk1U.2]
            have hM20z : (S.M20.map ι).rootMultiplicity (a ^ 2) = 0 := by
              rw [dif_pos hdom, hb0, Nat.sub_zero] at h0; omega
            have hp_ne : S.p.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0 := by
              intro hp0
              have hD20 := (S.D2_eval_eq_zero_iff i).mpr ⟨hp0, hk1U.2⟩
              have hD10 := (sqrtPoly_eval_eq_zero_iff S.D2 _).mpr hD20
              have h1 : 1 ≤ (S.D1.map ι).rootMultiplicity a := by
                rw [hi, rootMultiplicity_map_eq]
                exact (le_rootMultiplicity_iff S.D1_ne_zero).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr hD10)
              omega
            have hSb_ne_ev : S_b.eval (BinaryIRSProfile.domain i) ≠ 0 := by
              intro hSb0
              have hwr_ev := congrArg (Polynomial.eval (BinaryIRSProfile.domain i)) hHb_wr
              rw [eval_mul, eval_mul, eval_pow, eval_pow, hSb0, zero_pow (by norm_num), mul_zero, zero_mul] at hwr_ev
              have hSm_ne : Smis.eval (BinaryIRSProfile.domain i) ≠ 0 := by
                dsimp [Smis, S0, S1noU, S2noU, linProd]; simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C]
                refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
                  (apply Finset.prod_ne_zero_iff.mpr; intro j hj; apply sub_ne_zero.mpr; intro heq
                   have := BinaryIRSProfile.domain.injective heq; subst this
                   simp only [I0, I1noU, I2noU, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                   first | omega | exact hj.2 hk1U.2)
              have hM20_ne_ev : S.M20.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0 := by
                intro h0'; apply (show (S.M20.map ι).rootMultiplicity (a ^ 2) ≠ 0 by
                  rw [hi, ← map_pow, rootMultiplicity_map_eq]
                  have := (le_rootMultiplicity_iff hM20_ne).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr h0')
                  omega) hM20z
              rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_comp, eval_comp, eval_pow, eval_X] at hwr_ev
              exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hSm_ne) (pow_ne_zero 5 hp_ne)) hM20_ne_ev hwr_ev.symm
            have hHb_ne_ev : H_b.eval (BinaryIRSProfile.domain i) ≠ 0 := by
              have hC := Polynomial.eq_C_of_natDegree_eq_zero hHb0
              rw [hC, eval_C]; intro hc0'; rw [hc0', map_zero] at hC; exact hHb_ne hC
            have hGbRF_ne : (G_b * R_F).eval (BinaryIRSProfile.domain i) ≠ 0 := by
              rw [hGbRF_eq, eval_mul, eval_pow]; exact mul_ne_zero (pow_ne_zero 2 hSb_ne_ev) hHb_ne_ev
            have hg2_ne_ev : (D.gj 2).eval (BinaryIRSProfile.domain i) ≠ 0 := fun h0' =>
              hGbRF_ne (by dsimp [G_b]; rw [eval_mul, eval_mul, h0', zero_mul, zero_mul])
            have hRF_ne_ev : R_F.eval (BinaryIRSProfile.domain i) ≠ 0 := fun h0' =>
              hGbRF_ne (by rw [eval_mul, h0', mul_zero])
            have hRF_0 : R_F.rootMultiplicity (BinaryIRSProfile.domain i) = 0 :=
              rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hRF_ne_ev)
            have hQ_2 : Q_raw.rootMultiplicity (BinaryIRSProfile.domain i) = 2 := by
              rw [← rootMultiplicity_map_eq, ← hi]
              have hS0z : (S0.map ι).rootMultiplicity a = 0 := by
                rw [hlin_rm, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
                have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
                simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
              have hS1nz : (S1noU.map ι).rootMultiplicity a = 0 := by
                rw [hlin_rm, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
                have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
                simp only [I1noU, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj.2 hk1U.2
              have hS2nz : (S2noU.map ι).rootMultiplicity a = 0 := by
                rw [hlin_rm, if_neg]; rintro ⟨j, hj, heq⟩; rw [hi] at heq
                have := BinaryIRSProfile.domain.injective (ι.injective heq); subst this
                simp only [I2noU, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
              have hg2z : ((D.gj 2).map ι).rootMultiplicity a = 0 := by
                rw [hi, rootMultiplicity_map_eq]; exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hg2_ne_ev)
              dsimp [Q_raw, Smis]; simp only [Polynomial.map_mul, Polynomial.map_pow]
              have hS0E := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I0)
              have hS1nE := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1noU)
              have hS2nE := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2noU)
              have hS1UE := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1U)
              have hg2E := (Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
              have hSmE := mul_ne_zero (mul_ne_zero hS0E hS1nE) hS2nE
              rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hSmE) (pow_ne_zero 2 hS1UE)) hg2E),
                rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 hSmE) (pow_ne_zero 2 hS1UE)),
                rootMultiplicity_pow_eq _ hSmE 3 a,
                rootMultiplicity_mul hSmE, rootMultiplicity_mul (mul_ne_zero hS0E hS1nE),
                rootMultiplicity_pow_eq _ hS1UE 2 a,
                hS0z, hS1nz, hS2nz, hm1, hg2z]
            have hmodRF : R_F.rootMultiplicity (BinaryIRSProfile.domain i) =
                4 * A0.rootMultiplicity (BinaryIRSProfile.domain i) + H0.rootMultiplicity (BinaryIRSProfile.domain i) := by
              rw [hRF4, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 hA0_ne) hH0_ne),
                rootMultiplicity_pow_eq A0 hA0_ne 4 _]
            have hmodQ : Q_raw.rootMultiplicity (BinaryIRSProfile.domain i) =
                4 * B0.rootMultiplicity (BinaryIRSProfile.domain i) + H0.rootMultiplicity (BinaryIRSProfile.domain i) := by
              rw [hQ4, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 hB0_ne) hH0_ne),
                rootMultiplicity_pow_eq B0 hB0_ne 4 _]
            omega
          omega
      · have hm0 : (S1U.map ι).rootMultiplicity a = 0 := by rw [hlin_rm] at hm1 ⊢; split_ifs at hm1 ⊢ <;> omega
        rw [hm0] at hH1_ge ⊢; omega
    have hsum203 := Finset.sum_le_sum hpt203
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at hsum203
    have hsum_S1U : ∑ a ∈ S_fin, (S1U.map ι).rootMultiplicity a = I1U.card := by
      have hsub : (S1U.map ι).roots.toFinset ⊆ S_fin := fun a ha => by
        have hne1 : S1U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I1U)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne1] at ha
        have hrm : (S1U.map ι).rootMultiplicity a ≠ 0 := fun h0 => hne1 ((rootMultiplicity_eq_zero_iff.mp h0) ha)
        rw [hlin_rm] at hrm; split_ifs at hrm with h
        · rcases h with ⟨i, _, rfl⟩; exact hS_dom i
        · exact absurd rfl hrm
      rw [sum_rootMultiplicity_map_eq_natDegree _ (hlin_ne I1U) S_fin hsub, hlin_deg]
    have hsum_S2U : ∑ a ∈ S_fin, (S2U.map ι).rootMultiplicity a = I2U.card := by
      have hsub : (S2U.map ι).roots.toFinset ⊆ S_fin := fun a ha => by
        have hne2 : S2U.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (hlin_ne I2U)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne2] at ha
        have hrm : (S2U.map ι).rootMultiplicity a ≠ 0 := fun h0 => hne2 ((rootMultiplicity_eq_zero_iff.mp h0) ha)
        rw [hlin_rm] at hrm; split_ifs at hrm with h
        · rcases h with ⟨i, _, rfl⟩; exact hS_dom i
        · exact absurd rfl hrm
      rw [sum_rootMultiplicity_map_eq_natDegree _ (hlin_ne I2U) S_fin hsub, hlin_deg]
    have hsum_er : ∑ a ∈ S_fin, ((S.M20.map ι).rootMultiplicity (a ^ 2) -
        (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0)) = erem_cnt := by
      have hadd : (∑ a ∈ S_fin, ((S.M20.map ι).rootMultiplicity (a ^ 2) -
          (if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0))) +
          (∑ a ∈ S_fin, if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) =
          ∑ a ∈ S_fin, (S.M20.map ι).rootMultiplicity (a ^ 2) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
        split_ifs with h
        · set i := Classical.choose h
          have hi : a = ι (BinaryIRSProfile.domain i) := Classical.choose_spec h
          have hle : baseM20 i ≤ (S.M20.map ι).rootMultiplicity (a ^ 2) := by
            have h1 : (S.M20.map ι).rootMultiplicity (a ^ 2) = S.M20.rootMultiplicity (BinaryIRSProfile.domain i ^ 2) := by
              rw [hi, ← map_pow, rootMultiplicity_map_eq]
            rw [h1]; exact (le_rootMultiplicity_iff hM20_ne).mpr (hbaseM20_dvd i)
          omega
        · omega
      have hbase_tot : (∑ a ∈ S_fin, if h : ∃ i : Idx, a = ι (BinaryIRSProfile.domain i) then baseM20 (Classical.choose h) else 0) =
          D.n2 + 3 * D.n3 + 2 * D.nt + e1_cnt + e2_cnt := by
        have himg : Finset.univ.image (fun i : Idx => ι (BinaryIRSProfile.domain i)) ⊆ S_fin := fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact hS_dom i
        rw [← Finset.sum_subset himg (fun a _ hna => by
          rw [dif_neg]; intro ⟨i, hi⟩; apply hna; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)]
        rw [Finset.sum_image (fun i _ j _ h => BinaryIRSProfile.domain.injective (ι.injective h))]
        have hterm : ∀ i : Idx,
            (if h : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j) then baseM20 (Classical.choose h) else 0) =
            baseM20 i := fun i => by
          rw [dif_pos ⟨i, rfl⟩]
          have heq : Classical.choose (⟨i, rfl⟩ : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j)) = i :=
            BinaryIRSProfile.domain.injective (ι.injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ j : Idx, ι (BinaryIRSProfile.domain i) = ι (BinaryIRSProfile.domain j))).symm)
          rw [heq]
        simp_rw [hterm]; exact hbaseM20_sum
      rw [hbase_tot, sum_rootMultiplicity_sq_map_eq_natDegree S.M20 hM20_ne S_fin hS_M20] at hadd
      dsimp [erem_cnt]; omega
    rw [hsum_S1U, hsum_S2U, hsum_er,
      sum_rootMultiplicity_map_eq_natDegree S.D1 S.D1_ne_zero S_fin hS_D1,
      sum_rootMultiplicity_map_eq_natDegree S.H1 S.H1_ne_zero S_fin hS_H1] at hsum203
    omega
  have hrows := table4_b1c1_rows_sat rGt r4g4 bCase
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD
    D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3
    S.p.natDegree (D.gj 2).natDegree S.M20.natDegree S.R.natDegree S.UP.natDegree
    e1_cnt e2_cnt erem_cnt S.H1.natDegree S.D1.natDegree D.W_F hBS
    (by have := D.hWF_hi; omega) (by dsimp [erem_cnt]; omega)
    he1_le he2_le hD1_le_p (by omega) (by omega) (by omega) hg2_lo (by omega) (by omega)
    (by omega) (by omega) hUP_a12 (by omega) hRes_ord2 hRes_ord3 (by omega) (by omega)
    ⟨fun hrt => by
        have hr : 2 * S.p.natDegree + wY < S.R.natDegree := by simpa [rGt] using hrt
        exact ⟨by omega, S.natDegree_UP_eq_of_gt hr⟩,
     fun hrf => by
        have hle : S.R.natDegree ≤ 2 * S.p.natDegree + wY := by
          have : ¬ (2 * S.p.natDegree + wY < S.R.natDegree) := by simpa [rGt] using hrf
          omega
        exact ⟨hle, S.natDegree_UP_le_of_le hle⟩⟩
    ⟨fun h4t => by
        have h4 : S.R ≠ 0 ∧ 8 * S.p.natDegree + D.W_F - wY + 1 < 4 * S.R.natDegree + (D.gj 2).natDegree := by
          simpa [r4g4] using h4t
        rw [hH1_eq]
        have hg0 := D.natDegree_gj_le 0
        have hp_sq : (S.p.comp (X ^ 2)).natDegree = 2 * S.p.natDegree := natDegree_comp_X_sq S.p
        exact (natDegree_add_le _ _).trans (max_le
          (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by rw [hp_sq])) hg0) |>.trans (by omega))
          (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl))),
     fun h4f => by
        have h4 : ¬ (S.R ≠ 0 ∧ 8 * S.p.natDegree + D.W_F - wY + 1 < 4 * S.R.natDegree + (D.gj 2).natDegree) := by
          simpa [r4g4] using h4f
        have hH1_le : S.H1.natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 := by
          rw [hH1_eq]
          have hg0 := D.natDegree_gj_le 0
          have hp_sq : (S.p.comp (X ^ 2)).natDegree = 2 * S.p.natDegree := natDegree_comp_X_sq S.p
          refine (natDegree_add_le _ _).trans (max_le
            (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by rw [hp_sq])) hg0) |>.trans (by omega)) ?_)
          by_cases hR0 : S.R = 0
          · rw [hR0, zero_pow (by norm_num), zero_mul, natDegree_zero]; exact Nat.zero_le _
          · have hle : 4 * S.R.natDegree + (D.gj 2).natDegree ≤ 8 * S.p.natDegree + D.W_F - wY + 1 := by
              push Not at h4; exact h4 hR0
            exact (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl)).trans hle
        omega⟩
    ⟨fun hb0 => by
        have hflags : thr_B1 = true ∧ hb_const = true ∧ d2_holds = true := by
          cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
            simp [bCase, h1, h2, h3, h4] at hb0 ⊢
        have hthr : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N := by
          simpa [thr_B1] using hflags.1
        have hhb : H_b.derivative = 0 := by simpa [hb_const] using hflags.2.1
        have hd2h : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + (D.gj 2).natDegree + D.W_F - wY + 1 + 8 * S.p.natDegree < 3 * N := by
          simpa [d2_holds] using hflags.2.2
        have ⟨hz0_B1, h203⟩ := hB0_proof hhb hd2h
        have ⟨hB1, hB2, _, _⟩ := hODE_holds_bounds hz0_B1
        exact ⟨by omega, (hB1_nat hhb).1, by omega, h203, hB1, hB2⟩,
     fun hb1 => by
        have hflags : thr_B1 = true ∧ hb_const = true ∧ d2_holds = false := by
          cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
            simp [bCase, h1, h2, h3, h4] at hb1 ⊢
        have hthr : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N := by
          simpa [thr_B1] using hflags.1
        have hhb : H_b.derivative = 0 := by simpa [hb_const] using hflags.2.1
        have hd2f : ¬ (6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + (D.gj 2).natDegree + D.W_F - wY + 1 + 8 * S.p.natDegree < 3 * N) := by
          simpa [d2_holds] using hflags.2.2
        exact ⟨by omega, (hB1_nat hhb).1, by omega⟩,
     fun hb2 => by
        have hflags : thr_B1 = false ∧ ode_holds = true := by
          cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
            simp [bCase, h1, h2, h3, h4] at hb2 ⊢
        have hthrf : ¬ (6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N) := by
          simpa [thr_B1] using hflags.1
        have hode : zRaw c0 c1 R_F Q_raw = 0 := by simpa [ode_holds] using hflags.2
        have ⟨hB1, hB2, h3, _⟩ := hODE_holds_bounds hode
        exact ⟨by omega, by omega, hB1, hB2⟩,
     fun hb3 => by
        have hflags : thr_B1 = false ∧ ode_holds = false := by
          cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
            simp [bCase, h1, h2, h3, h4] at hb3 ⊢
        have hthrf : ¬ (6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N) := by
          simpa [thr_B1] using hflags.1
        have hode : zRaw c0 c1 R_F Q_raw ≠ 0 := by simpa [ode_holds] using hflags.2
        exact ⟨by omega, hODE_fail_bound hode⟩,
     fun hb4 => by
        have hflags : thr_B1 = true ∧ hb_const = false ∧ ode_holds = true := by
          cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
            simp [bCase, h1, h2, h3, h4] at hb4 ⊢
        have hthr : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N := by
          simpa [thr_B1] using hflags.1
        have hhb : H_b.derivative ≠ 0 := by simpa [hb_const] using hflags.2.1
        have hode : zRaw c0 c1 R_F Q_raw = 0 := by simpa [ode_holds] using hflags.2.2
        have ⟨hB1, hB2, h3, _⟩ := hODE_holds_bounds hode
        exact ⟨by omega, hW2b_ineq hthr hhb, by omega, hB1, hB2⟩,
     fun h0 h1 h2 h3 h4 => by
        have hflags : thr_B1 = true ∧ hb_const = false ∧ ode_holds = false := by
          cases hc1 : thr_B1 <;> cases hc2 : hb_const <;> cases hc3 : d2_holds <;> cases hc4 : ode_holds <;>
            simp [bCase, hc1, hc2, hc3, hc4] at h0 h1 h2 h3 h4 ⊢
        have hthr : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + 10 * S.p.natDegree + 2 * S.M20.natDegree < 3 * N := by
          simpa [thr_B1] using hflags.1
        have hhb : H_b.derivative ≠ 0 := by simpa [hb_const] using hflags.2.1
        have hode : zRaw c0 c1 R_F Q_raw ≠ 0 := by simpa [ode_holds] using hflags.2.2
        exact ⟨by omega, hW2b_ineq hthr hhb, hODE_fail_bound hode⟩⟩
  have h_e1_bound :
      (Finset.univ.filter fun i : Idx => D.k i = 1 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i) = 0).card ≤
        e1_cnt + erem_cnt + S.D1.natDegree := by
    let S_g2 : Finset Idx := Finset.univ.filter fun i => D.k i = 1 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i) = 0
    let A_D1 : Finset Idx := I1U.filter fun i => S.D1.eval (BinaryIRSProfile.domain i) = 0
    let A_M20 : Finset Idx := I1U.filter fun i => S.M20.eval (BinaryIRSProfile.domain i ^ 2) = 0
    have hsub : S_g2 ⊆ I1noU ∪ A_M20 ∪ A_D1 := by
      intro i hi
      simp only [S_g2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hU : S.isU0 i
      · by_cases hD1 : S.D1.eval (BinaryIRSProfile.domain i) = 0
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hU⟩, hD1⟩)
        · by_cases hM20ev : S.M20.eval (BinaryIRSProfile.domain i ^ 2) = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hU⟩, hM20ev⟩))
          · exfalso
            set x0 := BinaryIRSProfile.domain i
            set y0 := D.y i
            set t0 := x0 ^ 2
            have hp_ne : S.p.eval t0 ≠ 0 := fun hp0 =>
              hD1 ((sqrtPoly_eval_eq_zero_iff S.D2 x0).mpr ((S.D2_eval_eq_zero_iff i).mpr ⟨hp0, hU⟩))
            have hA10 : (D.A1sh x0 y0 0).eval t0 = 0 := by
              have hd := (D.local_shifted_ords i 0).2.1
              rw [hi.1, Fin.val_zero, Nat.sub_zero, pow_one] at hd
              exact dvd_iff_isRoot.mp hd
            have hpM20_id : S.p * S.M20 = D.A1sh x0 y0 2 * D.Bsh y0 0 + D.A1sh x0 y0 0 * D.Bsh y0 2 := by
              have h := (S.shifted_minor_identities x0 y0).2.1.1
              unfold KerD45Syzygy.M20sh at h; rw [hM21, mul_zero, add_zero] at h; exact h
            have hA12_ne : (D.A1sh x0 y0 2).eval t0 ≠ 0 := by
              intro h0
              have hev := congrArg (Polynomial.eval t0) hpM20_id
              rw [eval_mul, eval_add, eval_mul, eval_mul, h0, zero_mul, hA10, zero_mul, add_zero] at hev
              exact mul_ne_zero hp_ne hM20ev hev
            have hg2_sh : D.gj 2 = (D.A1sh x0 y0 2).comp (X ^ 2) + (X - C x0) * (D.Bsh y0 2).comp (X ^ 2) := by
              simp only [KerD45Data.gj, KerD45Data.A1sh, KerD45Data.Bsh, Fin.val_two, add_comp, mul_comp, C_comp,
                sub_eq_add_neg, CharTwo.neg_eq]
              have hz := CharTwo.add_self_eq_zero (C x0 * (D.Bj 2).comp (X ^ 2))
              linear_combination -hz
            have hg2_ne : (D.gj 2).eval x0 ≠ 0 := by
              rw [hg2_sh, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
                eval_comp, eval_pow, eval_X]
              exact hA12_ne
            exact hg2_ne hi.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hU⟩))
    have hD1_le : A_D1.card ≤ S.D1.natDegree := by
      have hsum := sum_ord_le_natDegree_of_dvd A_D1 BinaryIRSProfile.domain
        BinaryIRSProfile.domain.injective S.D1 S.D1_ne_zero (fun _ => 1) (fun i hi => by
          rw [pow_one]; exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2)
      simpa using hsum
    have hM20_le : A_M20.card ≤ erem_cnt := by
      let ordM : Idx → ℕ := fun i => baseM20 i + (if i ∈ A_M20 then 1 else 0)
      have hord_dvd : ∀ i : Idx, (X - C (BinaryIRSProfile.domain i ^ 2)) ^ ordM i ∣ S.M20 := fun i => by
        dsimp [ordM]
        by_cases hmem : i ∈ A_M20
        · have hiU : D.k i = 1 ∧ S.isU0 i := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
          have hb0 : baseM20 i = 0 := by dsimp [baseM20]; simp [hiU.1, hiU.2]
          rw [if_pos hmem, hb0, zero_add, pow_one]
          exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hmem).2
        · rw [if_neg hmem, add_zero]; exact hbaseM20_dvd i
      have hsum := sum_ord_le_natDegree_of_dvd Finset.univ (fun i => BinaryIRSProfile.domain i ^ 2)
        domain_sq_injective S.M20 hM20_ne ordM (fun i _ => hord_dvd i)
      dsimp [ordM] at hsum
      rw [Finset.sum_add_distrib, hbaseM20_sum] at hsum
      have hcard_eq : (∑ i : Idx, if i ∈ A_M20 then (1 : ℕ) else 0) = A_M20.card := by
        simp [Finset.sum_boole]
      rw [hcard_eq] at hsum
      dsimp [erem_cnt]; omega
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    change S_g2.card ≤ e1_cnt + erem_cnt + S.D1.natDegree
    have : I1noU.card = e1_cnt := rfl
    omega
  have h16_strong : (bCase = 0 ∨ bCase = 2 ∨ bCase = 4) →
      ((((D.gj 2).natDegree : ℤ) - (S.H1.natDegree : ℤ) + 2 * (D.n1 : ℤ) + 3 * (D.n2 : ℤ) - (D.n3 : ℤ) -
        4 * (D.nt : ℤ) - (D.n0 : ℤ) - 6 * (e1_cnt : ℤ) - 8 * (e2_cnt : ℤ) - 3 * (erem_cnt : ℤ) +
        (S.D1.natDegree : ℤ) + 3 * (s2e_cnt : ℤ) + 4 * (s3e2_cnt : ℤ) ≤ 0) ∧
      ((((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 1).card ≤
        s2e_cnt + D.n0 + e1_cnt + D.n3 + D.nt + erem_cnt + S.D1.natDegree) ∧
      ((((D.gj 2).map ι).roots.toFinset.filter fun a => ((D.gj 2).map ι).rootMultiplicity a = 3).card ≤
        s3ext_cnt + s3e2_cnt + D.n0 + e1_cnt + D.n3 + D.nt + erem_cnt + S.D1.natDegree) ∧
      (s3ext_cnt ≤ S.p.natDegree) ∧
      ((6 * (S.p.natDegree : ℤ) - 2 * (S.D1.natDegree : ℤ) ≤
          2 * (((D.gj 2).natDegree : ℤ) + (D.n0 : ℤ) + (e1_cnt : ℤ) + (e2_cnt : ℤ) +
            ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)))) ∨
       (34 * (s3ext_cnt : ℤ) ≤
          4 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)) +
          2 * ((D.gj 2).natDegree : ℤ) + 2 * ((D.n0 : ℤ) + (e1_cnt : ℤ) + (e2_cnt : ℤ))) ∨
       (16 * (s3ext_cnt : ℤ) ≤
          2 * ((S.H1.natDegree : ℤ) - (D.n1 : ℤ) + (e1_cnt : ℤ) - 3 * (D.n2 : ℤ) - 3 * (D.n3 : ℤ) + 3 * (e2_cnt : ℤ)) +
          2 * (S.p.natDegree : ℤ)))) := by
    rintro (hb0 | hb2 | hb4)
    · have hflags : thr_B1 = true ∧ hb_const = true ∧ d2_holds = true := by
        cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
          simp [bCase, h1, h2, h3, h4] at hb0 ⊢
      have hhb : H_b.derivative = 0 := by simpa [hb_const] using hflags.2.1
      have hd2h : 6 * D.n0 + 4 * D.n1 + 2 * e1_cnt + 6 * e2_cnt + (D.gj 2).natDegree + D.W_F - wY + 1 + 8 * S.p.natDegree < 3 * N := by
        simpa [d2_holds] using hflags.2.2
      exact (hODE_holds_bounds (hB0_proof hhb hd2h).1).2.2.2
    · have hflags : thr_B1 = false ∧ ode_holds = true := by
        cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
          simp [bCase, h1, h2, h3, h4] at hb2 ⊢
      exact (hODE_holds_bounds (by simpa [ode_holds] using hflags.2)).2.2.2
    · have hflags : thr_B1 = true ∧ hb_const = false ∧ ode_holds = true := by
        cases h1 : thr_B1 <;> cases h2 : hb_const <;> cases h3 : d2_holds <;> cases h4 : ode_holds <;>
          simp [bCase, h1, h2, h3, h4] at hb4 ⊢
      exact (hODE_holds_bounds (by simpa [ode_holds] using hflags.2.2)).2.2.2
  exact ⟨hrows.1, hrows.2, h_e1_bound, h16_strong⟩
end B6407Table4NonK
end ProximityPrize.SubmissionBinaryLower
