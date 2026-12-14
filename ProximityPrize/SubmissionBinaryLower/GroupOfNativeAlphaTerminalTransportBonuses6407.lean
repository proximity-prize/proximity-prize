import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogRoot6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407

-- Source unit AlphaDiscBreakerHasse2Local6430.lean
section UnitOfAlphaDiscBreakerHasse2Local6430
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation (priority := high) "X" => Polynomial.X

/-! ## Section 1: Characteristic-2 Hasse derivative algebra -/

section CharTwoHasse

variable {F : Type*} [Field F] [CharP F 2]

private lemma sum_antidiagonal_symm_char2 (n : ℕ) (f : ℕ → F[X]) :
    (∑ ij ∈ Finset.antidiagonal n, f ij.1 * f ij.2) =
      if n % 2 = 0 then (f (n / 2)) ^ 2 else 0 := by
  classical
  let s := Finset.antidiagonal n
  let swap : ℕ × ℕ → ℕ × ℕ := fun ij => (ij.2, ij.1)
  have hswap_mem : ∀ ij ∈ s, swap ij ∈ s := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij ⊢
    dsimp only [swap]
    omega
  have hswap_inv : ∀ ij, swap (swap ij) = ij := fun ⟨_, _⟩ => rfl
  let lo := s.filter (fun ij => ij.1 < ij.2)
  let hi := s.filter (fun ij => ij.2 < ij.1)
  let eqSet := s.filter (fun ij => ij.1 = ij.2)
  have hdisj1 : Disjoint lo hi := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hdisj2 : Disjoint (lo ∪ hi) eqSet := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    have e := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · have a := (Finset.mem_filter.mp h).2; omega
    · have a := (Finset.mem_filter.mp h).2; omega
  have hcov : (lo ∪ hi) ∪ eqSet = s := by
    ext ij
    simp only [lo, hi, eqSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy ij.1 ij.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  have hhi_eq : (∑ ij ∈ hi, f ij.1 * f ij.2) = ∑ ij ∈ lo, f ij.1 * f ij.2 := by
    refine Finset.sum_bij (fun ij _ => swap ij) ?_ ?_ ?_ ?_
    · intro ij hij
      have ⟨hm, hlt⟩ := Finset.mem_filter.mp hij
      exact Finset.mem_filter.mpr ⟨hswap_mem ij hm, hlt⟩
    · intro a _ b _ hab
      have := congrArg swap hab
      simpa [hswap_inv] using this
    · intro ij hij
      have ⟨hm, hlt⟩ := Finset.mem_filter.mp hij
      exact ⟨swap ij, Finset.mem_filter.mpr ⟨hswap_mem ij hm, hlt⟩, hswap_inv ij⟩
    · intro ij _
      dsimp only [swap]
      ring
  have hsum_split : (∑ ij ∈ s, f ij.1 * f ij.2) = ∑ ij ∈ eqSet, f ij.1 * f ij.2 := by
    rw [← hcov, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hhi_eq,
      CharTwo.add_self_eq_zero, zero_add]
  rw [hsum_split]
  by_cases hev : n % 2 = 0
  · rw [ite_eq_left hev]
    have heq_single : eqSet = {(n / 2, n / 2)} := by
      ext ⟨a, b⟩
      simp only [eqSet, s, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; omega
      · rintro ⟨rfl, rfl⟩; omega
    rw [heq_single, Finset.sum_singleton, sq]
  · rw [ite_eq_right hev]
    have heq_empty : eqSet = ∅ := by
      ext ⟨a, b⟩
      simp only [eqSet, s, Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty,
        iff_false]
      rintro ⟨h1, h2⟩
      omega
    rw [heq_empty, Finset.sum_empty]

theorem hasseDeriv_sq_even (k : ℕ) (p : F[X]) :
    hasseDeriv (2 * k) (p ^ 2) = (hasseDeriv k p) ^ 2 := by
  rw [sq, hasseDeriv_mul]
  have h := sum_antidiagonal_symm_char2 (2 * k) (fun i => hasseDeriv i p)
  rw [h]
  have hev : (2 * k) % 2 = 0 := by omega
  rw [ite_eq_left hev, Nat.mul_div_cancel_left k (by decide : 0 < 2)]

theorem hasseDeriv_sq_odd (k : ℕ) (p : F[X]) :
    hasseDeriv (2 * k + 1) (p ^ 2) = 0 := by
  rw [sq, hasseDeriv_mul]
  have h := sum_antidiagonal_symm_char2 (2 * k + 1) (fun i => hasseDeriv i p)
  rw [h]
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [ite_eq_right hodd]

theorem hasseDeriv_pow_two_pow_mul (m k : ℕ) (p : F[X]) :
    hasseDeriv (k * 2 ^ m) (p ^ (2 ^ m)) = (hasseDeriv k p) ^ (2 ^ m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpow' : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by
      rw [← pow_mul, mul_comm, hpow]
    have hidx : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
    rw [hpow', hidx, hasseDeriv_sq_even, ih k, ← pow_mul, mul_comm (2 ^ m) 2, ← hpow]

theorem hasseDeriv_pow_two_pow_of_not_dvd (m n : ℕ) (h : ¬ (2 ^ m ∣ n)) (p : F[X]) :
    hasseDeriv n (p ^ (2 ^ m)) = 0 := by
  induction m generalizing n with
  | zero => exact (h (one_dvd n)).elim
  | succ m ih =>
    have hpow' : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by
      rw [← pow_mul, Nat.pow_succ]
    rw [hpow']
    by_cases hev : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [hasseDeriv_sq_even]
      have hnd : ¬ (2 ^ m ∣ k) := by
        intro hd
        apply h
        obtain ⟨q, rfl⟩ := hd
        exact ⟨q, by ring⟩
      rw [ih k hnd, zero_pow (by decide)]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      exact hasseDeriv_sq_odd k _

omit [CharP F 2] in
theorem natDegree_hasseDeriv_le_sub (k : ℕ) (p : F[X]) :
    (hasseDeriv k p).natDegree ≤ p.natDegree - k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [hasseDeriv_coeff]
  have hgt : p.natDegree < n + k := by omega
  rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

omit [CharP F 2] in
theorem natDegree_hasseDeriv_le (k : ℕ) (p : F[X]) :
    (hasseDeriv k p).natDegree ≤ p.natDegree :=
  (natDegree_hasseDeriv_le_sub k p).trans (Nat.sub_le _ _)

theorem hasseDeriv_X_pow_two_pow (r m : ℕ) (hm : 0 < m) :
    hasseDeriv m ((X : F[X]) ^ (2 ^ r)) = if m = 2 ^ r then 1 else 0 := by
  by_cases heq : m = 2 ^ r
  · subst heq
    rw [ite_eq_left rfl]
    have h1 := hasseDeriv_pow_two_pow_mul r 1 (X : F[X])
    rw [one_mul, hasseDeriv_one, derivative_X, one_pow] at h1
    exact h1
  · rw [ite_eq_right heq]
    by_cases hlt : m < 2 ^ r
    · apply hasseDeriv_pow_two_pow_of_not_dvd r m _ (X : F[X])
      intro hd
      have hle := Nat.le_of_dvd hm hd
      omega
    · have hgt : ((X : F[X]) ^ (2 ^ r)).natDegree < m := by
        rw [natDegree_X_pow]
        omega
      exact hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt

theorem hasseDeriv_linearized_eq_C (M : F[X])
    (hlin : ∀ n : ℕ, M.coeff n ≠ 0 → ∃ r : ℕ, n = 2 ^ r) (m : ℕ) (hm : 0 < m) :
    hasseDeriv m M = C (M.coeff m) := by
  conv_lhs => rw [M.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  have hterm : ∀ n ∈ M.support,
      hasseDeriv m (C (M.coeff n) * (X : F[X]) ^ n) = if m = n then C (M.coeff n) else 0 := by
    intro n hn
    obtain ⟨r, rfl⟩ := hlin n (mem_support_iff.mp hn)
    rw [← smul_eq_C_mul, map_smul, hasseDeriv_X_pow_two_pow r m hm]
    split_ifs with h
    · rw [smul_eq_C_mul, mul_one]
    · rw [smul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : m ∈ M.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hne; simp [Ne.symm hne]
    · intro hm'; exact (hm' hmem).elim
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hmem, map_zero]
    · intro n hn
      have hne : m ≠ n := fun h => hmem (h ▸ hn)
      simp [hne]

theorem hasseDeriv_linearized_natDegree_le_zero (M : F[X])
    (hlin : ∀ n : ℕ, M.coeff n ≠ 0 → ∃ r : ℕ, n = 2 ^ r) (m : ℕ) (hm : 0 < m) :
    (hasseDeriv m M).natDegree ≤ 0 := by
  rw [hasseDeriv_linearized_eq_C M hlin m hm, natDegree_C]

/-! ## Section 2: `D_i` degree bound `4 * H * deg D_i ≤ 8 * Z + Y` -/

noncomputable def hasseD (i : ℕ) (J E : F[X]) : F[X] :=
  E * hasseDeriv i J + J * hasseDeriv i E

theorem hasseD_pow_locator_identity (M J E source : F[X]) (m i : ℕ) :
    let ℓ := 2 ^ m
    J ^ ℓ = M * E ^ ℓ + source →
    (hasseD i J E) ^ ℓ =
      (E ^ ℓ * hasseDeriv (i * ℓ) source + (hasseDeriv i E) ^ ℓ * source) +
      E ^ ℓ * (∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ) := by
  intro ℓ hloc
  have hℓpos : 0 < ℓ := by positivity
  have h1 : hasseDeriv (i * ℓ) (J ^ ℓ) =
      hasseDeriv (i * ℓ) (M * E ^ ℓ) + hasseDeriv (i * ℓ) source := by
    rw [hloc, map_add]
  rw [hasseDeriv_pow_two_pow_mul m i J] at h1
  have hprod : hasseDeriv (i * ℓ) (M * E ^ ℓ) =
      ∑ k ∈ Finset.range (i + 1), hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ := by
    rw [hasseDeriv_mul]
    have hzero : ∀ ij ∈ Finset.antidiagonal (i * ℓ), ¬ (ℓ ∣ ij.2) →
        hasseDeriv ij.1 M * hasseDeriv ij.2 (E ^ ℓ) = 0 := by
      intro ij _ hnd
      rw [hasseDeriv_pow_two_pow_of_not_dvd m ij.2 hnd E, mul_zero]
    have hstep_dvd : ∀ a b : ℕ, a + b = i * ℓ → ℓ ∣ b → ∃ q, q ≤ i ∧ b = q * ℓ ∧ a = (i - q) * ℓ := by
      intro a b hab hd
      obtain ⟨q, rfl⟩ := hd
      have hqle : q ≤ i := by
        have hle : ℓ * q ≤ ℓ * i := by rw [mul_comm ℓ i]; omega
        exact Nat.le_of_mul_le_mul_left hle hℓpos
      refine ⟨q, hqle, mul_comm ℓ q, ?_⟩
      rw [Nat.sub_mul]
      have : q * ℓ ≤ i * ℓ := Nat.mul_le_mul_right ℓ hqle
      have hcomm : ℓ * q = q * ℓ := mul_comm ℓ q
      omega
    rw [← Finset.sum_filter_of_ne (p := fun ij => ℓ ∣ ij.2)]
    · refine Finset.sum_bij (fun ij _ => ij.1 / ℓ) ?_ ?_ ?_ ?_
      · intro ij hij
        have ⟨ha, hd⟩ := Finset.mem_filter.mp hij
        rw [Finset.mem_antidiagonal] at ha
        obtain ⟨q, hqle, _, ha1⟩ := hstep_dvd ij.1 ij.2 ha hd
        rw [Finset.mem_range, ha1, Nat.mul_div_cancel _ hℓpos]
        omega
      · intro a ha b hb hab
        have ⟨haa, hda⟩ := Finset.mem_filter.mp ha
        have ⟨hbb, hdb⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_antidiagonal] at haa hbb
        obtain ⟨qa, hqale, ha2, ha1⟩ := hstep_dvd a.1 a.2 haa hda
        obtain ⟨qb, hqble, hb2, hb1⟩ := hstep_dvd b.1 b.2 hbb hdb
        rw [ha1, hb1, Nat.mul_div_cancel _ hℓpos, Nat.mul_div_cancel _ hℓpos] at hab
        have hqeq : qa = qb := by omega
        exact Prod.ext (by rw [ha1, hb1, hqeq]) (by rw [ha2, hb2, hqeq])
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(k * ℓ, (i - k) * ℓ), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_antidiagonal]
          refine ⟨?_, ⟨i - k, by ring⟩⟩
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        · exact Nat.mul_div_cancel k hℓpos
      · intro ij hij
        have ⟨ha, hd⟩ := Finset.mem_filter.mp hij
        rw [Finset.mem_antidiagonal] at ha
        obtain ⟨q, hqle, h2eq, h1eq⟩ := hstep_dvd ij.1 ij.2 ha hd
        have hdiv : ij.1 / ℓ = i - q := by rw [h1eq, Nat.mul_div_cancel _ hℓpos]
        have hsub : i - (i - q) = q := by omega
        rw [hdiv, hsub, ← h1eq, h2eq, hasseDeriv_pow_two_pow_mul m q E]
    · intro ij hij hne
      by_contra hnd
      exact hne (hzero ij hij hnd)
  have hsplit_sum :
      (∑ k ∈ Finset.range (i + 1), hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ) =
        M * (hasseDeriv i E) ^ ℓ +
        ∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, hasseDeriv_zero, LinearMap.id_apply, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [hprod, hsplit_sum] at h1
  have hDpow : (hasseD i J E) ^ ℓ =
      E ^ ℓ * (hasseDeriv i J) ^ ℓ + (hasseDeriv i E) ^ ℓ * J ^ ℓ := by
    unfold hasseD
    rw [add_pow_char_pow _ _ 2 m, mul_pow, mul_pow, mul_comm (J ^ ℓ)]
  rw [hDpow, h1, hloc]
  linear_combination
    CharTwo.two_eq_zero (R := F[X]) * (M * E ^ ℓ * (hasseDeriv i E) ^ ℓ)

theorem hasseD_degree_cap (M J E source : F[X]) (j i : ℕ)
    (hlin : ∀ n : ℕ, M.coeff n ≠ 0 → ∃ r : ℕ, n = 2 ^ r)
    (hloc : J ^ (2 ^ (j + 2)) = M * E ^ (2 ^ (j + 2)) + source) :
    4 * (2 ^ j * (hasseD i J E).natDegree) ≤ 8 * (2 ^ j * E.natDegree) + source.natDegree := by
  let ℓ := 2 ^ (j + 2)
  have hℓ : ℓ = 4 * 2 ^ j := by unfold ℓ; rw [pow_add]; ring
  have hid := hasseD_pow_locator_identity M J E source (j + 2) i hloc
  change (hasseD i J E) ^ ℓ = _ at hid
  have hdeg_lhs : ((hasseD i J E) ^ ℓ).natDegree = ℓ * (hasseD i J E).natDegree :=
    natDegree_pow _ _
  have hdeg1 : (E ^ ℓ * hasseDeriv (i * ℓ) source).natDegree ≤ ℓ * E.natDegree + source.natDegree := by
    calc (E ^ ℓ * hasseDeriv (i * ℓ) source).natDegree
        ≤ (E ^ ℓ).natDegree + (hasseDeriv (i * ℓ) source).natDegree := natDegree_mul_le
      _ ≤ ℓ * E.natDegree + source.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
  have hdeg2 : ((hasseDeriv i E) ^ ℓ * source).natDegree ≤ ℓ * E.natDegree + source.natDegree := by
    calc ((hasseDeriv i E) ^ ℓ * source).natDegree
        ≤ ((hasseDeriv i E) ^ ℓ).natDegree + source.natDegree := natDegree_mul_le
      _ = ℓ * (hasseDeriv i E).natDegree + source.natDegree := by rw [natDegree_pow]
      _ ≤ ℓ * E.natDegree + source.natDegree :=
          Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
  have hdeg_sum :
      (∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree ≤
        ℓ * E.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpos : 0 < k * ℓ := Nat.mul_pos (by omega) (by positivity)
    have hM0 := hasseDeriv_linearized_natDegree_le_zero M hlin (k * ℓ) hpos
    calc (hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree
        ≤ (hasseDeriv (k * ℓ) M).natDegree + ((hasseDeriv (i - k) E) ^ ℓ).natDegree := natDegree_mul_le
      _ ≤ 0 + ℓ * (hasseDeriv (i - k) E).natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right hM0 _
      _ ≤ ℓ * E.natDegree := by
          rw [zero_add]; exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
  have hdeg3 :
      (E ^ ℓ * ∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree ≤
        2 * (ℓ * E.natDegree) := by
    calc _ ≤ (E ^ ℓ).natDegree +
            (∑ k ∈ Finset.Icc 1 i, hasseDeriv (k * ℓ) M * (hasseDeriv (i - k) E) ^ ℓ).natDegree :=
          natDegree_mul_le
      _ ≤ ℓ * E.natDegree + ℓ * E.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_left hdeg_sum _
      _ = 2 * (ℓ * E.natDegree) := by ring
  have htot : ((hasseD i J E) ^ ℓ).natDegree ≤ 2 * (ℓ * E.natDegree) + source.natDegree := by
    rw [hid]
    refine (natDegree_add_le _ _).trans ?_
    have ha := (natDegree_add_le (E ^ ℓ * hasseDeriv (i * ℓ) source)
      ((hasseDeriv i E) ^ ℓ * source)).trans (max_le hdeg1 hdeg2)
    exact max_le (ha.trans (by omega)) (hdeg3.trans (by omega))
  rw [hdeg_lhs, hℓ] at htot
  have hl1 : 4 * (2 ^ j * (hasseD i J E).natDegree) = 4 * 2 ^ j * (hasseD i J E).natDegree := by ring
  have hl2 : 8 * (2 ^ j * E.natDegree) = 2 * (4 * 2 ^ j * E.natDegree) := by ring
  omega

/-! ## Section 3: Local polynomial expansions at `X - C x` in characteristic 2 -/

private lemma derivative_X_sub_C_pow_four_mul (x : F) (k : ℕ) (u : F[X]) :
    ((X - C x) ^ (4 * k) * u).derivative = (X - C x) ^ (4 * k) * u.derivative := by
  rw [derivative_mul, derivative_pow]
  have h4 : ((4 * k : ℕ) : F[X]) = 0 := by
    rw [CharP.cast_eq_zero_iff F[X] 2]
    exact ⟨2 * k, by ring⟩
  rw [map_natCast, h4, zero_mul, zero_mul, zero_mul, zero_add]

private lemma hasseDeriv_two_X_sub_C_pow_four_mul (x : F) (k : ℕ) (u : F[X]) :
    hasseDeriv 2 ((X - C x) ^ (4 * k) * u) = (X - C x) ^ (4 * k) * hasseDeriv 2 u := by
  have h4 : (X - C x) ^ (4 * k) = ((X - C x) ^ k) ^ (2 ^ 2) := by
    rw [← pow_mul]; congr 1; ring
  rw [hasseDeriv_mul]
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_false, or_self, not_false_eq_true, Finset.sum_singleton,
    hasseDeriv_zero, LinearMap.id_apply]
  have hz1 : hasseDeriv 1 ((X - C x) ^ (4 * k)) = 0 := by
    rw [h4]; exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
  have hz2 : hasseDeriv 2 ((X - C x) ^ (4 * k)) = 0 := by
    rw [h4]; exact hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) _
  rw [hz1, hz2, zero_mul, zero_mul, add_zero, add_zero]

omit [CharP F 2] in
private lemma hasseDeriv_two_X_sub_C (x : F) : hasseDeriv 2 (X - C x : F[X]) = 0 := by
  apply hasseDeriv_eq_zero_of_lt_natDegree
  rw [natDegree_X_sub_C]
  decide

omit [CharP F 2] in
private lemma hasseDeriv_two_X_sub_C_mul (x : F) (u : F[X]) :
    hasseDeriv 2 ((X - C x) * u) = u.derivative + (X - C x) * hasseDeriv 2 u := by
  rw [hasseDeriv_mul]
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_false, or_self, not_false_eq_true, Finset.sum_singleton,
    hasseDeriv_zero, LinearMap.id_apply, hasseDeriv_one, derivative_X_sub_C, one_mul,
    hasseDeriv_two_X_sub_C, zero_mul, zero_add, add_comm]

private lemma hasseDeriv_two_X_sub_C_sq (x : F) : hasseDeriv 2 ((X - C x : F[X]) ^ 2) = 1 := by
  have h := hasseDeriv_sq_even 1 (X - C x : F[X])
  simpa only [mul_one, hasseDeriv_one, derivative_X_sub_C, one_pow] using h

private lemma hasseDeriv_two_X_sub_C_sq_mul (x : F) (u : F[X]) :
    hasseDeriv 2 ((X - C x) ^ 2 * u) = u + (X - C x) ^ 2 * hasseDeriv 2 u := by
  rw [hasseDeriv_mul]
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_false, or_self, not_false_eq_true, Finset.sum_singleton,
    hasseDeriv_zero, LinearMap.id_apply, hasseDeriv_one, hasseDeriv_two_X_sub_C_sq, one_mul]
  have hd : ((X - C x : F[X]) ^ 2).derivative = 0 := by
    rw [derivative_pow, derivative_X_sub_C, mul_one, map_natCast]
    have h2 : ((2 : ℕ) : F[X]) = 0 := CharP.cast_eq_zero F[X] 2
    rw [h2, zero_mul]
  rw [hd, zero_mul, zero_add, add_comm]

private lemma hasseDeriv_two_X_sub_C_cube_mul (x : F) (u : F[X]) :
    hasseDeriv 2 ((X - C x) ^ 3 * u) =
      (X - C x) * u + (X - C x) ^ 2 * u.derivative + (X - C x) ^ 3 * hasseDeriv 2 u := by
  have h3 : (X - C x) ^ 3 * u = (X - C x) ^ 2 * ((X - C x) * u) := by ring
  rw [h3, hasseDeriv_two_X_sub_C_sq_mul, hasseDeriv_two_X_sub_C_mul]
  ring

omit [CharP F 2] in
private lemma dvd_derivative_of_pow_dvd (x : F) (m : ℕ) (p : F[X])
    (h : (X - C x) ^ m ∣ p) : (X - C x) ^ (m - 1) ∣ p.derivative := by
  rcases h with ⟨u, rfl⟩
  rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
  refine dvd_add ?_ ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

omit [CharP F 2] in
private lemma dvd_hasseDeriv_two_of_pow_dvd (x : F) (m : ℕ) (p : F[X])
    (h : (X - C x) ^ m ∣ p) : (X - C x) ^ (m - 2) ∣ hasseDeriv 2 p := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rcases h with ⟨u, rfl⟩
      have hfac : (X - C x) ^ (m + 2) * u = (X - C x) * ((X - C x) ^ (m + 1) * u) := by ring
      rw [hfac, hasseDeriv_two_X_sub_C_mul]
      refine dvd_add ?_ ?_
      · have hd := dvd_derivative_of_pow_dvd x (m + 1) ((X - C x) ^ (m + 1) * u) (dvd_mul_right _ _)
        exact (pow_dvd_pow _ (by omega)).trans hd
      · have hih := ih ((X - C x) ^ (m + 1) * u) (dvd_mul_right _ _)
        have hstep := mul_dvd_mul_left (X - C x) hih
        have hpow : (X - C x) ^ (m + 2 - 2) ∣ (X - C x) * (X - C x) ^ (m + 1 - 2) := by
          rw [← pow_succ']
          exact pow_dvd_pow _ (by omega)
        exact hpow.trans hstep

/-! ## Section 4: The 2nd-order Hasse expression `R` and local rules -/

noncomputable def hasseW (P Q : F[X]) : F[X] := (P * Q).derivative

noncomputable def hasseT (P Q : F[X]) : F[X] := hasseDeriv 2 P * Q + P * hasseDeriv 2 Q

noncomputable def hasseRNum (J E P Q : F[X]) : F[X] :=
  hasseD 1 J E * (hasseT P Q * J * P + hasseW P Q * (J.derivative * P + J * P.derivative)) +
    hasseD 2 J E * hasseW P Q * J * P

noncomputable def hasseR (J E P Q : F[X]) : FractionRing F[X] :=
  algebraMap F[X] (FractionRing F[X]) (hasseRNum J E P Q) /
    (algebraMap F[X] (FractionRing F[X]) J * algebraMap F[X] (FractionRing F[X]) P)

omit [CharP F 2] in
private lemma ι_ne_zero {p : F[X]} (hp : p ≠ 0) :
    (algebraMap F[X] (FractionRing F[X]) p) ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr hp

omit [CharP F 2] in
theorem hasseR_eq_formula (J E P Q : F[X]) (Jn : J ≠ 0) (Pn : P ≠ 0) :
    let ι := algebraMap F[X] (FractionRing F[X])
    hasseR J E P Q =
      ι (hasseD 1 J E) * (ι (hasseT P Q) + ι (hasseW P Q) * (ι J.derivative / ι J + ι P.derivative / ι P)) +
      ι (hasseD 2 J E) * ι (hasseW P Q) := by
  intro ι
  have hJn : ι J ≠ 0 := ι_ne_zero Jn
  have hPn : ι P ≠ 0 := ι_ne_zero Pn
  unfold hasseR hasseRNum
  simp only [map_add, map_mul]
  change (ι (hasseD 1 J E) * (ι (hasseT P Q) * ι J * ι P + ι (hasseW P Q) * (ι J.derivative * ι P + ι J * ι P.derivative)) +
      ι (hasseD 2 J E) * ι (hasseW P Q) * ι J * ι P) / (ι J * ι P) = _
  field_simp [hJn, hPn]

omit [CharP F 2] in
theorem hasseR_ne_zero_iff (J E P Q : F[X]) (Jn : J ≠ 0) (Pn : P ≠ 0) :
    hasseR J E P Q ≠ 0 ↔ hasseRNum J E P Q ≠ 0 := by
  unfold hasseR
  have hden : algebraMap F[X] (FractionRing F[X]) J * algebraMap F[X] (FractionRing F[X]) P ≠ 0 :=
    mul_ne_zero (ι_ne_zero Jn) (ι_ne_zero Pn)
  rw [div_ne_zero_iff]
  constructor
  · intro ⟨h, _⟩ hz
    exact h (by rw [hz, map_zero])
  · intro h
    exact ⟨ι_ne_zero h, hden⟩

theorem hasseW_even_mult (x : F) (P Q : F[X]) (Wn : hasseW P Q ≠ 0) :
    (hasseW P Q).rootMultiplicity x % 2 = 0 := by
  have hd : (hasseW P Q).derivative = 0 := by
    unfold hasseW
    ext n
    simp only [coeff_derivative, coeff_zero]
    have h2 : 2 ∣ (n + 1) * (n + 2) := (Nat.even_mul_succ_self (n + 1)).two_dvd
    have hz : (((n + 1) * (n + 2) : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F 2 _).mpr h2
    have hmul : ((n + 1 : ℕ) : F) * ((n + 2 : ℕ) : F) = 0 := by
      simpa only [Nat.cast_mul] using hz
    have hcast1 : ((n + 1 : ℕ) : F) + 1 = ((n + 2 : ℕ) : F) := by push_cast; ring
    have hcast2 : (n : F) + 1 = ((n + 1 : ℕ) : F) := by push_cast; ring
    rw [hcast1, hcast2, mul_assoc, mul_comm ((n + 2 : ℕ) : F), hmul, mul_zero]
  by_contra hne
  have hodd : (hasseW P Q).rootMultiplicity x % 2 = 1 := by omega
  exact ((derivative_local_orders x (hasseW P Q) Wn).1 hodd).1 hd

omit [CharP F 2] in
private lemma abs_sub_of_coprime (x : F) {P Q : F[X]} (Pn : P ≠ 0) (Qn : Q ≠ 0)
    (cop : IsCoprime P Q) :
    P.rootMultiplicity x = 0 ∨ Q.rootMultiplicity x = 0 := by
  by_contra h
  push Not at h
  have hP : X - C x ∣ P := by
    rw [← pow_one (X - C x), ← le_rootMultiplicity_iff Pn]; omega
  have hQ : X - C x ∣ Q := by
    rw [← pow_one (X - C x), ← le_rootMultiplicity_iff Qn]; omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)

omit [CharP F 2] in
private lemma abs_b_eq_add (x : F) {P Q : F[X]} (Pn : P ≠ 0) (Qn : Q ≠ 0)
    (cop : IsCoprime P Q) :
    |(P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)| =
      (P.rootMultiplicity x : ℤ) + (Q.rootMultiplicity x : ℤ) := by
  rcases abs_sub_of_coprime x Pn Qn cop with h | h
  · rw [h]; simp
  · rw [h]; simp

/-- Always `ord W - |b| ≥ -1`, and if `b` is even then `ord W - |b| ≥ 0`. -/
theorem hasse_log_local_bounds (x : F) {P Q : F[X]} (Pn : P ≠ 0) (Qn : Q ≠ 0)
    (cop : IsCoprime P Q) (Wn : hasseW P Q ≠ 0) :
    let b : ℤ := (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)
    ((-1 : ℤ) ≤ ((hasseW P Q).rootMultiplicity x : ℤ) - |b|) ∧
    (b % 2 = 0 → 0 ≤ ((hasseW P Q).rootMultiplicity x : ℤ) - |b|) := by
  intro b
  have habs := abs_b_eq_add x Pn Qn cop
  have hPQ := derivative_order_at_place x (P * Q) (mul_ne_zero Pn Qn) Wn
  rw [rootMultiplicity_mul (mul_ne_zero Pn Qn)] at hPQ
  have h1 : ((P.rootMultiplicity x + Q.rootMultiplicity x : ℕ) : ℤ) -
      ((P.rootMultiplicity x + Q.rootMultiplicity x : ℕ) : ℤ) % 2 ≤
      ((hasseW P Q).rootMultiplicity x : ℤ) := hPQ.1
  push_cast at h1
  dsimp only [b]
  rw [habs]
  refine ⟨by omega, ?_⟩
  intro hev
  have hev2 : ((P.rootMultiplicity x : ℤ) + (Q.rootMultiplicity x : ℤ)) % 2 = 0 := by omega
  omega

/-- Near-unit logarithmic bound (`terminal_log_near_even_6417`): at `b = 0`, `ord W ≥ ν - ν % 2`. -/
theorem hasse_log_near_even (x : F) {P Q : F[X]} (Wn : hasseW P Q ≠ 0) :
    let ν : ℤ := ((P + Q).rootMultiplicity x : ℤ)
    ν - ν % 2 ≤ ((hasseW P Q).rootMultiplicity x : ℤ) := by
  intro ν
  have hW_eq : hasseW P Q = (P + Q).derivative * Q + (P + Q) * Q.derivative := by
    unfold hasseW
    rw [derivative_mul, derivative_add]
    linear_combination -CharTwo.two_eq_zero (R := F[X]) * (Q * Q.derivative)
  have hdvd : (X - C x) ^ ((P + Q).rootMultiplicity x - 1) ∣ hasseW P Q := by
    rw [hW_eq]
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_derivative_of_pow_dvd x _ _ (pow_rootMultiplicity_dvd _ x)) _
    · exact dvd_mul_of_dvd_left
        ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd _ x)) _
  have hle : (P + Q).rootMultiplicity x - 1 ≤ (hasseW P Q).rootMultiplicity x :=
    (le_rootMultiplicity_iff Wn).mpr hdvd
  have hev := hasseW_even_mult x P Q Wn
  dsimp only [ν]
  omega

omit [CharP F 2] in
/-- Always `h = ord R - |b| ≥ -2`. -/
theorem hasse_h_always (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Rn : hasseR J E P Q ≠ 0) :
    let b : ℤ := (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)
    ((-2 : ℤ) ≤ ord x (hasseR J E P Q) - |b|) := by
  intro b
  have hnum_ne : hasseRNum J E P Q ≠ 0 := (hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
  have hord : ord x (hasseR J E P Q) =
      ((hasseRNum J E P Q).rootMultiplicity x : ℤ) -
        ((J.rootMultiplicity x : ℤ) + (P.rootMultiplicity x : ℤ)) := by
    unfold hasseR
    rw [← map_mul, ord_fraction x hnum_ne (mul_ne_zero Jn Pn),
      rootMultiplicity_mul (mul_ne_zero Jn Pn)]
    push_cast; ring
  have habs := abs_b_eq_add x Pn Qn cop
  let μ := J.rootMultiplicity x
  let p := P.rootMultiplicity x
  let q := Q.rootMultiplicity x
  have hJ : (X - C x) ^ μ ∣ J := pow_rootMultiplicity_dvd J x
  have hP : (X - C x) ^ p ∣ P := pow_rootMultiplicity_dvd P x
  have hQ : (X - C x) ^ q ∣ Q := pow_rootMultiplicity_dvd Q x
  have hPQ : (X - C x) ^ (p + q) ∣ P * Q := by rw [pow_add]; exact mul_dvd_mul hP hQ
  have hW : (X - C x) ^ (p + q - 1) ∣ hasseW P Q := dvd_derivative_of_pow_dvd x _ _ hPQ
  have hT : (X - C x) ^ (p + q - 2) ∣ hasseT P Q := by
    unfold hasseT
    refine dvd_add ?_ ?_
    · have h1 := mul_dvd_mul (dvd_hasseDeriv_two_of_pow_dvd x p P hP) hQ
      rw [← pow_add] at h1
      exact (pow_dvd_pow _ (by omega)).trans h1
    · have h2 := mul_dvd_mul hP (dvd_hasseDeriv_two_of_pow_dvd x q Q hQ)
      rw [← pow_add] at h2
      exact (pow_dvd_pow _ (by omega)).trans h2
  have hJP : (X - C x) ^ (μ + p) ∣ J * P := by rw [pow_add]; exact mul_dvd_mul hJ hP
  have hJP' : (X - C x) ^ (μ + p - 1) ∣ J.derivative * P + J * P.derivative := by
    rw [← derivative_mul]
    exact dvd_derivative_of_pow_dvd x _ _ hJP
  have hdvd_num : (X - C x) ^ (μ + 2 * p + q - 2) ∣ hasseRNum J E P Q := by
    unfold hasseRNum
    refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
    · have h1 := mul_dvd_mul hT hJP
      rw [← pow_add, ← mul_assoc] at h1
      exact (pow_dvd_pow _ (by omega)).trans h1
    · have h2 := mul_dvd_mul hW hJP'
      rw [← pow_add] at h2
      exact (pow_dvd_pow _ (by omega)).trans h2
    · have h3 : (X - C x) ^ ((p + q - 1) + (μ + p)) ∣ hasseW P Q * (J * P) := by
        rw [pow_add]; exact mul_dvd_mul hW hJP
      have h4 : (X - C x) ^ ((p + q - 1) + (μ + p)) ∣ hasseD 2 J E * hasseW P Q * J * P := by
        have := dvd_mul_of_dvd_right h3 (hasseD 2 J E)
        simpa only [mul_assoc] using this
      exact (pow_dvd_pow _ (by omega)).trans h4
  have hle := (le_rootMultiplicity_iff hnum_ne).mpr hdvd_num
  dsimp only [b]
  rw [hord, habs]
  dsimp only [μ, p, q] at hle
  omega

/-- When `4 ∣ b`, `h ≥ -1`, and if `J(x) ≠ 0` (`J.rootMultiplicity x = 0`), then `h ≥ 0`. -/
theorem hasse_h_four_dvd (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Rn : hasseR J E P Q ≠ 0)
    (h4 : 4 ∣ ((P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ))) :
    let b : ℤ := (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)
    ((-1 : ℤ) ≤ ord x (hasseR J E P Q) - |b|) ∧
    (J.rootMultiplicity x = 0 → 0 ≤ ord x (hasseR J E P Q) - |b|) := by
  intro b
  have hnum_ne : hasseRNum J E P Q ≠ 0 := (hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
  have hord : ord x (hasseR J E P Q) =
      ((hasseRNum J E P Q).rootMultiplicity x : ℤ) -
        ((J.rootMultiplicity x : ℤ) + (P.rootMultiplicity x : ℤ)) := by
    unfold hasseR
    rw [← map_mul, ord_fraction x hnum_ne (mul_ne_zero Jn Pn),
      rootMultiplicity_mul (mul_ne_zero Jn Pn)]
    push_cast; ring
  have habs := abs_b_eq_add x Pn Qn cop
  let μ := J.rootMultiplicity x
  let p := P.rootMultiplicity x
  let q := Q.rootMultiplicity x
  have h4p : 4 ∣ p ∧ 4 ∣ q := by
    rcases abs_sub_of_coprime x Pn Qn cop with hp0 | hq0
    · refine ⟨by dsimp only [p]; rw [hp0]; exact dvd_zero 4, ?_⟩
      dsimp only [p, q] at hp0 ⊢
      omega
    · refine ⟨?_, by dsimp only [q]; rw [hq0]; exact dvd_zero 4⟩
      dsimp only [p, q] at hq0 ⊢
      omega
  obtain ⟨kp, hkp⟩ := h4p.1
  obtain ⟨kq, hkq⟩ := h4p.2
  obtain ⟨U, hPU⟩ : (X - C x) ^ p ∣ P := pow_rootMultiplicity_dvd P x
  obtain ⟨V, hQV⟩ : (X - C x) ^ q ∣ Q := pow_rootMultiplicity_dvd Q x
  have hP' : (X - C x) ^ p ∣ P.derivative := by
    rw [hPU, hkp, derivative_X_sub_C_pow_four_mul]; exact dvd_mul_right _ _
  have hQ' : (X - C x) ^ q ∣ Q.derivative := by
    rw [hQV, hkq, derivative_X_sub_C_pow_four_mul]; exact dvd_mul_right _ _
  have hP2 : (X - C x) ^ p ∣ hasseDeriv 2 P := by
    rw [hPU, hkp, hasseDeriv_two_X_sub_C_pow_four_mul]; exact dvd_mul_right _ _
  have hQ2 : (X - C x) ^ q ∣ hasseDeriv 2 Q := by
    rw [hQV, hkq, hasseDeriv_two_X_sub_C_pow_four_mul]; exact dvd_mul_right _ _
  have hP : (X - C x) ^ p ∣ P := ⟨U, hPU⟩
  have hQ : (X - C x) ^ q ∣ Q := ⟨V, hQV⟩
  have hW : (X - C x) ^ (p + q) ∣ hasseW P Q := by
    unfold hasseW; rw [derivative_mul, pow_add]
    exact dvd_add (mul_dvd_mul hP' hQ) (mul_dvd_mul hP hQ')
  have hT : (X - C x) ^ (p + q) ∣ hasseT P Q := by
    unfold hasseT; rw [pow_add]
    exact dvd_add (mul_dvd_mul hP2 hQ) (mul_dvd_mul hP hQ2)
  have hJ : (X - C x) ^ μ ∣ J := pow_rootMultiplicity_dvd J x
  have hJP : (X - C x) ^ (μ + p) ∣ J * P := by rw [pow_add]; exact mul_dvd_mul hJ hP
  have hJ'P : (X - C x) ^ (μ - 1 + p) ∣ J.derivative * P := by
    rw [pow_add]; exact mul_dvd_mul (dvd_derivative_of_pow_dvd x μ J hJ) hP
  have hJP' : (X - C x) ^ (μ + p) ∣ J * P.derivative := by
    rw [pow_add]; exact mul_dvd_mul hJ hP'
  have hdvd_gen : (X - C x) ^ (μ - 1 + 2 * p + q) ∣ hasseRNum J E P Q := by
    unfold hasseRNum
    refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
    · have h1 := mul_dvd_mul hT hJP
      rw [← pow_add, ← mul_assoc] at h1
      exact (pow_dvd_pow _ (by omega)).trans h1
    · have h2 := mul_dvd_mul hW (dvd_add hJ'P ((pow_dvd_pow _ (by omega)).trans hJP'))
      rw [← pow_add] at h2
      exact (pow_dvd_pow _ (by omega)).trans h2
    · have h3 : (X - C x) ^ ((p + q) + (μ + p)) ∣ hasseW P Q * (J * P) := by
        rw [pow_add]; exact mul_dvd_mul hW hJP
      have h4' : (X - C x) ^ ((p + q) + (μ + p)) ∣ hasseD 2 J E * hasseW P Q * J * P := by
        have := dvd_mul_of_dvd_right h3 (hasseD 2 J E)
        simpa only [mul_assoc] using this
      exact (pow_dvd_pow _ (by omega)).trans h4'
  have hle_gen := (le_rootMultiplicity_iff hnum_ne).mpr hdvd_gen
  dsimp only [b]
  refine ⟨?_, ?_⟩
  · rw [hord, habs]; dsimp only [μ, p, q] at hle_gen; omega
  · intro hμ0
    have hdvd0 : (X - C x) ^ (2 * p + q) ∣ hasseRNum J E P Q := by
      unfold hasseRNum
      refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
      · have h1 := mul_dvd_mul hT hP
        rw [← pow_add] at h1
        have h1' : (X - C x) ^ (p + q + p) ∣ hasseT P Q * J * P := by
          rw [mul_right_comm]; exact dvd_mul_of_dvd_left h1 J
        exact (pow_dvd_pow _ (by omega)).trans h1'
      · have h2 : (X - C x) ^ p ∣ J.derivative * P + J * P.derivative :=
          dvd_add (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_right hP' _)
        have h2' := mul_dvd_mul hW h2
        rw [← pow_add] at h2'
        exact (pow_dvd_pow _ (by omega)).trans h2'
      · have h3 : (X - C x) ^ (p + q + p) ∣ hasseD 2 J E * hasseW P Q * J * P := by
          have := mul_dvd_mul hW hP
          rw [← pow_add] at this
          have h3' := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this J) (hasseD 2 J E)
          simpa only [mul_assoc, mul_left_comm, mul_comm] using h3'
        exact (pow_dvd_pow _ (by omega)).trans h3
    have hle0 := (le_rootMultiplicity_iff hnum_ne).mpr hdvd0
    rw [hord, habs]
    dsimp only [μ, p, q] at hle0 hμ0 ⊢
    omega

/-- **Crown-jewel multiplicity-five cancellation**:
At a simple zero of `J` (`μ = 1`), for `b > 0` with `b ≡ 1 mod 4`,
the leading coefficient at order `b - 1` cancels in characteristic 2, giving `h ≥ 0`. -/
theorem hasse_h_simple_J_mod1 (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Rn : hasseR J E P Q ≠ 0)
    (hJ1 : J.rootMultiplicity x = 1)
    (hb_pos : 0 < (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ))
    (hb_mod1 : ((P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)) % 4 = 1) :
    0 ≤ ord x (hasseR J E P Q) -
      |(P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)| := by
  have hnum_ne : hasseRNum J E P Q ≠ 0 := (hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
  have hq0 : Q.rootMultiplicity x = 0 := by
    rcases abs_sub_of_coprime x Pn Qn cop with hp0 | hq0
    · omega
    · exact hq0
  have hp_mod : P.rootMultiplicity x % 4 = 1 := by omega
  let k := P.rootMultiplicity x / 4
  have hp_eq : P.rootMultiplicity x = 4 * k + 1 := by omega
  set π : F[X] := X - C x
  have hπ_d : π.derivative = 1 := derivative_X_sub_C x
  have hπ_4d : ∀ u : F[X], (π ^ (4 * k) * u).derivative = π ^ (4 * k) * u.derivative :=
    derivative_X_sub_C_pow_four_mul x k
  have hπ_4h : ∀ u : F[X], hasseDeriv 2 (π ^ (4 * k) * u) = π ^ (4 * k) * hasseDeriv 2 u :=
    hasseDeriv_two_X_sub_C_pow_four_mul x k
  have hπ_1h : ∀ u : F[X], hasseDeriv 2 (π * u) = u.derivative + π * hasseDeriv 2 u :=
    hasseDeriv_two_X_sub_C_mul x
  obtain ⟨J₀, hJ_eq⟩ : π ∣ J := by
    have := pow_rootMultiplicity_dvd J x; rwa [hJ1, pow_one] at this
  obtain ⟨P₀, hP_eq⟩ : π ^ (4 * k + 1) ∣ P := by
    have := pow_rootMultiplicity_dvd P x; rwa [hp_eq] at this
  have hP_fact : P = π ^ (4 * k) * (π * P₀) := by rw [hP_eq]; ring
  have hJ' : J.derivative = J₀ + π * J₀.derivative := by
    rw [hJ_eq, derivative_mul, hπ_d, one_mul]
  have hJ2 : hasseDeriv 2 J = J₀.derivative + π * hasseDeriv 2 J₀ := by
    rw [hJ_eq, hπ_1h]
  have hP' : P.derivative = π ^ (4 * k) * (P₀ + π * P₀.derivative) := by
    rw [hP_fact, hπ_4d, derivative_mul, hπ_d, one_mul]
  have hP2 : hasseDeriv 2 P = π ^ (4 * k) * (P₀.derivative + π * hasseDeriv 2 P₀) := by
    rw [hP_fact, hπ_4h, hπ_1h]
  have hD1 : hasseD 1 J E = E * J₀ + π * (E * J₀.derivative + J₀ * E.derivative) := by
    unfold hasseD; rw [hasseDeriv_one, hJ', hJ_eq]; ring
  have hD2 : hasseD 2 J E = E * J₀.derivative + π * (E * hasseDeriv 2 J₀ + J₀ * hasseDeriv 2 E) := by
    unfold hasseD; rw [hJ2, hJ_eq]; ring
  have hW : hasseW P Q = π ^ (4 * k) * (P₀ * Q + π * (P₀.derivative * Q + P₀ * Q.derivative)) := by
    unfold hasseW; rw [derivative_mul, hP', hP_fact]; ring
  have hT : hasseT P Q = π ^ (4 * k) * (P₀.derivative * Q + π * (hasseDeriv 2 P₀ * Q + P₀ * hasseDeriv 2 Q)) := by
    unfold hasseT; rw [hP2, hP_fact]; ring
  have hJP_sum : J.derivative * P + J * P.derivative =
      π ^ (4 * k + 2) * (J₀.derivative * P₀ + J₀ * P₀.derivative) := by
    rw [hJ', hP', hJ_eq, hP_fact]
    linear_combination CharTwo.two_eq_zero (R := F[X]) * (π ^ (4 * k + 1) * J₀ * P₀)
  have hJP : J * P = π ^ (4 * k + 2) * (J₀ * P₀) := by
    rw [hJ_eq, hP_fact]; ring
  let A1 := E * J₀.derivative + J₀ * E.derivative
  let A2 := E * hasseDeriv 2 J₀ + J₀ * hasseDeriv 2 E
  let Bw := P₀.derivative * Q + P₀ * Q.derivative
  let Bt := hasseDeriv 2 P₀ * Q + P₀ * hasseDeriv 2 Q
  let Cjp := J₀.derivative * P₀ + J₀ * P₀.derivative
  have hR_factor : hasseRNum J E P Q =
      π ^ (8 * k + 3) * (
        (E * J₀) * (Bt * (J₀ * P₀) + Bw * Cjp) +
        A1 * ((P₀.derivative * Q + π * Bt) * (J₀ * P₀) + (P₀ * Q + π * Bw) * Cjp) +
        (E * J₀.derivative) * (Bw * (J₀ * P₀)) +
        A2 * ((P₀ * Q + π * Bw) * (J₀ * P₀))) := by
    unfold hasseRNum
    rw [mul_assoc (hasseT P Q) J P, mul_assoc (hasseD 2 J E * hasseW P Q) J P,
      hD1, hD2, hW, hT, hJP_sum, hJP]
    dsimp only [A1, A2, Bw, Bt, Cjp]
    linear_combination
      CharTwo.two_eq_zero (R := F[X]) *
        (π ^ (8 * k + 2) * (E * J₀ ^ 2 * P₀ * P₀.derivative * Q +
          E * J₀ * J₀.derivative * P₀ ^ 2 * Q))
  have hdvd : π ^ (8 * k + 3) ∣ hasseRNum J E P Q := ⟨_, hR_factor⟩
  have hle : 8 * k + 3 ≤ (hasseRNum J E P Q).rootMultiplicity x :=
    (le_rootMultiplicity_iff hnum_ne).mpr hdvd
  have hord : ord x (hasseR J E P Q) =
      ((hasseRNum J E P Q).rootMultiplicity x : ℤ) -
        ((J.rootMultiplicity x : ℤ) + (P.rootMultiplicity x : ℤ)) := by
    unfold hasseR
    rw [← map_mul, ord_fraction x hnum_ne (mul_ne_zero Jn Pn),
      rootMultiplicity_mul (mul_ne_zero Jn Pn)]
    push_cast; ring
  have habs := abs_b_eq_add x Pn Qn cop
  rw [hord, habs, hJ1, hq0, hp_eq]
  omega

/-- At a simple zero of `J` (`μ = 1`, `E(x) ≠ 0`), positive `b ≡ 2, 3 mod 4` forces `R ≠ 0`. -/
theorem hasse_R_ne_zero_simple_J_mod23 (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (En : E ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (hJ1 : J.rootMultiplicity x = 1) (hE0 : E.rootMultiplicity x = 0)
    (hb_pos : 0 < (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ))
    (hb_mod : ((P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)) % 4 = 2 ∨
              ((P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)) % 4 = 3) :
    hasseR J E P Q ≠ 0 := by
  rw [hasseR_ne_zero_iff J E P Q Jn Pn]
  have hq0 : Q.rootMultiplicity x = 0 := by
    rcases abs_sub_of_coprime x Pn Qn cop with hp0 | hq0
    · omega
    · exact hq0
  set π : F[X] := X - C x
  have hπ_ne : π ≠ 0 := X_sub_C_ne_zero x
  have hπ_d : π.derivative = 1 := derivative_X_sub_C x
  have hπ_eval : π.eval x = 0 := by simp [π]
  obtain ⟨J₀, hJ_eq, hJ₀_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
  rw [hJ1, pow_one] at hJ_eq
  have hJ₀_eval : J₀.eval x ≠ 0 := fun h => hJ₀_ndvd (dvd_iff_isRoot.mpr h)
  have hE_eval : E.eval x ≠ 0 := fun h => by
    have : 1 ≤ E.rootMultiplicity x :=
      (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
    omega
  have hQ_eval : Q.eval x ≠ 0 := fun h => by
    have : 1 ≤ Q.rootMultiplicity x :=
      (le_rootMultiplicity_iff Qn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
    omega
  obtain ⟨P₀, hP_eq, hP₀_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
  have hP₀_eval : P₀.eval x ≠ 0 := fun h => hP₀_ndvd (dvd_iff_isRoot.mpr h)
  have hlead_ne : (E * J₀ ^ 2 * P₀ ^ 2 * Q).eval x ≠ 0 := by
    simp only [eval_mul, eval_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hE_eval (pow_ne_zero 2 hJ₀_eval))
      (pow_ne_zero 2 hP₀_eval)) hQ_eval
  have hJ' : J.derivative = J₀ + π * J₀.derivative := by
    rw [hJ_eq, derivative_mul, hπ_d, one_mul]
  have hD1 : hasseD 1 J E = E * J₀ + π * (E * J₀.derivative + J₀ * E.derivative) := by
    unfold hasseD; rw [hasseDeriv_one, hJ', hJ_eq]; ring
  let k := P.rootMultiplicity x / 4
  have hπ_4d : ∀ u : F[X], (π ^ (4 * k) * u).derivative = π ^ (4 * k) * u.derivative :=
    derivative_X_sub_C_pow_four_mul x k
  have hπ_4h : ∀ u : F[X], hasseDeriv 2 (π ^ (4 * k) * u) = π ^ (4 * k) * hasseDeriv 2 u :=
    hasseDeriv_two_X_sub_C_pow_four_mul x k
  rcases hb_mod with hmod2 | hmod3
  · have hp_eq : P.rootMultiplicity x = 4 * k + 2 := by omega
    rw [hp_eq] at hP_eq
    have hP_fact : P = π ^ (4 * k) * (π ^ 2 * P₀) := by rw [hP_eq]; ring
    have hP' : P.derivative = π ^ (4 * k + 2) * P₀.derivative := by
      rw [hP_fact, hπ_4d, derivative_mul, derivative_pow, hπ_d, mul_one, map_natCast]
      have h2 : ((2 : ℕ) : F[X]) = 0 := CharP.cast_eq_zero F[X] 2
      rw [h2, zero_mul, zero_mul, zero_add]
      ring
    have hP2 : hasseDeriv 2 P = π ^ (4 * k) * (P₀ + π ^ 2 * hasseDeriv 2 P₀) := by
      rw [hP_fact, hπ_4h, hasseDeriv_two_X_sub_C_sq_mul]
    have hW : hasseW P Q = π ^ (4 * k + 2) * (P₀.derivative * Q + P₀ * Q.derivative) := by
      unfold hasseW; rw [derivative_mul, hP', hP_fact]; ring
    have hT : hasseT P Q = π ^ (4 * k) * (P₀ * Q + π ^ 2 * (hasseDeriv 2 P₀ * Q + P₀ * hasseDeriv 2 Q)) := by
      unfold hasseT; rw [hP2, hP_fact]; ring
    have hJP : J * P = π ^ (4 * k + 3) * (J₀ * P₀) := by rw [hJ_eq, hP_fact]; ring
    have hJP_sum : J.derivative * P + J * P.derivative =
        π ^ (4 * k + 2) * (J₀ * P₀ + π * (J₀.derivative * P₀ + J₀ * P₀.derivative)) := by
      rw [hJ', hP', hJ_eq, hP_fact]; ring
    let A1 := E * J₀.derivative + J₀ * E.derivative
    let Bw := P₀.derivative * Q + P₀ * Q.derivative
    let Bt := hasseDeriv 2 P₀ * Q + P₀ * hasseDeriv 2 Q
    let Cjp := J₀.derivative * P₀ + J₀ * P₀.derivative
    let rest :=
      (E * J₀) * (π * Bt * (J₀ * P₀)) +
      A1 * ((P₀ * Q + π ^ 2 * Bt) * (J₀ * P₀)) +
      (E * J₀ + π * A1) * (Bw * (J₀ * P₀ + π * Cjp)) +
      π * (hasseD 2 J E * Bw * (J₀ * P₀))
    have hR : hasseRNum J E P Q = π ^ (8 * k + 3) * (E * J₀ ^ 2 * P₀ ^ 2 * Q + π * rest) := by
      unfold hasseRNum
      rw [hD1, hT, hW, hJP_sum, mul_assoc (π ^ (4 * k) * _), mul_assoc (hasseD 2 J E * _), hJP]
      dsimp only [rest, A1, Bw, Bt, Cjp]
      ring
    intro hzero
    rw [hR] at hzero
    have hfac := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hπ_ne)
    have hev := congrArg (Polynomial.eval x) hfac
    rw [eval_add, eval_mul (p := π), hπ_eval, zero_mul, add_zero, eval_zero] at hev
    exact hlead_ne hev
  · have hp_eq : P.rootMultiplicity x = 4 * k + 3 := by omega
    rw [hp_eq] at hP_eq
    have hP_fact : P = π ^ (4 * k) * (π ^ 3 * P₀) := by rw [hP_eq]; ring
    have hP' : P.derivative = π ^ (4 * k + 2) * (P₀ + π * P₀.derivative) := by
      rw [hP_fact, hπ_4d, derivative_mul, derivative_pow, hπ_d, mul_one, map_natCast]
      have h3 : ((3 : ℕ) : F[X]) = 1 := by
        have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
        push_cast; linear_combination h2
      rw [h3, one_mul]
      ring
    have hP2 : hasseDeriv 2 P = π ^ (4 * k + 1) * (P₀ + π * P₀.derivative + π ^ 2 * hasseDeriv 2 P₀) := by
      rw [hP_fact, hπ_4h, hasseDeriv_two_X_sub_C_cube_mul]
      ring
    have hW : hasseW P Q = π ^ (4 * k + 2) * (P₀ * Q + π * (P₀.derivative * Q + P₀ * Q.derivative)) := by
      unfold hasseW; rw [derivative_mul, hP', hP_fact]; ring
    have hT : hasseT P Q = π ^ (4 * k + 1) *
        (P₀ * Q + π * (P₀.derivative * Q + π * (hasseDeriv 2 P₀ * Q + P₀ * hasseDeriv 2 Q))) := by
      unfold hasseT; rw [hP2, hP_fact]; ring
    have hJP : J * P = π ^ (4 * k + 4) * (J₀ * P₀) := by rw [hJ_eq, hP_fact]; ring
    have hJP_sum : J.derivative * P + J * P.derivative =
        π ^ (4 * k + 4) * (J₀.derivative * P₀ + J₀ * P₀.derivative) := by
      rw [hJ', hP', hJ_eq, hP_fact]
      linear_combination CharTwo.two_eq_zero (R := F[X]) * (π ^ (4 * k + 3) * J₀ * P₀)
    let A1 := E * J₀.derivative + J₀ * E.derivative
    let Bw := P₀.derivative * Q + P₀ * Q.derivative
    let Bt := hasseDeriv 2 P₀ * Q + P₀ * hasseDeriv 2 Q
    let Cjp := J₀.derivative * P₀ + J₀ * P₀.derivative
    let rest :=
      (E * J₀) * ((P₀.derivative * Q + π * Bt) * (J₀ * P₀)) +
      A1 * ((P₀ * Q + π * (P₀.derivative * Q + π * Bt)) * (J₀ * P₀)) +
      (E * J₀ + π * A1) * ((P₀ * Q + π * Bw) * Cjp) +
      hasseD 2 J E * (P₀ * Q + π * Bw) * (J₀ * P₀)
    have hR : hasseRNum J E P Q = π ^ (8 * k + 5) * (E * J₀ ^ 2 * P₀ ^ 2 * Q + π * rest) := by
      unfold hasseRNum
      rw [hD1, hT, hW, hJP_sum, mul_assoc (π ^ (4 * k + 1) * _), mul_assoc (hasseD 2 J E * _), hJP]
      dsimp only [rest, A1, Bw, Bt, Cjp]
      ring
    intro hzero
    rw [hR] at hzero
    have hfac := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hπ_ne)
    have hev := congrArg (Polynomial.eval x) hfac
    rw [eval_add, eval_mul (p := π), hπ_eval, zero_mul, add_zero, eval_zero] at hev
    exact hlead_ne hev

/-- Near-unit rules for `h` at `b = 0` (`P(x) ≠ 0`, `Q(x) ≠ 0`) with `ν = (P + Q).rootMultiplicity x`:
* If `ν ≥ 1`, then `h ≥ ν - 2`.
* If `ν ≥ 4`, then `π^4 ∣ W` and `π^4 ∣ T`, so `h ≥ 3`. -/
theorem hasse_h_near_nu (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Rn : hasseR J E P Q ≠ 0)
    (hb0 : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0) :
    let ν := (P + Q).rootMultiplicity x
    (1 ≤ ν → (ν : ℤ) - 2 ≤ ord x (hasseR J E P Q)) ∧
    (4 ≤ ν → 3 ≤ ord x (hasseR J E P Q)) := by
  intro ν
  have hnum_ne : hasseRNum J E P Q ≠ 0 := (hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
  have hpq0 : P.rootMultiplicity x = 0 ∧ Q.rootMultiplicity x = 0 := by
    rcases abs_sub_of_coprime x Pn Qn cop with hp0 | hq0 <;> exact ⟨by omega, by omega⟩
  have hord : ord x (hasseR J E P Q) =
      ((hasseRNum J E P Q).rootMultiplicity x : ℤ) - (J.rootMultiplicity x : ℤ) := by
    unfold hasseR
    rw [← map_mul, ord_fraction x hnum_ne (mul_ne_zero Jn Pn),
      rootMultiplicity_mul (mul_ne_zero Jn Pn), hpq0.1]
    push_cast; ring
  have hW_eq : hasseW P Q = (P + Q).derivative * Q + (P + Q) * Q.derivative := by
    unfold hasseW; rw [derivative_mul, derivative_add]
    linear_combination -CharTwo.two_eq_zero (R := F[X]) * (Q * Q.derivative)
  have hT_eq : hasseT P Q = hasseDeriv 2 (P + Q) * Q + (P + Q) * hasseDeriv 2 Q := by
    unfold hasseT; rw [map_add]
    linear_combination -CharTwo.two_eq_zero (R := F[X]) * (Q * hasseDeriv 2 Q)
  let μ := J.rootMultiplicity x
  have hJ : (X - C x) ^ μ ∣ J := pow_rootMultiplicity_dvd J x
  have hJ' : (X - C x) ^ (μ - 1) ∣ J.derivative := dvd_derivative_of_pow_dvd x μ J hJ
  have hS : (X - C x) ^ ν ∣ P + Q := pow_rootMultiplicity_dvd (P + Q) x
  constructor
  · intro hν1
    have hW : (X - C x) ^ (ν - 1) ∣ hasseW P Q := by
      rw [hW_eq]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_derivative_of_pow_dvd x ν (P + Q) hS) _)
        (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hS) _)
    have hT : (X - C x) ^ (ν - 2) ∣ hasseT P Q := by
      rw [hT_eq]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_hasseDeriv_two_of_pow_dvd x ν (P + Q) hS) _)
        (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 2)).trans hS) _)
    have hdvd : (X - C x) ^ (μ + ν - 2) ∣ hasseRNum J E P Q := by
      unfold hasseRNum
      refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
      · have h1 := dvd_mul_of_dvd_left (mul_dvd_mul hT hJ) P
        rw [← pow_add] at h1
        exact (pow_dvd_pow _ (by omega)).trans h1
      · have h2 : (X - C x) ^ (μ - 1) ∣ J.derivative * P + J * P.derivative :=
          dvd_add (dvd_mul_of_dvd_left hJ' _)
            (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
        have h2' := mul_dvd_mul hW h2
        rw [← pow_add] at h2'
        exact (pow_dvd_pow _ (by omega)).trans h2'
      · have h3 : (X - C x) ^ ((ν - 1) + μ) ∣ hasseW P Q * J := by
          rw [pow_add]; exact mul_dvd_mul hW hJ
        have h4 : (X - C x) ^ ((ν - 1) + μ) ∣ hasseD 2 J E * hasseW P Q * J * P := by
          have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P
          simpa only [mul_assoc] using this
        exact (pow_dvd_pow _ (by omega)).trans h4
    have hle := (le_rootMultiplicity_iff hnum_ne).mpr hdvd
    rw [hord]; dsimp only [μ, ν] at hle ⊢; omega
  · intro hν4
    obtain ⟨U, hU⟩ : (X - C x) ^ 4 ∣ P + Q := (pow_dvd_pow _ hν4).trans hS
    have hS' : (X - C x) ^ 4 ∣ (P + Q).derivative := by
      rw [hU, show (4 : ℕ) = 4 * 1 by decide, derivative_X_sub_C_pow_four_mul]
      exact dvd_mul_right _ _
    have hS2 : (X - C x) ^ 4 ∣ hasseDeriv 2 (P + Q) := by
      rw [hU, show (4 : ℕ) = 4 * 1 by decide, hasseDeriv_two_X_sub_C_pow_four_mul]
      exact dvd_mul_right _ _
    have hW4 : (X - C x) ^ 4 ∣ hasseW P Q := by
      rw [hW_eq]
      exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U, hU⟩ _)
    have hT4 : (X - C x) ^ 4 ∣ hasseT P Q := by
      rw [hT_eq]
      exact dvd_add (dvd_mul_of_dvd_left hS2 _) (dvd_mul_of_dvd_left ⟨U, hU⟩ _)
    have hdvd : (X - C x) ^ (μ + 3) ∣ hasseRNum J E P Q := by
      unfold hasseRNum
      refine dvd_add (dvd_mul_of_dvd_right (dvd_add ?_ ?_) _) ?_
      · have h1 := dvd_mul_of_dvd_left (mul_dvd_mul hT4 hJ) P
        rw [← pow_add] at h1
        exact (pow_dvd_pow _ (by omega)).trans h1
      · have h2 : (X - C x) ^ (μ - 1) ∣ J.derivative * P + J * P.derivative :=
          dvd_add (dvd_mul_of_dvd_left hJ' _)
            (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hJ) _)
        have h2' := mul_dvd_mul hW4 h2
        rw [← pow_add] at h2'
        exact (pow_dvd_pow _ (by omega)).trans h2'
      · have h3 : (X - C x) ^ (4 + μ) ∣ hasseW P Q * J := by
          rw [pow_add]; exact mul_dvd_mul hW4 hJ
        have h4 : (X - C x) ^ (4 + μ) ∣ hasseD 2 J E * hasseW P Q * J * P := by
          have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 (hasseD 2 J E)) P
          simpa only [mul_assoc] using this
        exact (pow_dvd_pow _ (by omega)).trans h4
    have hle := (le_rootMultiplicity_iff hnum_ne).mpr hdvd
    rw [hord]; dsimp only [μ] at hle ⊢; omega

/-- Branch II (`R = 0`) at a simple zero of `J` (`μ = 1`, `E(x) ≠ 0`) with `b = 0`:
* If `ν ≥ 1`, then `ord W ≥ 2`.
* If `ν ≥ 4`, then `ord W ≥ 6`. -/
theorem hasse_zero_R_simple_J_near (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (En : E ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Wn : hasseW P Q ≠ 0) (Rz : hasseR J E P Q = 0)
    (hJ1 : J.rootMultiplicity x = 1) (hE0 : E.rootMultiplicity x = 0)
    (hb0 : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0) :
    let ν := (P + Q).rootMultiplicity x
    (1 ≤ ν → 2 ≤ ((hasseW P Q).rootMultiplicity x : ℤ)) ∧
    (4 ≤ ν → 6 ≤ ((hasseW P Q).rootMultiplicity x : ℤ)) := by
  intro ν
  have hnum_zero : hasseRNum J E P Q = 0 := by
    by_contra hne
    exact (hasseR_ne_zero_iff J E P Q Jn Pn).mpr hne Rz
  have hpq0 : P.rootMultiplicity x = 0 ∧ Q.rootMultiplicity x = 0 := by
    rcases abs_sub_of_coprime x Pn Qn cop with hp0 | hq0 <;> exact ⟨by omega, by omega⟩
  set π : F[X] := X - C x
  have hπ_ne : π ≠ 0 := X_sub_C_ne_zero x
  have hπ_d : π.derivative = 1 := derivative_X_sub_C x
  have hπ_eval : π.eval x = 0 := by simp [π]
  obtain ⟨J₀, hJ_eq, hJ₀_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd J Jn x
  rw [hJ1, pow_one] at hJ_eq
  have hJ₀_eval : J₀.eval x ≠ 0 := fun h => hJ₀_ndvd (dvd_iff_isRoot.mpr h)
  have hE_eval : E.eval x ≠ 0 := fun h => by
    have : 1 ≤ E.rootMultiplicity x :=
      (le_rootMultiplicity_iff En).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
    omega
  have hP_eval : P.eval x ≠ 0 := fun h => by
    have : 1 ≤ P.rootMultiplicity x :=
      (le_rootMultiplicity_iff Pn).mpr (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
    omega
  have hJ' : J.derivative = J₀ + π * J₀.derivative := by
    rw [hJ_eq, derivative_mul, hπ_d, one_mul]
  have hD1 : hasseD 1 J E = E * J₀ + π * (E * J₀.derivative + J₀ * E.derivative) := by
    unfold hasseD; rw [hasseDeriv_one, hJ', hJ_eq]; ring
  let A1 := E * J₀.derivative + J₀ * E.derivative
  have hstep : ∀ m : ℕ, π ^ m ∣ hasseT P Q → π ^ m ∣ hasseW P Q → π ^ (m + 1) ∣ hasseW P Q := by
    intro m hTm hWm
    obtain ⟨W₀, hW_eq⟩ := hWm
    obtain ⟨T₀, hT_eq⟩ := hTm
    have hsplit : hasseRNum J E P Q =
        π ^ m * (E * J₀ ^ 2 * P * W₀ +
          π * ((E * J₀ + π * A1) * (T₀ * J₀ * P + W₀ * (J₀.derivative * P + J₀ * P.derivative)) +
            A1 * (W₀ * J₀ * P) + hasseD 2 J E * W₀ * J₀ * P)) := by
      unfold hasseRNum
      rw [hD1, hW_eq, hT_eq, hJ']
      conv_lhs =>
        arg 1; arg 2; arg 1; arg 1; arg 2
        rw [hJ_eq]
      conv_lhs =>
        arg 1; arg 2; arg 2; arg 2; arg 2; arg 1
        rw [hJ_eq]
      conv_lhs =>
        arg 2; arg 1; arg 2
        rw [hJ_eq]
      dsimp only [A1]
      ring
    rw [hnum_zero] at hsplit
    have hfac := (mul_eq_zero.mp hsplit.symm).resolve_left (pow_ne_zero m hπ_ne)
    have hev := congrArg (Polynomial.eval x) hfac
    rw [eval_add, eval_mul (p := π), hπ_eval, zero_mul, add_zero, eval_zero] at hev
    have hW₀_eval : W₀.eval x = 0 := by
      rw [eval_mul] at hev
      rcases mul_eq_zero.mp hev with h1 | h2
      · exfalso
        simp only [eval_mul, eval_pow] at h1
        exact mul_ne_zero (mul_ne_zero hE_eval (pow_ne_zero 2 hJ₀_eval)) hP_eval h1
      · exact h2
    obtain ⟨W₁, hW₁⟩ := dvd_iff_isRoot.mpr hW₀_eval
    refine ⟨W₁, ?_⟩
    rw [hW_eq, hW₁]; ring
  have hevW := hasseW_even_mult x P Q Wn
  constructor
  · intro _
    have h1 : π ^ 1 ∣ hasseW P Q := hstep 0 (by simp) (by simp)
    have hle : 1 ≤ (hasseW P Q).rootMultiplicity x := (le_rootMultiplicity_iff Wn).mpr h1
    omega
  · intro hν4
    have hS : π ^ 4 ∣ P + Q := (pow_dvd_pow _ hν4).trans (pow_rootMultiplicity_dvd (P + Q) x)
    obtain ⟨U, hU⟩ := hS
    have hS' : π ^ 4 ∣ (P + Q).derivative := by
      rw [hU, show (4 : ℕ) = 4 * 1 by decide, derivative_X_sub_C_pow_four_mul]
      exact dvd_mul_right _ _
    have hS2 : π ^ 4 ∣ hasseDeriv 2 (P + Q) := by
      rw [hU, show (4 : ℕ) = 4 * 1 by decide, hasseDeriv_two_X_sub_C_pow_four_mul]
      exact dvd_mul_right _ _
    have hW4 : π ^ 4 ∣ hasseW P Q := by
      have hW_eq : hasseW P Q = (P + Q).derivative * Q + (P + Q) * Q.derivative := by
        unfold hasseW; rw [derivative_mul, derivative_add]
        linear_combination -CharTwo.two_eq_zero (R := F[X]) * (Q * Q.derivative)
      rw [hW_eq]
      exact dvd_add (dvd_mul_of_dvd_left hS' _) (dvd_mul_of_dvd_left ⟨U, hU⟩ _)
    have hT4 : π ^ 4 ∣ hasseT P Q := by
      have hT_eq : hasseT P Q = hasseDeriv 2 (P + Q) * Q + (P + Q) * hasseDeriv 2 Q := by
        unfold hasseT; rw [map_add]
        linear_combination -CharTwo.two_eq_zero (R := F[X]) * (Q * hasseDeriv 2 Q)
      rw [hT_eq]
      exact dvd_add (dvd_mul_of_dvd_left hS2 _) (dvd_mul_of_dvd_left ⟨U, hU⟩ _)
    have h5 : π ^ 5 ∣ hasseW P Q := hstep 4 hT4 hW4
    have hle : 5 ≤ (hasseW P Q).rootMultiplicity x := (le_rootMultiplicity_iff Wn).mpr h5
    omega

/-! ## Section 5: Global degree bound & divisor sum for `hasseR` -/

omit [CharP F 2] in
theorem spatialDegree_hasseR_le (J E P Q : F[X])
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Rn : hasseR J E P Q ≠ 0) :
    spatialDegree (hasseR J E P Q) ≤
      max ((hasseD 1 J E).natDegree : ℤ) ((hasseD 2 J E).natDegree : ℤ) +
        (P.natDegree : ℤ) + (Q.natDegree : ℤ) := by
  have hnum_ne : hasseRNum J E P Q ≠ 0 := (hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
  have hdeg : spatialDegree (hasseR J E P Q) =
      ((hasseRNum J E P Q).natDegree : ℤ) - ((J.natDegree : ℤ) + (P.natDegree : ℤ)) := by
    unfold hasseR
    rw [← map_mul, spatialDegree_div (ι_ne_zero hnum_ne) (ι_ne_zero (mul_ne_zero Jn Pn)),
      spatialDegree_algebraMap, spatialDegree_algebraMap, natDegree_mul Jn Pn]
    push_cast; ring
  rw [hdeg]
  let dD := max (hasseD 1 J E).natDegree (hasseD 2 J E).natDegree
  have hT_deg : (hasseT P Q).natDegree ≤ P.natDegree + Q.natDegree := by
    unfold hasseT
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_hasseDeriv_le 2 P) _)
    · exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_hasseDeriv_le 2 Q) _)
  have hW_deg : (hasseW P Q).natDegree ≤ P.natDegree + Q.natDegree := by
    unfold hasseW
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  have hJP_deg : (J * P).natDegree ≤ J.natDegree + P.natDegree := natDegree_mul_le
  have hJP'_deg : (J.derivative * P + J * P.derivative).natDegree ≤ J.natDegree + P.natDegree := by
    rw [← derivative_mul]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  have hnum_deg : (hasseRNum J E P Q).natDegree ≤ dD + (P.natDegree + Q.natDegree) + (J.natDegree + P.natDegree) := by
    unfold hasseRNum
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (hasseD 1 J E).natDegree ≤ dD := le_max_left _ _
      have h2 : (hasseT P Q * J * P + hasseW P Q * (J.derivative * P + J * P.derivative)).natDegree ≤
          (P.natDegree + Q.natDegree) + (J.natDegree + P.natDegree) := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [mul_assoc]
          exact natDegree_mul_le.trans (Nat.add_le_add hT_deg hJP_deg)
        · exact natDegree_mul_le.trans (Nat.add_le_add hW_deg hJP'_deg)
      omega
    · have h1 : (hasseD 2 J E).natDegree ≤ dD := le_max_right _ _
      have h2 : (hasseD 2 J E * hasseW P Q * J * P).natDegree ≤
          (hasseD 2 J E).natDegree + (hasseW P Q).natDegree + (J * P).natDegree := by
        rw [mul_assoc (hasseD 2 J E * hasseW P Q)]
        exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
      omega
  have hcast : ((hasseRNum J E P Q).natDegree : ℤ) ≤
      (dD : ℤ) + ((P.natDegree : ℤ) + (Q.natDegree : ℤ)) + ((J.natDegree : ℤ) + (P.natDegree : ℤ)) := by
    exact_mod_cast hnum_deg
  have hdD_cast : (dD : ℤ) = max ((hasseD 1 J E).natDegree : ℤ) ((hasseD 2 J E).natDegree : ℤ) := by
    dsimp only [dD]; push_cast; rfl
  linarith only [hcast, hdD_cast]

omit [CharP F 2] in
theorem hasseR_sum_h_le [IsAlgClosed F] (J E P Q : F[X])
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Rn : hasseR J E P Q ≠ 0) (S : Finset F)
    (hR_sub : terminalSupport (hasseR J E P Q) ⊆ S)
    (hP_sub : P.roots.toFinset ⊆ S) (hQ_sub : Q.roots.toFinset ⊆ S) :
    (∑ x ∈ S, (ord x (hasseR J E P Q) -
        |(P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)|)) ≤
      max ((hasseD 1 J E).natDegree : ℤ) ((hasseD 2 J E).natDegree : ℤ) := by
  rw [Finset.sum_sub_distrib, terminal_sum_degree _ S hR_sub]
  have hsum_abs :
      (∑ x ∈ S, |(P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)|) =
        (P.natDegree : ℤ) + (Q.natDegree : ℤ) := by
    have hcongr : ∀ x ∈ S,
        |(P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)| =
          (P.rootMultiplicity x : ℤ) + (Q.rootMultiplicity x : ℤ) :=
      fun x _ => abs_b_eq_add x Pn Qn cop
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      sum_multiplicities_eq_degree P S hP_sub, sum_multiplicities_eq_degree Q S hQ_sub]
  rw [hsum_abs]
  have hdeg := spatialDegree_hasseR_le J E P Q Jn Pn Rn
  linarith only [hdeg]

/-! ## Section 6: Bridges to `ratModel root`, `rationalDerivative`, and `NativeAlphaData` -/

theorem ratModel_root_relations [PerfectRing F 2] (root : FractionRing F[X]) (rn : root ≠ 0) :
    let P := (ratModel root).num
    let Q := (ratModel root).denom
    P ≠ 0 ∧ Q ≠ 0 ∧ IsCoprime P Q ∧
    (∀ x : F, ord x root = (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)) ∧
    (rationalDerivative root ≠ 0 →
      hasseW P Q ≠ 0 ∧
      ∀ x : F, ord x (rationalDerivative root / root) =
        ((hasseW P Q).rootMultiplicity x : ℤ) - |ord x root|) ∧
    (rationalDerivative root = 0 → ∀ x : F, ord x root % 2 = 0) ∧
    (root + 1 ≠ 0 → ∀ x : F, ord x root = 0 →
      ord x (root + 1) = ((P + Q).rootMultiplicity x : ℤ)) := by
  intro P Q
  have hR_ne : ratModel root ≠ 0 := (_root_.map_ne_zero ratModel).mpr rn
  have hP : P ≠ 0 := RatFunc.num_ne_zero hR_ne
  have hQ : Q ≠ 0 := (ratModel root).denom_ne_zero
  have hcop : IsCoprime P Q := (ratModel root).isCoprime_num_denom
  have hroot_eq : root = algebraMap F[X] (FractionRing F[X]) P /
      algebraMap F[X] (FractionRing F[X]) Q := by
    apply ratModel.injective
    rw [map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
    exact (ratModel root).num_div_denom.symm
  have hord : ∀ x : F, ord x root = (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) :=
    fun _ => rfl
  refine ⟨hP, hQ, hcop, hord, ?_, ?_, ?_⟩
  · intro hdr
    have hd_eq : rationalDerivative root =
        algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
          (algebraMap F[X] (FractionRing F[X]) Q) ^ 2 := by
      rw [hroot_eq, rationalDerivative_fraction P Q (ι_ne_zero hQ)]
      rfl
    have hWn : hasseW P Q ≠ 0 := by
      intro hz
      apply hdr
      rw [hd_eq, hz, map_zero, zero_div]
    refine ⟨hWn, fun x => ?_⟩
    have hlog_eq : rationalDerivative root / root =
        algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
          algebraMap F[X] (FractionRing F[X]) (P * Q) := by
      rw [hd_eq, hroot_eq, map_mul]
      field_simp [ι_ne_zero hP, ι_ne_zero hQ]
    rw [hlog_eq, ord_fraction x hWn (mul_ne_zero hP hQ),
      rootMultiplicity_mul (mul_ne_zero hP hQ), hord x, abs_b_eq_add x hP hQ hcop]
    push_cast; ring
  · intro hdr0 x
    have hd_eq : rationalDerivative root =
        algebraMap F[X] (FractionRing F[X]) (hasseW P Q) /
          (algebraMap F[X] (FractionRing F[X]) Q) ^ 2 := by
      rw [hroot_eq, rationalDerivative_fraction P Q (ι_ne_zero hQ)]
      rfl
    have hW0 : (P * Q).derivative = 0 := by
      rw [hdr0] at hd_eq
      have h0 : algebraMap F[X] (FractionRing F[X]) (hasseW P Q) = 0 :=
        (div_eq_zero_iff.mp hd_eq.symm).resolve_right (pow_ne_zero 2 (ι_ne_zero hQ))
      have hW0' : hasseW P Q = 0 :=
        (IsFractionRing.injective F[X] (FractionRing F[X])) (by rw [h0, map_zero])
      exact hW0'
    by_contra hodd
    have hodd' : (P * Q).rootMultiplicity x % 2 = 1 := by
      rw [rootMultiplicity_mul (mul_ne_zero hP hQ)]
      rw [hord x] at hodd
      omega
    exact ((derivative_local_orders x (P * Q) (mul_ne_zero hP hQ)).1 hodd').1 hW0
  · intro hr1 x h0
    have hadd_eq : root + 1 =
        algebraMap F[X] (FractionRing F[X]) (P + Q) /
          algebraMap F[X] (FractionRing F[X]) Q := by
      rw [hroot_eq, map_add]
      field_simp [ι_ne_zero hQ]
    have hPQ_ne : P + Q ≠ 0 := by
      intro hz; apply hr1; rw [hadd_eq, hz, map_zero, zero_div]
    have hq0 : Q.rootMultiplicity x = 0 := by
      rcases abs_sub_of_coprime x hP hQ hcop with hp0 | hq0
      · rw [hord x] at h0; omega
      · exact hq0
    rw [hadd_eq, ord_fraction x hPQ_ne hQ, hq0, Nat.cast_zero, sub_zero]

end CharTwoHasse

/-! ## Section 7: NativeAlphaData specializations (`D_i` cap, tight even-root cap, global `R` divisor sum) -/

section NativeSpecializations

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_hasseD_cap (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (gd : A.secondG B = J ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j))
    (i : ℕ) :
    4 * (2 ^ j * (hasseD i J e).natDegree) ≤
      8 * B.den.natDegree + (alphaY (C A.eta) B.num B.den).natDegree := by
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma) ^ 4 * Y₁
  have Y_ne : Y₁ ≠ 0 := (alphaY_separable (c := C A.eta) B.coprime).ne_zero
  have sd : source.natDegree = Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne, natDegree_pow, natDegree_C]
    omega
  have hpowEq : (2 : ℕ) ^ (j + 2) = 2 ^ j * 4 := by rw [pow_add]; rfl
  have hloc : J ^ (2 ^ (j + 2)) = Ndom * e ^ (2 ^ (j + 2)) + source := by
    have loc : Ndom * B.den ^ 4 = source + (A.secondG B) ^ 4 := B.locator
    rw [gd, ed, ← pow_mul, ← pow_mul, ← hpowEq] at loc
    linear_combination -loc - source * CharTwo.two_eq_zero (R := K[X])
  have hlin : ∀ n : ℕ, Ndom.coeff n ≠ 0 → ∃ r : ℕ, n = 2 ^ r := by
    have ⟨h, _⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
    rw [subDomPoly_21] at h
    exact h
  have hcap := hasseD_degree_cap Ndom J e source j i hlin hloc
  have hden : B.den.natDegree = 2 ^ j * e.natDegree := by rw [ed, natDegree_pow]
  rw [hden, ← sd]
  exact hcap

/-- Tighter even-root charge cap: `4 * ∑ c ≤ 4 * Z + Y`, where `Z = B.den.natDegree` and `Y = Y₁.natDegree`. -/
theorem second_ratio_even_root_cap_tight (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j))
    (sites : Finset L) :
    4 * (∑ x ∈ sites, terminalDerivativeCharge j J x) ≤
      4 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
  let H := (2 : ℕ) ^ j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma) ^ 4 * Y₁
  have Y_ne : Y₁ ≠ 0 := (alphaY_separable (c := C A.eta) B.coprime).ne_zero
  have sd : source.natDegree = Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne, natDegree_pow, natDegree_C]
    omega
  have powEq : (2 : ℕ) ^ (j + 2) = H * 4 := by unfold H; rw [pow_add]; rfl
  have eq : source = Ndom * e ^ (2 ^ (j + 2)) + J ^ (2 ^ (j + 2)) := by
    have loc : Ndom * B.den ^ 4 = source + (A.secondG B) ^ 4 := B.locator
    rw [gd, ed, ← pow_mul, ← pow_mul, ← powEq] at loc
    linear_combination -loc - (J ^ (2 ^ (j + 2))) * CharTwo.two_eq_zero (R := K[X])
  obtain ⟨low, high, lo, hi, lin, split⟩ := native_locator_power_split (j + 2) (by omega)
  have cap := beta_level_derivative_cap (j + 2) Ndom low high J e source ⟨lo, hi⟩ en lin split eq
  have hden : B.den.natDegree = H * e.natDegree := by rw [ed, natDegree_pow]
  have h4cap : 4 * (H * (J * e).derivative.natDegree) ≤ 4 * B.den.natDegree + Y₁.natDegree := by
    have hmul : 4 * H * (source.natDegree / (2 ^ (j + 2))) ≤ source.natDegree := by
      have hsc : 4 * H = 2 ^ (j + 2) := by rw [powEq, mul_comm]
      rw [hsc]
      exact Nat.mul_div_le _ _
    have hmul2 := Nat.mul_le_mul_left (4 * H) cap
    rw [Nat.mul_add] at hmul2
    have h1 : 4 * H * (J * e).derivative.natDegree = 4 * (H * (J * e).derivative.natDegree) := by ring
    have h2 : 4 * H * e.natDegree = 4 * B.den.natDegree := by rw [hden]; ring
    rw [h1, h2] at hmul2
    omega
  have hjK : Function.Injective jK := (algebraMap K L).injective
  have J0 := (Polynomial.map_ne_zero_iff hjK).mpr Jn
  have e0 := (Polynomial.map_ne_zero_iff hjK).mpr en
  have diff : (J.map jK * e.map jK).derivative = ((J * e).derivative).map jK := by
    rw [← Polynomial.map_mul, derivative_map]
  have nz : (J.map jK * e.map jK).derivative ≠ 0 := by
    rw [diff]; exact (Polynomial.map_ne_zero_iff hjK).mpr df
  have hmass := even_root_mass_le_derivative (J.map jK) (e.map jK) J0 e0 nz sites
  rw [diff, natDegree_map_eq_of_injective hjK] at hmass
  have hsum_eq :
      (∑ x ∈ sites, terminalDerivativeCharge j J x) =
        ((H : ℤ) * (∑ x ∈ sites, (((J.map jK).rootMultiplicity x : ℤ) -
          ((J.map jK).rootMultiplicity x : ℤ) % 2))) := by
    unfold terminalDerivativeCharge
    rw [← Finset.mul_sum]
  rw [hsum_eq]
  have h4capZ : 4 * ((H : ℤ) * ((J * e).derivative.natDegree : ℤ)) ≤
      4 * (B.den.natDegree : ℤ) + (Y₁.natDegree : ℤ) := by
    exact_mod_cast h4cap
  have hstep : 4 * ((H : ℤ) * (∑ x ∈ sites, (((J.map jK).rootMultiplicity x : ℤ) -
      ((J.map jK).rootMultiplicity x : ℤ) % 2))) ≤
      4 * ((H : ℤ) * ((J * e).derivative.natDegree : ℤ)) := by
    have h4H : (0 : ℤ) ≤ 4 * (H : ℤ) := by positivity
    have h := mul_le_mul_of_nonneg_left hmass h4H
    linarith only [h]
  exact hstep.trans h4capZ

theorem hasseD_map (i : ℕ) (J e : K[X]) :
    hasseD i (J.map jK) (e.map jK) = (hasseD i J e).map jK := by
  unfold hasseD
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hasseDeriv_map, hasseDeriv_map]

/-- Global divisor sum for `hasseR` over `AlgebraicClosure K`:
When `hasseR (J.map jK) (e.map jK) P Q ≠ 0`, `4 * H * ∑ h ≤ 8 * Z + Y`. -/
theorem native_hasseR_global_divisor_cap (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (Jn : J ≠ 0)
    (gd : A.secondG B = J ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j))
    (root : EL) (rn : root ≠ 0)
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0)
    (sites : Finset L)
    (hR_sub : terminalSupport (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ sites)
    (hroot_sub : terminalSupport root ⊆ sites) :
    4 * ((2 ^ j : ℕ) : ℤ) *
      (∑ x ∈ sites, (ord x (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
        |ord x root|)) ≤
      8 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
  let JL := J.map jK
  let eL := e.map jK
  let P := (ratModel root).num
  let Q := (ratModel root).denom
  have hjK : Function.Injective jK := (algebraMap K L).injective
  have hJn : JL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr Jn
  have hrel := ratModel_root_relations root rn
  obtain ⟨hPn, hQn, hcop, hord, _, _, _⟩ := hrel
  have hP_sub : P.roots.toFinset ⊆ sites := Finset.subset_union_left.trans hroot_sub
  have hQ_sub : Q.roots.toFinset ⊆ sites := Finset.subset_union_right.trans hroot_sub
  have hsum := hasseR_sum_h_le JL eL P Q hJn hPn hQn hcop hRn sites hR_sub hP_sub hQ_sub
  have hcongr : (∑ x ∈ sites, (ord x (hasseR JL eL P Q) - |ord x root|)) =
      ∑ x ∈ sites, (ord x (hasseR JL eL P Q) - |(P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)|) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hord x]
  rw [hcongr]
  have hcap1 := second_ratio_hasseD_cap A B j J e gd ed 1
  have hcap2 := second_ratio_hasseD_cap A B j J e gd ed 2
  have hd1 : (hasseD 1 JL eL).natDegree = (hasseD 1 J e).natDegree := by
    rw [hasseD_map, natDegree_map_eq_of_injective hjK]
  have hd2 : (hasseD 2 JL eL).natDegree = (hasseD 2 J e).natDegree := by
    rw [hasseD_map, natDegree_map_eq_of_injective hjK]
  rw [hd1, hd2] at hsum
  have h4H : (0 : ℤ) ≤ 4 * ((2 ^ j : ℕ) : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum h4H
  have hmax : 4 * ((2 ^ j : ℕ) : ℤ) *
      max ((hasseD 1 J e).natDegree : ℤ) ((hasseD 2 J e).natDegree : ℤ) ≤
      8 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
    rcases le_total ((hasseD 1 J e).natDegree : ℤ) ((hasseD 2 J e).natDegree : ℤ) with h | h
    · rw [max_eq_right h, mul_assoc]; exact_mod_cast hcap2
    · rw [max_eq_left h, mul_assoc]; exact_mod_cast hcap1
  exact hmul.trans hmax

end NativeSpecializations

end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
end UnitOfAlphaDiscBreakerHasse2Local6430

-- Source unit NativeAlphaTerminalTransportBonuses6407.lean
section UnitOfNativeAlphaTerminalTransportBonuses6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalTransportLogBonus (D : KerD45Data) (x : L) : ℤ :=
  terminalSiteCredit (terminalExceptional D) x+7*alphaThreeCredit D x-7*squarePolarAllowance D x

noncomputable def terminalTransportLossBonus (D : KerD45Data) (x : L) : ℤ :=
  4*terminalSiteCredit (terminalExceptional D) x-168*alphaThreeCredit D x+
    116*terminalSiteCredit (fun i => D.k i=1) x+168*terminalSiteCredit (fun i => D.k i=0) x

noncomputable def terminalTransportLogSites (D : KerD45Data) : Finset L :=
  terminalMarkedSites (terminalExceptional D) ∪ (alphaThreeSites D ∪ squarePolarLowNodes D)

theorem terminalTransportLogBonus_zero (D : KerD45Data) (x : L)
    (out : x∉terminalTransportLogSites D) : terminalTransportLogBonus D x=0 := by
  have he : x∉terminalMarkedSites (terminalExceptional D) :=
    fun h => out (Finset.mem_union_left _ h)
  have ht : x∉alphaThreeSites D :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hl : x∉squarePolarLowNodes D :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  simp only [terminalTransportLogBonus,terminalSiteCredit,alphaThreeCredit,
    squarePolarAllowance,he,ht,hl,ite_false,mul_zero,add_zero,sub_zero]

theorem terminalTransportLogBonus_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) :
    (B6407H16Total.nativeExceptional D:ℤ)+7*D.n3-7*((D.n0+D.n1:ℕ):ℤ)≤
      ∑ x∈terminalTransportLogSites D,terminalTransportLogBonus D x := by
  let s := terminalTransportLogSites D
  have h : terminalMarkedSites (terminalExceptional D)⊆s := Finset.subset_union_left
  have t : alphaThreeSites D⊆s := Finset.subset_union_left.trans Finset.subset_union_right
  have low := sum_allowance_le D s
  change _≤∑ x∈s,terminalTransportLogBonus D x
  unfold terminalTransportLogBonus
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    sum_terminalSiteCredit _ _ h,terminalExceptional_count,sum_three_credit D cap s t]
  linarith only [low]

private theorem one_card (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i=1) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i=0) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalTransportLossBonus_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (he : terminalMarkedSites (terminalExceptional D)⊆s)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalTransportLossBonus D x)=4*(B6407H16Total.nativeExceptional D:ℤ)-
      168*(D.n3:ℤ)+116*(D.n1:ℤ)+168*(D.n0:ℤ) := by
  unfold terminalTransportLossBonus
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_terminalSiteCredit _ _ he,terminalExceptional_count,sum_three_credit D cap s ht,
    sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalTransportLossBonusTight (D : KerD45Data) (x : L) : ℤ :=
  -1*terminalSiteCredit (terminalExceptional D) x-27*alphaThreeCredit D x+
    16*terminalSiteCredit (fun i => D.k i=1) x+20*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalTransportLossBonusTight_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (he : terminalMarkedSites (terminalExceptional D)⊆s)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalTransportLossBonusTight D x)=-(B6407H16Total.nativeExceptional D:ℤ)-
      27*(D.n3:ℤ)+16*(D.n1:ℤ)+20*(D.n0:ℤ) := by
  unfold terminalTransportLossBonusTight
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_terminalSiteCredit _ _ he,terminalExceptional_count,sum_three_credit D cap s ht,
    sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]
  ring

noncomputable def terminalLossDBonus6410 (D : KerD45Data) (x : L) : ℤ :=
  -126*alphaThreeCredit D x+141*terminalSiteCredit (fun i => D.k i=1) x+
    152*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossDBonus6410_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossDBonus6410 D x)=
      -126*(D.n3:ℤ)+141*(D.n1:ℤ)+152*(D.n0:ℤ) := by
  unfold terminalLossDBonus6410
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossEBonus6410 (D : KerD45Data) (x : L) : ℤ :=
  -13*alphaThreeCredit D x+28*terminalSiteCredit (fun i => D.k i=1) x+
    30*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossEBonus6410_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossEBonus6410 D x)=
      -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ) := by
  unfold terminalLossEBonus6410
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossFBonus6411 (D : KerD45Data) (x : L) : ℤ :=
  -13*alphaThreeCredit D x+14*terminalSiteCredit (fun i => D.k i=1) x+
    16*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossFBonus6411_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossFBonus6411 D x)=
      -13*(D.n3:ℤ)+14*(D.n1:ℤ)+16*(D.n0:ℤ) := by
  unfold terminalLossFBonus6411
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossGBonus6412 (D : KerD45Data) (x : L) : ℤ :=
  -33*alphaThreeCredit D x+45*terminalSiteCredit (fun i => D.k i=1) x+
    42*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossGBonus6412_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossGBonus6412 D x)=
      -33*(D.n3:ℤ)+45*(D.n1:ℤ)+42*(D.n0:ℤ) := by
  unfold terminalLossGBonus6412
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossHBonus6412 (D : KerD45Data) (x : L) : ℤ :=
  -17*alphaThreeCredit D x+26*terminalSiteCredit (fun i => D.k i=1) x+
    28*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossHBonus6412_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossHBonus6412 D x)=
      -17*(D.n3:ℤ)+26*(D.n1:ℤ)+28*(D.n0:ℤ) := by
  unfold terminalLossHBonus6412
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaTerminalTransportBonuses6407
