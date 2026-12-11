import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# O(1) 4D Box Upper Bound, Forced `l₁` / `W_eff` Lower Bounds, `G_230` & `Pers_PR22` (`Jet4_Subcase2bBoxUb`)

Provides:
1. O(1) closed-form upper bound `box4Ub B J T` on `finrank (Box4Submodule k B J T)`.
2. `bank_layer_dim_le_of_dvd`: single-layer dimension cap when `∀ P ∈ B.U r, F ^ k ∣ P`.
3. `not_isKeptFactor_of_box4Ub_lt`: proves `¬ IsKeptFactor B F` whenever `B.shift * B.symCount + tail < B.layerNeed`.
4. `checkFactorFailBox4Weff` & `exists_layer_avoid_rReq`: exact `M`-weighted `R(k) = max_{1≤m≤M} (m*k + ⌈W_eff/m⌉)` cut extraction.
5. `row4_24000_basis_layers_77`: basis-exposing filtration for `U_24000` with `TrueWeightLE ≤ 4,320,000,000`.
6. Exact `decide +kernel` shape bounds:
   - `gcd_u230_shape_bound`: any nonzero `G` dividing `U_230(1)` has `b ≤ 86, j ≤ 17, t ≤ 5, b + 7*j ≤ 130`,
   - `kept_pr22_shape`: any nonzero `F` kept in `U_PR @ 22` has `b ≤ 80, j ≤ 20, t ≤ 6`.
-/

namespace Koala6978.Jet4.Subcase2bBoxUb

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend OrderAt shape indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Descent (Messages6977 agreement6977 bankDegree6977 pr714LayerNeed77 pr714Width77 pr714Cutoff77)
open Koala6978.Jet4.Row4Bank8000 (primaryBox8000 maxOrder8000 symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (primaryBox24000 maxOrder24000 symCount24000 layerNeed24000
  jetColumns24000 sourceRank24000 cutoff24000 row4_24000_primary_rank_77)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq Box4Support Box4Submodule mem_box4Submodule_iff
  linWeight)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets toGen shape4_toGen toGen_injective)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor GenBankRow77 generic_basis_layers_77
  pr714_basis_layers_77 trueWeight_of_genBankRow)
open scoped BigOperators

section Box4Ub

def s0Z (n : ℤ) : ℤ := if 0 ≤ n then n + 1 else 0
def s1Z (n : ℤ) : ℤ := if 0 ≤ n then n * (n + 1) / 2 else 0
def s2Z (n : ℤ) : ℤ := if 0 ≤ n then n * (n + 1) * (2 * n + 1) / 6 else 0
def s3Z (n : ℤ) : ℤ := if 0 ≤ n then (n * (n + 1) / 2) ^ 2 else 0

def sumPolyZ (lo hi : ℕ) (c3 c2 c1 c0 : ℤ) : ℤ :=
  if hi < lo then 0
  else
    let F (n : ℤ) : ℤ := c3 * s3Z n + c2 * s2Z n + c1 * s1Z n + c0 * s0Z n
    F (hi : ℤ) - if lo = 0 then 0 else F ((lo - 1 : ℕ) : ℤ)

def c4Nat (n : ℕ) : ℕ :=
  if n < 4 then 0 else n * (n - 1) * (n - 2) * (n - 3) / 24

@[inline] private def minN (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

private theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases h : Nat.ble a b
  · have hlt : b < a := by
      have : ¬ (a ≤ b) := by rw [← Nat.ble_eq, h]; decide
      omega
    exact (min_eq_right (Nat.le_of_lt hlt)).symm
  · exact (min_eq_left (by rw [← Nat.ble_eq]; exact h)).symm

private def box4Reg2Nat (M3 D K s1 s2 : ℕ) : ℕ :=
  (9 * (s1 * s1 + D * s2) + K * K * (s1 + D * (M3 + 1)) - 6 * K * (s2 + D * s1) + 7) / 8

private def box4UbFastReg2 (B J T : ℕ) : ℕ :=
  let M3 := minN T (minN B (J / 3))
  let s1 := M3 * (M3 + 1) / 2
  box4Reg2Nat M3 (2 * B + 2 - J) (J + 2) s1 (s1 * (2 * M3 + 1) / 3)

private def box4UbSlow (B J T : ℕ) : ℕ :=
  let M3 := min T (min B (J / 3))
  let split := (J - B + 1) / 2
  let reg1 :=
    if split = 0 then 0
    else
      let hi1 := min M3 (split - 1)
      c4Nat (B + 4) - c4Nat (B - hi1 + 3)
  let reg2 :=
    if M3 < split then 0
    else
      let D : ℤ := 2 * (B : ℤ) - (J : ℤ) + 2
      let K : ℤ := (J : ℤ) + 2
      let num : ℤ := sumPolyZ split M3 9 (9 * D - 6 * K) (K * K - 6 * D * K) (D * K * K)
      Int.toNat ((num + 7) / 8)
  reg1 + reg2

/-- O(1) upper bound on `|{m : Fin 4 →₀ ℕ | m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2*m 2 + 3*m 3 ≤ J ∧ m 3 ≤ T}|`. -/
def box4Ub (B J T : ℕ) : ℕ :=
  match Nat.ble J B with
  | true => box4UbFastReg2 B J T
  | false => box4UbSlow B J T

private theorem s0Z_eq (n : ℕ) : s0Z n = ∑ _i ∈ Finset.range (n + 1), (1 : ℤ) := by
  simp [s0Z]

private theorem s1Z_eq (n : ℕ) : s1Z n = ∑ i ∈ Finset.range (n + 1), (i : ℤ) := by
  induction n with
  | zero => simp [s1Z]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [s1Z, Nat.cast_nonneg, ↓reduceIte]
    have h2 : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) := by
      rcases Int.even_or_odd (k : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (k + 1), by rw [hm]; ring⟩
      · exact ⟨k * (m + 1), by rw [hm]; ring⟩
    have h2' : (2 : ℤ) ∣ ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) := by
      rcases Int.even_or_odd ((k + 1 : ℕ) : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (((k + 1 : ℕ) : ℤ) + 1), by rw [hm]; ring⟩
      · exact ⟨((k + 1 : ℕ) : ℤ) * (m + 1), by rw [hm]; ring⟩
    obtain ⟨a, ha⟩ := h2; obtain ⟨b, hb⟩ := h2'
    push_cast at hb ⊢
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    linarith

private theorem s2Z_eq (n : ℕ) : s2Z n = ∑ i ∈ Finset.range (n + 1), ((i : ℤ) ^ 2) := by
  induction n with
  | zero => simp [s2Z]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [s2Z, Nat.cast_nonneg, ↓reduceIte]
    have h6 : ∀ m : ℕ, (6 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by
      intro m
      have hmod : (m : ℤ) % 6 = 0 ∨ (m : ℤ) % 6 = 1 ∨ (m : ℤ) % 6 = 2 ∨
          (m : ℤ) % 6 = 3 ∨ (m : ℤ) % 6 = 4 ∨ (m : ℤ) % 6 = 5 := by omega
      have hdiv : (m : ℤ) = 6 * ((m : ℤ) / 6) + (m : ℤ) % 6 := (Int.mul_ediv_add_emod _ _).symm
      set q := (m : ℤ) / 6
      rcases hmod with h | h | h | h | h | h <;> rw [h] at hdiv
      · exact ⟨q * (6 * q + 1) * (12 * q + 1), by rw [hdiv]; ring⟩
      · exact ⟨(6 * q + 1) * (3 * q + 1) * (4 * q + 1), by rw [hdiv]; ring⟩
      · exact ⟨(3 * q + 1) * (2 * q + 1) * (12 * q + 5), by rw [hdiv]; ring⟩
      · exact ⟨(2 * q + 1) * (3 * q + 2) * (12 * q + 7), by rw [hdiv]; ring⟩
      · exact ⟨(3 * q + 2) * (6 * q + 5) * (4 * q + 3), by rw [hdiv]; ring⟩
      · exact ⟨(6 * q + 5) * (q + 1) * (12 * q + 11), by rw [hdiv]; ring⟩
    obtain ⟨a, ha⟩ := h6 k; obtain ⟨b, hb⟩ := h6 (k + 1)
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    push_cast at hb ⊢; linarith

private theorem s3Z_eq (n : ℕ) : s3Z n = ∑ i ∈ Finset.range (n + 1), ((i : ℤ) ^ 3) := by
  induction n with
  | zero => simp [s3Z]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [s3Z, Nat.cast_nonneg, ↓reduceIte]
    have h2 : ∀ m : ℕ, (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) := by
      intro m
      rcases Int.even_or_odd (m : ℤ) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (m + 1), by rw [hq]; ring⟩
      · exact ⟨m * (q + 1), by rw [hq]; ring⟩
    obtain ⟨a, ha⟩ := h2 k; obtain ⟨b, hb⟩ := h2 (k + 1)
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    push_cast at hb ⊢
    have hdiff : b - a = (k : ℤ) + 1 := by linarith
    have hsum : b + a = ((k : ℤ) + 1) ^ 2 := by nlinarith
    nlinarith

private theorem sumPolyZ_eq (lo hi : ℕ) (c3 c2 c1 c0 : ℤ) :
    sumPolyZ lo hi c3 c2 c1 c0 =
      ∑ m ∈ Finset.Icc lo hi, (c3 * (m : ℤ) ^ 3 + c2 * (m : ℤ) ^ 2 + c1 * (m : ℤ) + c0) := by
  unfold sumPolyZ
  by_cases hlt : hi < lo
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
    simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have hF (n : ℕ) : c3 * s3Z n + c2 * s2Z n + c1 * s1Z n + c0 * s0Z n =
        ∑ m ∈ Finset.range (n + 1), (c3 * (m : ℤ) ^ 3 + c2 * (m : ℤ) ^ 2 + c1 * (m : ℤ) + c0) := by
      rw [s3Z_eq, s2Z_eq, s1Z_eq, s0Z_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    by_cases hlo : lo = 0
    · subst hlo; simp only [↓reduceIte, sub_zero, hF hi]
      congr 1; ext m; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    · simp only [hlo, ↓reduceIte, hF hi, hF (lo - 1)]
      have hsp : Finset.range (hi + 1) = Finset.range ((lo - 1) + 1) ∪ Finset.Icc lo hi := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range ((lo - 1) + 1)) (Finset.Icc lo hi) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdisj, add_sub_cancel_left]

private theorem card_tri2 (N : ℕ) :
    ((Finset.range (N + 1)).sigma fun m1 => Finset.range (N - m1 + 1)).card = (N + 1) * (N + 2) / 2 := by
  induction N with
  | zero => decide
  | succ k ih =>
    rw [Finset.card_sigma] at ih ⊢
    have h1 : ∑ m1 ∈ Finset.range (k + 2), (Finset.range (k + 1 - m1 + 1)).card =
        (k + 2) + ∑ m1 ∈ Finset.range (k + 1), (Finset.range (k - m1 + 1)).card := by
      rw [Finset.sum_range_succ']
      simp only [Finset.card_range, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      omega
    rw [h1, ih]
    have h2 : 2 ∣ (k + 1) * (k + 2) := by
      rcases Nat.even_or_odd (k + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (k + 2), by rw [hq]; ring⟩
      · exact ⟨(k + 1) * (q + 1), by have hq' : k + 2 = 2 * (q + 1) := (by omega); rw [hq']; ring⟩
    obtain ⟨a, ha⟩ := h2
    have h3 : (k + 2) * (k + 3) = 2 * (a + (k + 2)) := by linarith
    rw [ha, h3, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    omega

private theorem card_tet3 (N : ℕ) :
    ∑ m2 ∈ Finset.range (N + 1), ((N - m2 + 1) * (N - m2 + 2) / 2) =
      (N + 1) * (N + 2) * (N + 3) / 6 := by
  induction N with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih]
    have h2 : 2 ∣ (k + 2) * (k + 3) := by
      rcases Nat.even_or_odd (k + 2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (k + 3), by rw [hq]; ring⟩
      · exact ⟨(k + 2) * (q + 1), by have hq' : k + 3 = 2 * (q + 1) := (by omega); rw [hq']; ring⟩
    have h6 : 6 ∣ (k + 1) * (k + 2) * (k + 3) := by
      have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
      have hd := (Nat.div_add_mod k 6).symm; set q := k / 6
      rcases hmod with h | h | h | h | h | h <;> rw [h] at hd
      · exact ⟨(6*q+1)*(3*q+1)*(2*q+1), by rw [hd]; ring⟩
      · exact ⟨(3*q+1)*(2*q+1)*(6*q+4), by rw [hd]; ring⟩
      · exact ⟨(2*q+1)*(3*q+2)*(6*q+5), by rw [hd]; ring⟩
      · exact ⟨(6*q+4)*(6*q+5)*(q+1), by rw [hd]; ring⟩
      · exact ⟨(6*q+5)*(q+1)*(6*q+7), by rw [hd]; ring⟩
      · exact ⟨(q+1)*(6*q+7)*(6*q+8), by rw [hd]; ring⟩
    obtain ⟨a, ha⟩ := h2; obtain ⟨b, hb⟩ := h6
    have hc : (k + 2) * (k + 3) * (k + 4) = 6 * (b + a) := by linarith
    have hgoal : (k + 1 + 1) * (k + 1 + 2) * (k + 1 + 3) = (k + 2) * (k + 3) * (k + 4) := by ring
    rw [hgoal, hc, ha, hb, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide)]

private theorem c4Nat_step (n : ℕ) :
    c4Nat (n + 4) = c4Nat (n + 3) + (n + 1) * (n + 2) * (n + 3) / 6 := by
  have h6 : 6 ∣ (n + 1) * (n + 2) * (n + 3) := by
    have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    have hd := (Nat.div_add_mod n 6).symm; set q := n / 6
    rcases hmod with h | h | h | h | h | h <;> rw [h] at hd
    · exact ⟨(6*q+1)*(3*q+1)*(2*q+1), by rw [hd]; ring⟩
    · exact ⟨(3*q+1)*(2*q+1)*(6*q+4), by rw [hd]; ring⟩
    · exact ⟨(2*q+1)*(3*q+2)*(6*q+5), by rw [hd]; ring⟩
    · exact ⟨(6*q+4)*(6*q+5)*(q+1), by rw [hd]; ring⟩
    · exact ⟨(6*q+5)*(q+1)*(6*q+7), by rw [hd]; ring⟩
    · exact ⟨(q+1)*(6*q+7)*(6*q+8), by rw [hd]; ring⟩
  have h24 : ∀ m : ℕ, 24 ∣ (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    intro m
    have h4 : 4 ∣ (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
      have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hd := (Nat.div_add_mod m 4).symm; set q := m / 4
      rcases hm with h | h | h | h <;> rw [h] at hd
      · exact ⟨(4*q+1)*(4*q+2)*(4*q+3)*(q+1), by rw [hd]; ring⟩
      · exact ⟨(4*q+2)*(4*q+3)*(q+1)*(4*q+5), by rw [hd]; ring⟩
      · exact ⟨(4*q+3)*(q+1)*(4*q+5)*(4*q+6), by rw [hd]; ring⟩
      · exact ⟨(q+1)*(4*q+5)*(4*q+6)*(4*q+7), by rw [hd]; ring⟩
    have h8 : 8 ∣ (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
      have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hd := (Nat.div_add_mod m 4).symm; set q := m / 4
      rcases hm with h | h | h | h <;> rw [h] at hd
      · exact ⟨(4*q+1)*(2*q+1)*(4*q+3)*(q+1), by rw [hd]; ring⟩
      · exact ⟨(2*q+1)*(4*q+3)*(q+1)*(4*q+5), by rw [hd]; ring⟩
      · exact ⟨(4*q+3)*(q+1)*(4*q+5)*(2*q+3), by rw [hd]; ring⟩
      · exact ⟨(q+1)*(4*q+5)*(2*q+3)*(4*q+7), by rw [hd]; ring⟩
    have h3 : 3 ∣ (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
      have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      have hd := (Nat.div_add_mod m 3).symm; set q := m / 3
      rcases hm with h | h | h <;> rw [h] at hd
      · exact ⟨(3*q+1)*(3*q+2)*(q+1)*(3*q+4), by rw [hd]; ring⟩
      · exact ⟨(3*q+2)*(q+1)*(3*q+4)*(3*q+5), by rw [hd]; ring⟩
      · exact ⟨(q+1)*(3*q+4)*(3*q+5)*(3*q+6), by rw [hd]; ring⟩
    exact (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3
  cases n with
  | zero => decide
  | succ k =>
    unfold c4Nat
    simp only [show ¬ k + 1 + 4 < 4 by omega, show ¬ k + 1 + 3 < 4 by omega, ↓reduceIte]
    obtain ⟨a, ha⟩ := h6
    obtain ⟨b, hb⟩ := h24 k
    obtain ⟨c, hc⟩ := h24 (k + 1)
    have h1 : (k + 1 + 4) * (k + 1 + 4 - 1) * (k + 1 + 4 - 2) * (k + 1 + 4 - 3) =
        (k + 2) * (k + 3) * (k + 4) * (k + 5) := by
      rw [show k + 1 + 4 - 1 = k + 4 by omega, show k + 1 + 4 - 2 = k + 3 by omega,
        show k + 1 + 4 - 3 = k + 2 by omega, show k + 1 + 4 = k + 5 by omega]; ring
    have h2 : (k + 1 + 3) * (k + 1 + 3 - 1) * (k + 1 + 3 - 2) * (k + 1 + 3 - 3) =
        (k + 1) * (k + 2) * (k + 3) * (k + 4) := by
      rw [show k + 1 + 3 - 1 = k + 3 by omega, show k + 1 + 3 - 2 = k + 2 by omega,
        show k + 1 + 3 - 3 = k + 1 by omega, show k + 1 + 3 = k + 4 by omega]; ring
    rw [h1, h2]
    have hrel : 24 * c = 24 * b + 24 * a := by
      have hlin : (k + 1 + 1) * (k + 1 + 2) * (k + 1 + 3) * (k + 1 + 4) =
          (k + 1) * (k + 2) * (k + 3) * (k + 4) + 4 * ((k + 1 + 1) * (k + 1 + 2) * (k + 1 + 3)) := by ring
      linarith
    have hc' : (k + 2) * (k + 3) * (k + 4) * (k + 5) = 24 * c := by
      have : (k + 2) * (k + 3) * (k + 4) * (k + 5) = (k + 1 + 1) * (k + 1 + 2) * (k + 1 + 3) * (k + 1 + 4) := by ring
      linarith
    rw [hc', hb, ha, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide)]
    omega

private theorem sum_tet3_le_c4 (B hi : ℕ) (hhi : hi ≤ B) :
    ∑ m3 ∈ Finset.Icc 0 hi, ((B - m3 + 1) * (B - m3 + 2) * (B - m3 + 3) / 6) =
      c4Nat (B + 4) - c4Nat (B - hi + 3) := by
  induction hi with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero]
    have h := c4Nat_step B; omega
  | succ k ih =>
    have hsp : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih (by omega)]
    have hstep := c4Nat_step (B - (k + 1))
    rw [show B - (k + 1) + 4 = B - k + 3 by omega] at hstep
    have hmono : ∀ a b, a ≤ b → c4Nat a ≤ c4Nat b := fun a b hab => by
      unfold c4Nat; split_ifs with h1 h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · omega
      · exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)) (by omega))
    have hle1 : c4Nat (B - k + 3) ≤ c4Nat (B + 4) := hmono _ _ (by omega)
    omega

/-- Cardinality bound for fixed `m3`: `|{(m0,m1,m2) | m0+m1+m2 ≤ Br, m1+2m2 ≤ Jr}|`. -/
private theorem fiber3_card_le_tet (Br Jr : ℕ) :
    ((Finset.range (Br + 1)).filter fun _m2 => True).sum
      (fun m2 => ∑ m1 ∈ Finset.range (min (Br - m2) (Jr - 2 * m2) + 1),
        if 2 * m2 ≤ Jr then Br - m2 - m1 + 1 else 0) ≤
      (Br + 1) * (Br + 2) * (Br + 3) / 6 := by
  rw [Finset.filter_true, ← card_tet3 Br]
  refine Finset.sum_le_sum fun m2 _ => ?_
  have hle : (∑ m1 ∈ Finset.range (min (Br - m2) (Jr - 2 * m2) + 1),
      if 2 * m2 ≤ Jr then Br - m2 - m1 + 1 else 0) ≤
      ∑ m1 ∈ Finset.range (Br - m2 + 1), (Br - m2 - m1 + 1) := by
    calc _ ≤ ∑ m1 ∈ Finset.range (min (Br - m2) (Jr - 2 * m2) + 1), (Br - m2 - m1 + 1) :=
          Finset.sum_le_sum fun m1 _ => by split_ifs <;> omega
      _ ≤ ∑ m1 ∈ Finset.range (Br - m2 + 1), (Br - m2 - m1 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
  have htri : ∑ m1 ∈ Finset.range (Br - m2 + 1), (Br - m2 - m1 + 1) =
      (Br - m2 + 1) * (Br - m2 + 2) / 2 := by
    have hc := card_tri2 (Br - m2)
    rw [Finset.card_sigma] at hc
    simpa only [Finset.card_range] using hc
  exact hle.trans htri.le

/-- Exact fiber bound when `Jr ≤ Br`: `8 * count ≤ (Jr + 2)^2 * (2*Br - Jr + 2)`. -/
private theorem fiber3_card_le_lin (Br Jr : ℕ) (hJB : Jr ≤ Br) :
    8 * (∑ m2 ∈ Finset.range (Jr / 2 + 1), ∑ m1 ∈ Finset.range (Jr - 2 * m2 + 1), (Br - m2 - m1 + 1)) ≤
      (Jr + 2) ^ 2 * (2 * Br - Jr + 2) := by
  have hinner (m2 : ℕ) (hm2 : m2 ≤ Jr / 2) :
      2 * (∑ m1 ∈ Finset.range (Jr - 2 * m2 + 1), (Br - m2 - m1 + 1)) =
        (Jr - 2 * m2 + 1) * (2 * Br - Jr + 2) := by
    set M := Jr - 2 * m2
    have hM : M + 2 * m2 = Jr := Nat.sub_add_cancel (by omega)
    have hB : M + m2 ≤ Br := by omega
    have hsum : ∀ k ≤ M, 2 * (∑ m1 ∈ Finset.range (k + 1), (Br - m2 - m1 + 1)) =
        (k + 1) * (2 * (Br - m2) - k + 2) := by
      intro k; induction k with
      | zero => intro _; simp; omega
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        have h1 : n + 1 ≤ Br - m2 := by omega
        zify [h1, show n ≤ 2 * (Br - m2) by omega, show n + 1 ≤ 2 * (Br - m2) by omega,
          show n ≤ Br - m2 by omega]
        ring
    have h0 := hsum M le_rfl
    have h2 : 2 * (Br - m2) - M + 2 = 2 * Br - Jr + 2 := by omega
    rw [h2] at h0; exact h0
  have hmul2 : 2 * (∑ m2 ∈ Finset.range (Jr / 2 + 1),
      ∑ m1 ∈ Finset.range (Jr - 2 * m2 + 1), (Br - m2 - m1 + 1)) =
      (∑ m2 ∈ Finset.range (Jr / 2 + 1), (Jr - 2 * m2 + 1)) * (2 * Br - Jr + 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m2 hm2 => hinner m2 (by have := Finset.mem_range.mp hm2; omega)
  have hsum_m2 : 4 * (∑ m2 ∈ Finset.range (Jr / 2 + 1), (Jr - 2 * m2 + 1)) ≤ (Jr + 2) ^ 2 := by
    have hstep : ∑ m2 ∈ Finset.range (Jr / 2 + 1), (Jr - 2 * m2 + 1) =
        (Jr / 2 + 1) * (Jr + 1 - Jr / 2) := by
      have hgen : ∀ k ≤ Jr / 2, ∑ m2 ∈ Finset.range (k + 1), (Jr - 2 * m2 + 1) =
          (k + 1) * (Jr + 1 - k) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ n ih =>
          intro hn; rw [Finset.sum_range_succ, ih (by omega)]
          zify [show 2 * (n + 1) ≤ Jr by omega, show n ≤ Jr + 1 by omega, show n + 1 ≤ Jr + 1 by omega]
          ring
      exact hgen (Jr / 2) le_rfl
    rw [hstep]
    have hq : 2 * (Jr / 2) ≤ Jr := Nat.mul_div_le Jr 2
    have hq2 : Jr ≤ 2 * (Jr / 2) + 1 := by omega
    zify [show Jr / 2 ≤ Jr + 1 by omega]
    nlinarith
  calc 8 * (∑ m2 ∈ Finset.range (Jr / 2 + 1), ∑ m1 ∈ Finset.range (Jr - 2 * m2 + 1), (Br - m2 - m1 + 1))
      = 4 * (2 * (∑ m2 ∈ Finset.range (Jr / 2 + 1), ∑ m1 ∈ Finset.range (Jr - 2 * m2 + 1), (Br - m2 - m1 + 1))) := by ring
    _ = 4 * ((∑ m2 ∈ Finset.range (Jr / 2 + 1), (Jr - 2 * m2 + 1)) * (2 * Br - Jr + 2)) := by rw [hmul2]
    _ = (4 * (∑ m2 ∈ Finset.range (Jr / 2 + 1), (Jr - 2 * m2 + 1))) * (2 * Br - Jr + 2) := by ring
    _ ≤ (Jr + 2) ^ 2 * (2 * Br - Jr + 2) := Nat.mul_le_mul_right _ hsum_m2

/-- Explicit finite set of exponents in `Box4Support B J T`. -/
def box4Finset (B J T : ℕ) : Finset JetExp :=
  let M3 := min T (min B (J / 3))
  ((Finset.range (M3 + 1)).sigma fun m3 =>
    (Finset.range (min (B - m3) ((J - 3 * m3) / 2) + 1)).sigma fun m2 =>
      (Finset.range (min (B - m3 - m2) (J - 3 * m3 - 2 * m2) + 1)).sigma fun m1 =>
        Finset.range (B - m3 - m2 - m1 + 1)).image fun x =>
    Finsupp.single (0 : Fin 4) x.2.2.2 + Finsupp.single (1 : Fin 4) x.2.2.1 +
      Finsupp.single (2 : Fin 4) x.2.1 + Finsupp.single (3 : Fin 4) x.1

theorem mem_box4Finset_of_mem_support {B J T : ℕ} {m : JetExp} (hm : m ∈ Box4Support B J T) :
    m ∈ box4Finset B J T := by
  have hb : m 0 + m 1 + m 2 + m 3 ≤ B := by
    have h1 := hm.1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h1; exact h1
  have hj : m 1 + 2 * m 2 + 3 * m 3 ≤ J := by
    have h2 := hm.2.1
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at h2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2; omega
  have ht : m 3 ≤ T := hm.2.2
  refine Finset.mem_image.mpr ⟨⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩, ?_, ?_⟩
  · simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · ext i; fin_cases i <;> simp [Finsupp.add_apply]

private theorem box4Ub_eq_slow (B J T : ℕ) : box4Ub B J T = box4UbSlow B J T := by
  unfold box4Ub
  cases h : Nat.ble J B
  · rfl
  · have hJB : J ≤ B := by rw [← Nat.ble_eq]; exact h
    unfold box4UbFastReg2 box4Reg2Nat box4UbSlow
    have hsp : (J - B + 1) / 2 = 0 := by omega
    simp only [minN_eq, hsp, ↓reduceIte, Nat.not_lt_zero, zero_add]
    set M3 := min T (min B (J / 3))
    set D : ℕ := 2 * B + 2 - J
    set K : ℕ := J + 2
    set s1 : ℕ := M3 * (M3 + 1) / 2
    set s2 : ℕ := s1 * (2 * M3 + 1) / 3
    have h2dvd : 2 ∣ M3 * (M3 + 1) := by
      rcases Nat.even_or_odd M3 with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (M3 + 1), by rw [hk]; ring⟩
      · exact ⟨M3 * (k + 1), by rw [hk]; ring⟩
    have hs1_mul : 2 * s1 = M3 * (M3 + 1) := Nat.mul_div_cancel' h2dvd
    have hs2_eq : s2 = M3 * (M3 + 1) * (2 * M3 + 1) / 6 := by
      have h1 : M3 * (M3 + 1) * (2 * M3 + 1) = 2 * (s1 * (2 * M3 + 1)) := by
        rw [← hs1_mul]; ring
      rw [h1, show (6 : ℕ) = 2 * 3 from rfl, Nat.mul_div_mul_left _ _ (by decide)]
    have hDZ : (D : ℤ) = 2 * (B : ℤ) - (J : ℤ) + 2 := by dsimp only [D]; omega
    have hKZ : (K : ℤ) = (J : ℤ) + 2 := by dsimp only [K]; omega
    have hs0Z : s0Z (M3 : ℤ) = ((M3 + 1 : ℕ) : ℤ) := by simp [s0Z]
    have hs1Z : s1Z (M3 : ℤ) = (s1 : ℤ) := by
      simp only [s1Z, Nat.cast_nonneg, ↓reduceIte]
      have : ((M3 : ℤ) * ((M3 : ℤ) + 1)) = ((M3 * (M3 + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact_mod_cast (rfl : M3 * (M3 + 1) / 2 = s1)
    have hs2Z : s2Z (M3 : ℤ) = (s2 : ℤ) := by
      simp only [s2Z, Nat.cast_nonneg, ↓reduceIte]
      have : ((M3 : ℤ) * ((M3 : ℤ) + 1) * (2 * (M3 : ℤ) + 1)) = ((M3 * (M3 + 1) * (2 * M3 + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [this]; exact_mod_cast hs2_eq.symm
    have hs3Z : s3Z (M3 : ℤ) = ((s1 * s1 : ℕ) : ℤ) := by
      simp only [s3Z, Nat.cast_nonneg, ↓reduceIte]
      have hq : ((M3 : ℤ) * ((M3 : ℤ) + 1)) / 2 = (s1 : ℤ) := by
        have := hs1Z; simp only [s1Z, Nat.cast_nonneg, ↓reduceIte] at this; exact this
      rw [hq, sq]; push_cast; rfl
    set pHi : ℕ := 9 * (s1 * s1 + D * s2) + K * K * (s1 + D * (M3 + 1))
    set nHi : ℕ := 6 * K * (s2 + D * s1)
    have hnum_eq : sumPolyZ 0 M3 9 (9 * (2 * (B : ℤ) - (J : ℤ) + 2) - 6 * ((J : ℤ) + 2))
        (((J : ℤ) + 2) * ((J : ℤ) + 2) - 6 * (2 * (B : ℤ) - (J : ℤ) + 2) * ((J : ℤ) + 2))
        ((2 * (B : ℤ) - (J : ℤ) + 2) * ((J : ℤ) + 2) * ((J : ℤ) + 2)) = (pHi : ℤ) - (nHi : ℤ) := by
      unfold sumPolyZ
      simp only [Nat.not_lt_zero, ↓reduceIte, sub_zero, ← hDZ, ← hKZ, hs0Z, hs1Z, hs2Z, hs3Z]
      dsimp only [pHi, nHi]; push_cast; ring
    have hnum_nonneg : 0 ≤ (pHi : ℤ) - (nHi : ℤ) := by
      rw [← hnum_eq, sumPolyZ_eq]
      refine Finset.sum_nonneg fun m hm => ?_
      have hfactor : 9 * (m : ℤ) ^ 3 + (9 * (2 * (B : ℤ) - (J : ℤ) + 2) - 6 * ((J : ℤ) + 2)) * (m : ℤ) ^ 2 +
          (((J : ℤ) + 2) * ((J : ℤ) + 2) - 6 * (2 * (B : ℤ) - (J : ℤ) + 2) * ((J : ℤ) + 2)) * (m : ℤ) +
          (2 * (B : ℤ) - (J : ℤ) + 2) * ((J : ℤ) + 2) * ((J : ℤ) + 2) =
          ((J : ℤ) + 2 - 3 * (m : ℤ)) ^ 2 * (2 * (B : ℤ) - (J : ℤ) + 2 + (m : ℤ)) := by ring
      rw [hfactor]
      have : 0 ≤ 2 * (B : ℤ) - (J : ℤ) + 2 + (m : ℤ) := by omega
      positivity
    have hle : nHi ≤ pHi := by omega
    rw [hnum_eq]
    have hsub : (pHi : ℤ) - (nHi : ℤ) + 7 = ((pHi - nHi + 7 : ℕ) : ℤ) := by omega
    rw [hsub]
    have hdiv : (((pHi - nHi + 7 : ℕ) : ℤ) / 8).toNat = (pHi - nHi + 7) / 8 := by omega
    exact hdiv.symm

theorem card_box4Finset_le_box4Ub (B J T : ℕ) : (box4Finset B J T).card ≤ box4Ub B J T := by
  rw [box4Ub_eq_slow]
  unfold box4UbSlow
  set M3 := min T (min B (J / 3))
  set split := (J - B + 1) / 2
  have h1 : (box4Finset B J T).card ≤
      ∑ m3 ∈ Finset.Icc 0 M3,
        ∑ m2 ∈ Finset.range (min (B - m3) ((J - 3 * m3) / 2) + 1),
          ∑ m1 ∈ Finset.range (min (B - m3 - m2) (J - 3 * m3 - 2 * m2) + 1),
            (B - m3 - m2 - m1 + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma]
    have hr : Finset.range (M3 + 1) = Finset.Icc 0 M3 := by
      ext x; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hr]
    refine Finset.sum_le_sum fun m3 _ => ?_
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum fun m2 _ => ?_
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum fun m1 _ => by simp
  let fiber (m3 : ℕ) : ℕ :=
    ∑ m2 ∈ Finset.range (min (B - m3) ((J - 3 * m3) / 2) + 1),
      ∑ m1 ∈ Finset.range (min (B - m3 - m2) (J - 3 * m3 - 2 * m2) + 1),
        (B - m3 - m2 - m1 + 1)
  have hsplit_sum : ∑ m3 ∈ Finset.Icc 0 M3, fiber m3 =
      (if split = 0 then 0 else ∑ m3 ∈ Finset.Icc 0 (min M3 (split - 1)), fiber m3) +
      (if M3 < split then 0 else ∑ m3 ∈ Finset.Icc split M3, fiber m3) := by
    by_cases hs0 : split = 0
    · simp only [hs0, ↓reduceIte, zero_add, Nat.not_lt_zero]
    · simp only [hs0, ↓reduceIte]
      by_cases hlt : M3 < split
      · simp only [hlt, ↓reduceIte, add_zero, min_eq_left (by omega : M3 ≤ split - 1)]
      · simp only [hlt, ↓reduceIte, min_eq_right (by omega : split - 1 ≤ M3)]
        have hu : Finset.Icc 0 M3 = Finset.Icc 0 (split - 1) ∪ Finset.Icc split M3 := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Icc 0 (split - 1)) (Finset.Icc split M3) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [hu, Finset.sum_union hd]
  -- Bound regime 1: `fiber m3 ≤ (B - m3 + 1)(B - m3 + 2)(B - m3 + 3)/6`
  have hreg1 : (if split = 0 then 0 else ∑ m3 ∈ Finset.Icc 0 (min M3 (split - 1)), fiber m3) ≤
      (if split = 0 then 0 else c4Nat (B + 4) - c4Nat (B - min M3 (split - 1) + 3)) := by
    split_ifs with hs0
    · exact le_rfl
    · rw [← sum_tet3_le_c4 B (min M3 (split - 1)) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
      refine Finset.sum_le_sum fun m3 hm3 => ?_
      have hfib := fiber3_card_le_tet (B - m3) (J - 3 * m3)
      refine le_trans ?_ hfib
      rw [Finset.filter_true]
      calc fiber m3
          ≤ ∑ m2 ∈ Finset.range (min (B - m3) ((J - 3 * m3) / 2) + 1),
              ∑ m1 ∈ Finset.range (min (B - m3 - m2) (J - 3 * m3 - 2 * m2) + 1),
                if 2 * m2 ≤ J - 3 * m3 then B - m3 - m2 - m1 + 1 else 0 := by
              refine Finset.sum_le_sum fun m2 hm2 => Finset.sum_le_sum fun m1 _ => ?_
              have hm2' : m2 ≤ (J - 3 * m3) / 2 := by have := Finset.mem_range.mp hm2; omega
              simp only [show 2 * m2 ≤ J - 3 * m3 by omega, ↓reduceIte, le_rfl]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
  -- Bound regime 2: for `split ≤ m3 ≤ M3`, `J - 3*m3 ≤ B - m3`, so `8 * fiber m3 ≤ (J-3m3+2)^2 * (2B-J+2+m3)`!
  have hreg2 : (if M3 < split then 0 else ∑ m3 ∈ Finset.Icc split M3, fiber m3) ≤
      (if M3 < split then 0 else
        let D : ℤ := 2 * (B : ℤ) - (J : ℤ) + 2
        let K : ℤ := (J : ℤ) + 2
        Int.toNat ((sumPolyZ split M3 9 (9 * D - 6 * K) (K * K - 6 * D * K) (D * K * K) + 7) / 8)) := by
    split_ifs with hlt
    · exact le_rfl
    · dsimp only
      set D : ℤ := 2 * (B : ℤ) - (J : ℤ) + 2
      set K : ℤ := (J : ℤ) + 2
      have h8 : 8 * (∑ m3 ∈ Finset.Icc split M3, fiber m3) ≤
          ∑ m3 ∈ Finset.Icc split M3, ((J - 3 * m3 + 2) ^ 2 * (2 * (B - m3) - (J - 3 * m3) + 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m3 hm3 => ?_
        have hm3_lo : split ≤ m3 := (Finset.mem_Icc.mp hm3).1
        have hm3_hi : m3 ≤ M3 := (Finset.mem_Icc.mp hm3).2
        have hJB : J - 3 * m3 ≤ B - m3 := by omega
        have hfib_eq : fiber m3 =
            ∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
              ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1) := by
          unfold fiber
          rw [min_eq_right (by omega : (J - 3 * m3) / 2 ≤ B - m3)]
          refine Finset.sum_congr rfl fun m2 hm2 => ?_
          have hm2' : m2 ≤ (J - 3 * m3) / 2 := by have := Finset.mem_range.mp hm2; omega
          rw [min_eq_right (by omega : J - 3 * m3 - 2 * m2 ≤ B - m3 - m2)]
        rw [hfib_eq]
        exact fiber3_card_le_lin (B - m3) (J - 3 * m3) hJB
      set S : ℤ := sumPolyZ split M3 9 (9 * D - 6 * K) (K * K - 6 * D * K) (D * K * K)
      have hZ_eq : ((∑ m3 ∈ Finset.Icc split M3,
          ((J - 3 * m3 + 2) ^ 2 * (2 * (B - m3) - (J - 3 * m3) + 2)) : ℕ) : ℤ) = S := by
        dsimp only [S]
        rw [sumPolyZ_eq, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m3 hm3 => ?_
        have hm3_lo : split ≤ m3 := (Finset.mem_Icc.mp hm3).1
        have hm3_hi : m3 ≤ M3 := (Finset.mem_Icc.mp hm3).2
        have h3m : 3 * m3 ≤ J := by omega
        have hmB : m3 ≤ B := by omega
        have hJB : J - 3 * m3 ≤ 2 * (B - m3) := by omega
        push_cast [Nat.cast_sub h3m, Nat.cast_sub hmB, Nat.cast_sub hJB]
        dsimp only [D, K]; ring
      set Fsum : ℕ := ∑ m3 ∈ Finset.Icc split M3, fiber m3
      have h8Z : 8 * (Fsum : ℤ) ≤ S := by
        rw [← hZ_eq]; exact_mod_cast h8
      have hdiv : (Fsum : ℤ) ≤ (S + 7) / 8 := by omega
      exact Int.ofNat_le.mp (hdiv.trans (le_of_eq (Int.toNat_of_nonneg (by omega)).symm))
  exact (h1.trans (hsplit_sum ▸ Nat.add_le_add hreg1 hreg2))

/-- **O(1) Dimension Cap for `Box4Submodule k B J T`:** `finrank ≤ box4Ub B J T`. -/
theorem finrank_box4Submodule_le_box4Ub {k : Type*} [Field k] (B J T : ℕ) :
    Module.finrank k (Box4Submodule k B J T) ≤ box4Ub B J T := by
  have hsub : Box4Support B J T ⊆ (box4Finset B J T : Set JetExp) := fun m hm =>
    Finset.mem_coe.mpr (mem_box4Finset_of_mem_support hm)
  have hle : Box4Submodule k B J T ≤ MvPolynomial.restrictSupport k (box4Finset B J T : Set JetExp) :=
    MvPolynomial.restrictSupport_mono k hsub
  have : Module.Finite k (MvPolynomial.restrictSupport k (box4Finset B J T : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite (box4Finset B J T).finite_toSet
  exact ((Submodule.finrank_mono hle).trans
    (le_of_eq (MvPolynomial.finrank_restrictSupport_finset (box4Finset B J T)))).trans
    (card_box4Finset_le_box4Ub B J T)

end Box4Ub

section ForcedL1

/-- Exact fuel upper bound `min(B/b, J/j, T/t) + 2` so `box4TailLoop` never terminates early. -/
def box4MaxK (B J T b j t : ℕ) : ℕ :=
  let kb := if b = 0 then B + 1 else B / b + 1
  let kj := if j = 0 then J + 1 else J / j + 1
  let kt := if t = 0 then T + 1 else T / t + 1
  min kb (min kj kt) + 1

/-- Sum `∑_{k=1}^{maxK} min symCount (box4Ub (B - k*b) (J - k*j) (T - k*t))` until a coordinate drops below 0. -/
def box4TailLoop (B J T b j t symCount : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, acc => (acc, false)
  | fuel + 1, k, acc =>
    if B < k * b || J < k * j || T < k * t then (acc, true)
    else
      let c := min symCount (box4Ub (B - k * b) (J - k * j) (T - k * t))
      box4TailLoop B J T b j t symCount fuel (k + 1) (acc + c)

def checkFactorFailBox4 (B J T b j t symCount layerNeed sh : ℕ) : Bool :=
  let res := box4TailLoop B J T b j t symCount (box4MaxK B J T b j t) 1 0
  res.2 && decide (sh * symCount + res.1 < layerNeed)

theorem box4TailLoop_sound {B J T b j t symCount : ℕ}
    (f : ℕ → ℕ)
    (hcap : ∀ k, 1 ≤ k →
      (B < k * b ∨ J < k * j ∨ T < k * t → f k = 0) ∧
      f k ≤ min symCount (box4Ub (B - k * b) (J - k * j) (T - k * t)))
    (M : ℕ) :
    ∀ fuel k0 acc, 1 ≤ k0 →
      (box4TailLoop B J T b j t symCount fuel k0 acc).2 = true →
      acc + ∑ k ∈ Finset.Icc k0 M, f k ≤ (box4TailLoop B J T b j t symCount fuel k0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [box4TailLoop] at h
  | succ m ih =>
    intro k0 acc hk0 hstop
    unfold box4TailLoop at hstop ⊢; dsimp only at hstop ⊢
    split_ifs at hstop ⊢ with hlt
    · have hor : B < k0 * b ∨ J < k0 * j ∨ T < k0 * t := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt; omega
      have hz : ∑ k ∈ Finset.Icc k0 M, f k = 0 := Finset.sum_eq_zero fun k hk => by
        have hkge : k0 ≤ k := (Finset.mem_Icc.mp hk).1
        have hor' : B < k * b ∨ J < k * j ∨ T < k * t := by
          rcases hor with h1 | h2 | h3
          · exact Or.inl (h1.trans_le (Nat.mul_le_mul_right b hkge))
          · exact Or.inr (Or.inl (h2.trans_le (Nat.mul_le_mul_right j hkge)))
          · exact Or.inr (Or.inr (h3.trans_le (Nat.mul_le_mul_right t hkge)))
        exact (hcap k (by omega)).1 hor'
      rw [hz, add_zero]
    · have hrec := ih (k0 + 1) (acc + min symCount (box4Ub (B - k0 * b) (J - k0 * j) (T - k0 * t))) (by omega) hstop
      by_cases hleM : k0 ≤ M
      · have hsp : Finset.Icc k0 M = insert k0 (Finset.Icc (k0 + 1) M) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hfk := (hcap k0 hk0).2
        omega
      · have h1 := Finset.Icc_eq_empty (by omega : ¬ k0 ≤ M)
        have h2 := Finset.Icc_eq_empty (by omega : ¬ k0 + 1 ≤ M)
        rw [h1, Finset.sum_empty]; rw [h2, Finset.sum_empty, add_zero] at hrec; omega

/-- Helper: `shape4 (F ^ k) = k • shape4 F` for `F ≠ 0`. -/
theorem shape4_pow_eq {F : GenJets} (hF0 : F ≠ 0) (k : ℕ) :
    (shape4 (F ^ k)).b = k * (shape4 F).b ∧
    (shape4 (F ^ k)).j = k * (shape4 F).j ∧
    (shape4 (F ^ k)).t = k * (shape4 F).t := by
  induction k with
  | zero =>
    refine ⟨by simp [shape4], ?_, by simp [shape4]⟩
    unfold shape4; dsimp only
    rw [pow_zero, MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]
    simp
  | succ n ih =>
    have hm := shape4_mul_eq (pow_ne_zero n hF0) hF0
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.1, ih.1]; ring
    · rw [hm.2.1, ih.2.1]; ring
    · rw [hm.2.2, ih.2.2]; ring

/-- **Single-Layer Division Cap (`bank_layer_dim_le_of_dvd`):**
    If every `P ∈ B.U r` is divisible by `F ^ k` where `F ≠ 0` has shape `≥ (b, j, t)`, then
    `B.d r ≤ min B.symCount (box4Ub (B.box.b - k*b) (B.box.j - k*j) (B.box.t - k*t))`,
    and `B.d r = 0` whenever `k*b > B.box.b ∨ k*j > B.box.j ∨ k*t > B.box.t`. -/
theorem bank_layer_dim_le_of_dvd {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (F : GenJets) (hF0 : F ≠ 0)
    {b j t : ℕ} (hb : b ≤ (shape4 F).b) (hj : j ≤ (shape4 F).j) (ht : t ≤ (shape4 F).t)
    {r k : ℕ} (hr : r ∈ Finset.Icc 1 B.maxOrder)
    (hdvd : ∀ P ∈ B.U r, F ^ k ∣ P) :
    (B.box.b < k * b ∨ B.box.j < k * j ∨ B.box.t < k * t → B.d r = 0) ∧
    B.d r ≤ min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) := by
  classical
  have hFk0 : F ^ k ≠ 0 := pow_ne_zero k hF0
  have hFk_sh := shape4_pow_eq hF0 k
  have hquot_in : ∀ P ∈ B.U r, ∀ Q : GenJets, P = F ^ k * Q → Q ≠ 0 →
      Q ∈ Box4Submodule GenericField (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t) ∧
      k * b ≤ B.box.b ∧ k * j ≤ B.box.j ∧ k * t ≤ B.box.t := by
    intro P hPU Q hPQ hQ0
    have hP_box : InBox (shape4 P) B.box := by
      refine ⟨?_, ?_, ?_⟩
      · change P.totalDegree ≤ B.box.b
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU hm)).1
      · change (shape4 P).j ≤ B.box.j
        unfold shape4; dsimp only; rw [MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have h2 := (B.hcols_box m (B.hsupp r hr P hPU hm)).2.1
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at h2
        simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] at h2 ⊢; omega
      · change P.degreeOf 3 ≤ B.box.t
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU hm)).2.2
    have hmul_sh := shape4_mul_eq hFk0 hQ0
    rw [← hPQ] at hmul_sh
    have hkb : k * b ≤ (shape4 (F ^ k)).b := hFk_sh.1 ▸ Nat.mul_le_mul_left k hb
    have hkj : k * j ≤ (shape4 (F ^ k)).j := hFk_sh.2.1 ▸ Nat.mul_le_mul_left k hj
    have hkt : k * t ≤ (shape4 (F ^ k)).t := hFk_sh.2.2 ▸ Nat.mul_le_mul_left k ht
    have hPb : (shape4 P).b ≤ B.box.b := hP_box.1
    have hPj : (shape4 P).j ≤ B.box.j := hP_box.2.1
    have hPt : (shape4 P).t ≤ B.box.t := hP_box.2.2
    have hQb : (shape4 Q).b ≤ B.box.b - k * b := by omega
    have hQj : (shape4 Q).j ≤ B.box.j - k * j := by omega
    have hQt : (shape4 Q).t ≤ B.box.t - k * t := by omega
    exact ⟨mem_box4Submodule_iff.mpr ⟨hQb, hQj, hQt⟩, by omega, by omega, by omega⟩
  constructor
  · intro hor
    have hbot : B.U r = ⊥ := by
      rw [eq_bot_iff]; intro P hPU; by_contra hP0
      obtain ⟨Q, hPQ⟩ := hdvd P hPU
      have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hPQ, h0, mul_zero]; exact Submodule.zero_mem _)
      obtain ⟨_, h1, h2, h3⟩ := hquot_in P hPU Q hPQ hQ0
      omega
    rw [← B.hfin r hr, hbot, finrank_bot]
  · refine le_min (B.hd_le r) ?_
    let f_div : B.U r → Box4Submodule GenericField (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t) :=
      fun ⟨P, hPU⟩ =>
        if hP0 : P = 0 then 0
        else
          let hEx := hdvd P hPU
          let Q := Classical.choose hEx
          ⟨Q, by
            have hPQ : P = F ^ k * Q := Classical.choose_spec hEx
            have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hPQ, h0, mul_zero])
            exact (hquot_in P hPU Q hPQ hQ0).1⟩
    have hf_mul (x : B.U r) : F ^ k * (f_div x).1 = x.1 := by
      rcases x with ⟨P, hPU⟩; dsimp only [f_div]
      split_ifs with hP0
      · simp [hP0]
      · exact (Classical.choose_spec (hdvd P hPU)).symm
    let φ : B.U r →ₗ[GenericField] Box4Submodule GenericField (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t) := {
      toFun := f_div
      map_add' := fun x y => Subtype.ext (mul_left_cancel₀ hFk0 (by
        change F ^ k * (f_div (x + y)).1 = F ^ k * ((f_div x).1 + (f_div y).1)
        rw [mul_add, hf_mul (x + y), hf_mul x, hf_mul y]; rfl))
      map_smul' := fun c x => Subtype.ext (mul_left_cancel₀ hFk0 (by
        change F ^ k * (f_div (c • x)).1 = F ^ k * (c • (f_div x).1)
        rw [mul_smul_comm, hf_mul (c • x), hf_mul x]; rfl))
    }
    have hφ_inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
      have h : (f_div x).1 = (f_div y).1 := congrArg Subtype.val hxy
      have h2 : F ^ k * (f_div x).1 = F ^ k * (f_div y).1 := congrArg (F ^ k * ·) h
      rwa [hf_mul x, hf_mul y] at h2)
    have : Module.Finite GenericField (Box4Submodule GenericField (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) :=
      MvPolynomial.restrictSupport_finite ((box4Finset _ _ _).finite_toSet.subset
        (fun m hm => Finset.mem_coe.mpr (mem_box4Finset_of_mem_support hm)))
    rw [← B.hfin r hr]
    exact (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans (finrank_box4Submodule_le_box4Ub _ _ _)

/-- **Key Factor-Kill Theorem (`not_isKeptFactor_of_box4Ub_lt`):**
    If `F ≠ 0` has shape `≥ (b, j, t)` componentwise and `checkFactorFailBox4 B.box... = true`,
    then `¬ IsKeptFactor B F`! -/
theorem not_isKeptFactor_of_box4Ub_lt {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (F : GenJets) (hF0 : F ≠ 0)
    {b j t : ℕ} (hb : b ≤ (shape4 F).b) (hj : j ≤ (shape4 F).j) (ht : t ≤ (shape4 F).t)
    (hchk : checkFactorFailBox4 B.box.b B.box.j B.box.t b j t B.symCount B.layerNeed B.shift = true) :
    ¬ IsKeptFactor B F := by
  intro hkept
  unfold checkFactorFailBox4 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hlayer_cap (k : ℕ) (hk : 1 ≤ k) :
      (B.box.b < k * b ∨ B.box.j < k * j ∨ B.box.t < k * t →
        (if B.shift + k ≤ B.maxOrder then B.d (B.shift + k) else 0) = 0) ∧
      (if B.shift + k ≤ B.maxOrder then B.d (B.shift + k) else 0) ≤
        min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) := by
    by_cases hle : B.shift + k ≤ B.maxOrder
    · simp only [hle, ↓reduceIte]
      have hr : B.shift + k ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      have hr_sh : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      refine bank_layer_dim_le_of_dvd B F hF0 hb hj ht hr fun P hPU => ?_
      have h := hkept (B.shift + k) hr_sh P hPU
      rwa [Nat.add_sub_cancel_left] at h
    · simp only [hle, ↓reduceIte]; exact ⟨fun _ => trivial, Nat.zero_le _⟩
  have hsp : Finset.Icc 1 B.maxOrder =
      Finset.Icc 1 (min B.shift B.maxOrder) ∪ Finset.Icc (B.shift + 1) B.maxOrder := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min B.shift B.maxOrder)) (Finset.Icc (B.shift + 1) B.maxOrder) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hhead : ∑ r ∈ Finset.Icc 1 (min B.shift B.maxOrder), B.d r ≤ B.shift * B.symCount := by
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 (min B.shift B.maxOrder), B.symCount := Finset.sum_le_sum fun r _ => B.hd_le r
      _ = min B.shift B.maxOrder * B.symCount := by simp
      _ ≤ B.shift * B.symCount := Nat.mul_le_mul_right _ (min_le_left _ _)
  have htail_eq : ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r =
      ∑ k ∈ Finset.Icc 1 (B.maxOrder - B.shift),
        (if B.shift + k ≤ B.maxOrder then B.d (B.shift + k) else 0) := by
    refine Finset.sum_nbij (fun r => r - B.shift)
      (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by
        have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
        dsimp only at h; omega)
      (fun k hk => by
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨B.shift + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
      (fun r hr => by
        have hr' := Finset.mem_Icc.mp hr
        simp only [Nat.add_sub_of_le (by omega : B.shift ≤ r), hr'.2, ↓reduceIte])
  have htail_le := box4TailLoop_sound
    (fun k => if B.shift + k ≤ B.maxOrder then B.d (B.shift + k) else 0)
    hlayer_cap (B.maxOrder - B.shift) (box4MaxK B.box.b B.box.j B.box.t b j t) 1 0 le_rfl hchk.1
  rw [zero_add] at htail_le
  have htot := B.hsum
  rw [hsp, Finset.sum_union hdisj, htail_eq] at htot
  omega

/-! ### Exact `M`-Weighted `W_eff` Cut Threshold (`rReq`, `checkFactorFailBox4Weff`) -/

/-- Recursive `max_{1 ≤ m ≤ M} (m * k + ⌈W_eff / m⌉)` — fast in `decide +kernel`. -/
def rReqAux (W_eff k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (rReqAux W_eff k m) ((m + 1) * k + (W_eff + m) / (m + 1))

def rReq (M W_eff k : ℕ) : ℕ := rReqAux W_eff k M

theorem rReq_ge {M W_eff k m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    m * k + (W_eff + m - 1) / m ≤ rReq M W_eff k := by
  induction M with
  | zero => omega
  | succ n ih =>
    unfold rReq rReqAux
    by_cases h : m = n + 1
    · subst h; rw [show W_eff + (n + 1) - 1 = W_eff + n by omega]; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem rReq_strictMono {M W_eff : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    rReq M W_eff k < rReq M W_eff (k + 1) := by
  induction M with
  | zero => omega
  | succ n ih =>
    unfold rReq rReqAux
    cases n with
    | zero =>
      simp only [rReqAux, Nat.zero_max, Nat.add_zero]
      omega
    | succ p =>
      have h1 := ih (by omega)
      have h2 : (p + 2) * k + (W_eff + (p + 1)) / (p + 2) <
          (p + 2) * (k + 1) + (W_eff + (p + 1)) / (p + 2) := by
        have : (p + 2) * (k + 1) = (p + 2) * k + (p + 2) := by ring
        omega
      exact max_lt (lt_of_lt_of_le h1 (le_max_left _ _)) (lt_of_lt_of_le h2 (le_max_right _ _))

theorem rReq_mono {M W_eff : ℕ} (hM : 1 ≤ M) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rReq M W_eff k₁ ≤ rReq M W_eff k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rReq_strictMono hM _).le

theorem rReq_zero {M W_eff : ℕ} (hM : 1 ≤ M) : rReq M W_eff 0 = W_eff := by
  induction M with
  | zero => omega
  | succ n ih =>
    unfold rReq rReqAux
    cases n with
    | zero => simp [rReqAux]
    | succ p =>
      have h1 := ih (by omega)
      unfold rReq at h1
      rw [h1, mul_zero, zero_add]
      have hle : (W_eff + (p + 1)) / (p + 2) ≤ W_eff := by
        by_cases h0 : W_eff = 0
        · subst h0; simp [Nat.div_eq_of_lt]
        · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by have hsub : p + 2 - 1 = p + 1 := (by omega); rw [hsub]; nlinarith)
      exact max_eq_left hle

theorem rReq_ge_add {M W_eff : ℕ} (hM : 1 ≤ M) (k : ℕ) : W_eff + k ≤ rReq M W_eff k := by
  have h := rReq_ge (M := M) (W_eff := W_eff) (k := k) (m := 1) le_rfl hM
  simp only [one_mul, Nat.add_sub_cancel, Nat.div_one] at h; omega

def box4WeffTailLoop (B J T b j t symCount M W_eff : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, acc => (acc, false)
  | fuel + 1, k, acc =>
    if B < k * b || J < k * j || T < k * t then (acc, true)
    else
      let mult := rReq M W_eff k - rReq M W_eff (k - 1)
      let c := min symCount (box4Ub (B - k * b) (J - k * j) (T - k * t))
      box4WeffTailLoop B J T b j t symCount M W_eff fuel (k + 1) (acc + mult * c)

def box4WeffM1Loop (b j t symCount : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, _, _, acc => (acc, false)
  | fuel + 1, B, J, T, acc =>
    match Nat.ble b B && Nat.ble j J && Nat.ble t T with
    | false => (acc, true)
    | true =>
      let B1 := B - b; let J1 := J - j; let T1 := T - t
      box4WeffM1Loop b j t symCount fuel B1 J1 T1 (acc + minN symCount (box4Ub B1 J1 T1))

def box4WeffTailFast (B J T b j t symCount M W_eff : ℕ) : ℕ × Bool :=
  match Nat.beq M 1 with
  | true => box4WeffM1Loop b j t symCount (box4MaxK B J T b j t) B J T 0
  | false => box4WeffTailLoop B J T b j t symCount M W_eff (box4MaxK B J T b j t) 1 0

private theorem rReq_one (W_eff k : ℕ) : rReq 1 W_eff k = k + W_eff := by
  unfold rReq rReqAux; simp [rReqAux]

private theorem box4WeffM1Loop_eq (B J T b j t symCount W_eff : ℕ) :
    ∀ fuel k0 acc, 1 ≤ k0 → (k0 - 1) * b ≤ B → (k0 - 1) * j ≤ J → (k0 - 1) * t ≤ T →
      box4WeffM1Loop b j t symCount fuel (B - (k0 - 1) * b) (J - (k0 - 1) * j) (T - (k0 - 1) * t) acc =
        box4WeffTailLoop B J T b j t symCount 1 W_eff fuel k0 acc := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ m ih =>
    intro k0 acc hk0 hB hJ hT
    unfold box4WeffM1Loop box4WeffTailLoop
    have hk_eq : (k0 - 1) * b + b = k0 * b := by
      calc (k0 - 1) * b + b = (k0 - 1 + 1) * b := by ring
        _ = k0 * b := by rw [Nat.sub_add_cancel hk0]
    have hkj_eq : (k0 - 1) * j + j = k0 * j := by
      calc (k0 - 1) * j + j = (k0 - 1 + 1) * j := by ring
        _ = k0 * j := by rw [Nat.sub_add_cancel hk0]
    have hkt_eq : (k0 - 1) * t + t = k0 * t := by
      calc (k0 - 1) * t + t = (k0 - 1 + 1) * t := by ring
        _ = k0 * t := by rw [Nat.sub_add_cancel hk0]
    have hcond : (Nat.ble b (B - (k0 - 1) * b) && Nat.ble j (J - (k0 - 1) * j) && Nat.ble t (T - (k0 - 1) * t)) =
        !(decide (B < k0 * b) || decide (J < k0 * j) || decide (T < k0 * t)) := by
      cases hb : Nat.ble b (B - (k0 - 1) * b) <;>
      cases hj : Nat.ble j (J - (k0 - 1) * j) <;>
      cases ht : Nat.ble t (T - (k0 - 1) * t)
      all_goals
        simp only [Bool.and_false, Bool.false_and, Bool.and_true]
      · have h1 : ¬ b ≤ B - (k0 - 1) * b := by rw [← Nat.ble_eq, hb]; decide
        simp [show B < k0 * b by omega]
      · have h1 : ¬ b ≤ B - (k0 - 1) * b := by rw [← Nat.ble_eq, hb]; decide
        simp [show B < k0 * b by omega]
      · have h1 : ¬ b ≤ B - (k0 - 1) * b := by rw [← Nat.ble_eq, hb]; decide
        simp [show B < k0 * b by omega]
      · have h1 : ¬ b ≤ B - (k0 - 1) * b := by rw [← Nat.ble_eq, hb]; decide
        simp [show B < k0 * b by omega]
      · have h2 : ¬ j ≤ J - (k0 - 1) * j := by rw [← Nat.ble_eq, hj]; decide
        simp [show J < k0 * j by omega]
      · have h2 : ¬ j ≤ J - (k0 - 1) * j := by rw [← Nat.ble_eq, hj]; decide
        simp [show J < k0 * j by omega]
      · have h3 : ¬ t ≤ T - (k0 - 1) * t := by rw [← Nat.ble_eq, ht]; decide
        simp [show T < k0 * t by omega]
      · have h1 : b ≤ B - (k0 - 1) * b := by rw [← Nat.ble_eq]; exact hb
        have h2 : j ≤ J - (k0 - 1) * j := by rw [← Nat.ble_eq]; exact hj
        have h3 : t ≤ T - (k0 - 1) * t := by rw [← Nat.ble_eq]; exact ht
        simp [show ¬ B < k0 * b by omega, show ¬ J < k0 * j by omega, show ¬ T < k0 * t by omega]
    by_cases hstop : (decide (B < k0 * b) || decide (J < k0 * j) || decide (T < k0 * t)) = true
    · rw [hcond, hstop]; simp
    · have hstopf : (decide (B < k0 * b) || decide (J < k0 * j) || decide (T < k0 * t)) = false :=
        Bool.eq_false_iff.mpr hstop
      rw [hcond, hstopf]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, rReq_one, minN_eq]
      have h1 : k0 + W_eff - (k0 - 1 + W_eff) = 1 := by omega
      rw [h1, one_mul]
      have hsB : B - (k0 - 1) * b - b = B - k0 * b := by rw [Nat.sub_sub, hk_eq]
      have hsJ : J - (k0 - 1) * j - j = J - k0 * j := by rw [Nat.sub_sub, hkj_eq]
      have hsT : T - (k0 - 1) * t - t = T - k0 * t := by rw [Nat.sub_sub, hkt_eq]
      rw [hsB, hsJ, hsT]
      have hleB : k0 * b ≤ B := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hstopf; omega
      have hleJ : k0 * j ≤ J := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hstopf; omega
      have hleT : k0 * t ≤ T := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hstopf; omega
      simpa only [Nat.add_sub_cancel] using ih (k0 + 1) (acc + min symCount (box4Ub (B - k0 * b) (J - k0 * j) (T - k0 * t)))
        (by omega) hleB hleJ hleT

private theorem box4WeffTailFast_eq (B J T b j t symCount M W_eff : ℕ) :
    box4WeffTailFast B J T b j t symCount M W_eff =
      box4WeffTailLoop B J T b j t symCount M W_eff (box4MaxK B J T b j t) 1 0 := by
  unfold box4WeffTailFast
  cases h : Nat.beq M 1
  · rfl
  · have hM1 : M = 1 := Nat.eq_of_beq_eq_true h
    subst hM1
    simpa only [Nat.sub_self, zero_mul, Nat.sub_zero] using
      box4WeffM1Loop_eq B J T b j t symCount W_eff (box4MaxK B J T b j t) 1 0 le_rfl (by simp) (by simp) (by simp)

def checkFactorFailBox4Weff (B J T b j t symCount layerNeed M W_eff : ℕ) : Bool :=
  if M = 0 || W_eff = 0 then false
  else
    let res := box4WeffTailFast B J T b j t symCount M W_eff
    res.2 && decide ((W_eff - 1) * symCount + res.1 < layerNeed)

theorem box4WeffTailLoop_sound {B J T b j t symCount M W_eff : ℕ}
    (g : ℕ → ℕ)
    (hcap : ∀ k, 1 ≤ k →
      (B < k * b ∨ J < k * j ∨ T < k * t → g k = 0) ∧
      g k ≤ (rReq M W_eff k - rReq M W_eff (k - 1)) *
        min symCount (box4Ub (B - k * b) (J - k * j) (T - k * t)))
    (Kmax : ℕ) :
    ∀ fuel k0 acc, 1 ≤ k0 →
      (box4WeffTailLoop B J T b j t symCount M W_eff fuel k0 acc).2 = true →
      acc + ∑ k ∈ Finset.Icc k0 Kmax, g k ≤
        (box4WeffTailLoop B J T b j t symCount M W_eff fuel k0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [box4WeffTailLoop] at h
  | succ m ih =>
    intro k0 acc hk0 hstop
    unfold box4WeffTailLoop at hstop ⊢; dsimp only at hstop ⊢
    split_ifs at hstop ⊢ with hlt
    · have hor : B < k0 * b ∨ J < k0 * j ∨ T < k0 * t := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt; omega
      have hz : ∑ k ∈ Finset.Icc k0 Kmax, g k = 0 := Finset.sum_eq_zero fun k hk => by
        have hkge : k0 ≤ k := (Finset.mem_Icc.mp hk).1
        have hor' : B < k * b ∨ J < k * j ∨ T < k * t := by
          rcases hor with h1 | h2 | h3
          · exact Or.inl (h1.trans_le (Nat.mul_le_mul_right b hkge))
          · exact Or.inr (Or.inl (h2.trans_le (Nat.mul_le_mul_right j hkge)))
          · exact Or.inr (Or.inr (h3.trans_le (Nat.mul_le_mul_right t hkge)))
        exact (hcap k (by omega)).1 hor'
      rw [hz, add_zero]
    · have hrec := ih (k0 + 1)
        (acc + (rReq M W_eff k0 - rReq M W_eff (k0 - 1)) *
          min symCount (box4Ub (B - k0 * b) (J - k0 * j) (T - k0 * t)))
        (by omega) hstop
      by_cases hleM : k0 ≤ Kmax
      · have hsp : Finset.Icc k0 Kmax = insert k0 (Finset.Icc (k0 + 1) Kmax) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hgk := (hcap k0 hk0).2
        omega
      · have h1 := Finset.Icc_eq_empty (by omega : ¬ k0 ≤ Kmax)
        have h2 := Finset.Icc_eq_empty (by omega : ¬ k0 + 1 ≤ Kmax)
        rw [h1, Finset.sum_empty]; rw [h2, Finset.sum_empty, add_zero] at hrec; omega

/-- **Exact `M`-Weighted `W_eff` Cut Layer Existence (`exists_layer_avoid_rReq`):**
    If `checkFactorFailBox4Weff B.box... M W_eff = true`, then there exists `r ∈ Icc 1 B.maxOrder`,
    `k : ℕ`, and `P ∈ B.U r` such that `rReq M W_eff k ≤ r` and `¬ (F ^ (k + 1) ∣ P)`.
    In particular, every `m ∈ [1..M]` satisfies `m * (r - m * k) ≥ W_eff`! -/
theorem exists_layer_avoid_rReq {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (F : GenJets) (hF0 : F ≠ 0)
    {b j t M W_eff : ℕ}
    (hb : b ≤ (shape4 F).b) (hj : j ≤ (shape4 F).j) (ht : t ≤ (shape4 F).t)
    (hchk : checkFactorFailBox4Weff B.box.b B.box.j B.box.t b j t B.symCount B.layerNeed M W_eff = true) :
    ∃ r ∈ Finset.Icc 1 B.maxOrder, ∃ k : ℕ, rReq M W_eff k ≤ r ∧ ∃ P ∈ B.U r, ¬ (F ^ (k + 1) ∣ P) := by
  by_contra hAll; push Not at hAll
  unfold checkFactorFailBox4Weff at hchk
  have hM0 : 1 ≤ M := by
    by_contra h0; push Not at h0
    have hM' : M = 0 := by omega
    simp [hM'] at hchk
  have hW0 : 1 ≤ W_eff := by
    by_contra h0; push Not at h0
    have hW' : W_eff = 0 := by omega
    simp [hW'] at hchk
  simp only [show M ≠ 0 by omega, show W_eff ≠ 0 by omega, decide_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, box4WeffTailFast_eq] at hchk
  -- Define block sum `g k = ∑ r ∈ Icc (rReq (k-1)) (rReq k - 1), if r ≤ B.maxOrder then B.d r else 0`
  let g (k : ℕ) : ℕ :=
    ∑ r ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1),
      if r ≤ B.maxOrder then B.d r else 0
  have hcap (k : ℕ) (hk : 1 ≤ k) :
      (B.box.b < k * b ∨ B.box.j < k * j ∨ B.box.t < k * t → g k = 0) ∧
      g k ≤ (rReq M W_eff k - rReq M W_eff (k - 1)) *
        min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) := by
    have hpt (r : ℕ) (hr_in : r ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)) :
        (B.box.b < k * b ∨ B.box.j < k * j ∨ B.box.t < k * t → (if r ≤ B.maxOrder then B.d r else 0) = 0) ∧
        (if r ≤ B.maxOrder then B.d r else 0) ≤
          min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) := by
      by_cases hle : r ≤ B.maxOrder
      · simp only [hle, ↓reduceIte]
        have hr_lo : rReq M W_eff (k - 1) ≤ r := (Finset.mem_Icc.mp hr_in).1
        have h1le : 1 ≤ r := by
          have := rReq_ge_add (W_eff := W_eff) hM0 (k - 1); omega
        have hr1 : r ∈ Finset.Icc 1 B.maxOrder := Finset.mem_Icc.mpr ⟨h1le, hle⟩
        refine bank_layer_dim_le_of_dvd B F hF0 hb hj ht hr1 fun P hPU => ?_
        have h := hAll r hr1 (k - 1) hr_lo P hPU
        rwa [Nat.sub_add_cancel hk] at h
      · simp only [hle, ↓reduceIte]; exact ⟨fun _ => trivial, Nat.zero_le _⟩
    constructor
    · intro hor
      exact Finset.sum_eq_zero fun r hr => (hpt r hr).1 hor
    · calc g k ≤ ∑ _ ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1),
              min B.symCount (box4Ub (B.box.b - k * b) (B.box.j - k * j) (B.box.t - k * t)) :=
            Finset.sum_le_sum fun r hr => (hpt r hr).2
        _ = (Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)).card * _ := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = (rReq M W_eff k - rReq M W_eff (k - 1)) * _ := by
            have hlt := rReq_strictMono (W_eff := W_eff) hM0 (k - 1)
            rw [Nat.sub_add_cancel hk] at hlt
            rw [Nat.card_Icc]; congr 1; omega
  have hsum_blocks :
      ∑ r ∈ Finset.Icc W_eff B.maxOrder, B.d r ≤ ∑ k ∈ Finset.Icc 1 (B.maxOrder + 1), g k := by
    have hcov : ∀ r ∈ Finset.Icc W_eff B.maxOrder,
        ∃ k ∈ Finset.Icc 1 (B.maxOrder + 1), r ∈ Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1) := by
      intro r hr
      have hr' := Finset.mem_Icc.mp hr
      have hex : ∃ k, r < rReq M W_eff k := ⟨r + 1, by have := rReq_ge_add (W_eff := W_eff) hM0 (r + 1); omega⟩
      classical
      let k := Nat.find hex
      have hk_spec : r < rReq M W_eff k := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, rReq_zero hM0] at hk_spec; omega
      have hk_prev : rReq M W_eff (k - 1) ≤ r := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex (by omega : k - 1 < k) hlt
      have hk_le : k ≤ B.maxOrder + 1 := by
        have := rReq_ge_add (W_eff := W_eff) hM0 (k - 1); omega
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, Finset.mem_Icc.mpr ⟨hk_prev, by omega⟩⟩
    have hsub : Finset.Icc W_eff B.maxOrder ⊆
        (Finset.Icc 1 (B.maxOrder + 1)).biUnion (fun k => Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)) := by
      intro r hr; obtain ⟨k, hk, hrk⟩ := hcov r hr
      exact Finset.mem_biUnion.mpr ⟨k, hk, hrk⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (B.maxOrder + 1) : Set ℕ)
        (fun k => Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro r hr₁ hr₂
      have h1 := Finset.mem_Icc.mp hr₁; have h2 := Finset.mem_Icc.mp hr₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := rReq_mono (W_eff := W_eff) hM0 (by omega : k₁ ≤ k₂ - 1)
        have hst := rReq_strictMono (W_eff := W_eff) hM0 (k₁ - 1)
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk₁).1] at hst; omega
      · have hm := rReq_mono (W_eff := W_eff) hM0 (by omega : k₂ ≤ k₁ - 1)
        have hst := rReq_strictMono (W_eff := W_eff) hM0 (k₂ - 1)
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk₂).1] at hst; omega
    calc ∑ r ∈ Finset.Icc W_eff B.maxOrder, B.d r
        = ∑ r ∈ Finset.Icc W_eff B.maxOrder, (if r ≤ B.maxOrder then B.d r else 0) :=
            Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_Icc.mp hr).2]
      _ ≤ ∑ r ∈ (Finset.Icc 1 (B.maxOrder + 1)).biUnion
              (fun k => Finset.Icc (rReq M W_eff (k - 1)) (rReq M W_eff k - 1)),
            (if r ≤ B.maxOrder then B.d r else 0) :=
            Finset.sum_le_sum_of_subset hsub
      _ = ∑ k ∈ Finset.Icc 1 (B.maxOrder + 1), g k := Finset.sum_biUnion hdisj
  have hsp : Finset.Icc 1 B.maxOrder =
      Finset.Icc 1 (min (W_eff - 1) B.maxOrder) ∪ Finset.Icc W_eff B.maxOrder := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj0 : Disjoint (Finset.Icc 1 (min (W_eff - 1) B.maxOrder)) (Finset.Icc W_eff B.maxOrder) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hhead : ∑ r ∈ Finset.Icc 1 (min (W_eff - 1) B.maxOrder), B.d r ≤ (W_eff - 1) * B.symCount := by
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 (min (W_eff - 1) B.maxOrder), B.symCount :=
            Finset.sum_le_sum fun r _ => B.hd_le r
      _ = min (W_eff - 1) B.maxOrder * B.symCount := by simp
      _ ≤ (W_eff - 1) * B.symCount := Nat.mul_le_mul_right _ (min_le_left _ _)
  have htail_le := box4WeffTailLoop_sound g hcap (B.maxOrder + 1)
    (box4MaxK B.box.b B.box.j B.box.t b j t) 1 0 le_rfl hchk.1
  rw [zero_add] at htail_le
  have htot := B.hsum
  rw [hsp, Finset.sum_union hdisj0] at htot
  omega

/-- Basis-exposing layer filtration for `U_24000` (`TrueWeightLE (rowGen r i) 4320000000`). -/
theorem row4_24000_basis_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (rowGen : ∀ r, Fin (d r) → Row 4),
      layerNeed24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d r ∧
      (∀ r, d r ≤ symCount24000) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder24000,
        LinearIndependent GenericField (fun i => toGen (rowGen r i)) ∧
        (∀ i, GenBankRow77 w 24000 primaryBox24000 jetColumns24000
          (cutoff24000 - (r - 1) * pr714Width77) (rowGen r i)) ∧
        (∀ i, ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r) := by
  obtain ⟨e, hli, hmem⟩ := row4_24000_primary_rank_77 w
  have hgen : ∀ i, GenBankRow77 w 24000 primaryBox24000 jetColumns24000
      (24000 * agreement6977 - 1) (e i) := fun i => by
    have hm_i := hmem i
    refine ⟨hm_i.1, hm_i.2.1, ?_, hm_i.2.2.2⟩
    intro u hu
    simpa only [jetColumns24000, Set.Finite.mem_toFinset] using hm_i.2.2.1 u hu
  have h := generic_basis_layers_77 hm 24000 (by decide) primaryBox24000 jetColumns24000
    sourceRank24000 maxOrder24000 layerNeed24000 (by decide) (by decide) ⟨e, hli, hgen⟩
  simpa only [Koala6978.Jet4.Row4Bank24000.jetColumns24000_card] using h

/-! ### Exact `decide +kernel` Shape Bounds for `G_230 = gcd(U_230(1))` and `Pers_PR22` -/

theorem chk_u230_fail_b87 : box4Ub (308 - 87) 129 43 < 10544360 := by decide
theorem chk_u230_fail_j18 : box4Ub (308 - 6) (129 - 18) 43 < 10544360 := by decide

/-- Per-`j` upper bound on `b` for any `G` dividing `U_230(1)` (`j ∈ 0..17`). -/
def g230MaxB (j : ℕ) : ℕ :=
  match j with
  | 0 => 86 | 1 => 83 | 2 => 79 | 3 => 76 | 4 => 72 | 5 => 68
  | 6 => 64 | 7 => 60 | 8 => 56 | 9 => 52 | 10 => 47 | 11 => 43
  | 12 => 38 | 13 => 33 | 14 => 28 | 15 => 22 | 16 => 16 | 17 => 11
  | _ => 0

theorem chk_u230_maxB :
    ∀ j ∈ Finset.range 18, box4Ub (308 - (g230MaxB j + 1)) (129 - j) 43 < 10544360 := by
  decide +kernel

theorem chk_u230_w17 :
    ∀ j ∈ Finset.range 18, g230MaxB j + 7 * j ≤ 130 := by
  decide

/-- **Global `G_230` Shape Cap (`gcd_u230_shape_bound`):**
    If `G ≠ 0` divides every `P ∈ B.U 1` in the `U_230` bank (`box = ⟨308, 129, 43⟩`, `B.d 1 ≥ 10544360`),
    then `(shape4 G).b ≤ 86 ∧ (shape4 G).j ≤ 17 ∧ (shape4 G).t ≤ 5 ∧ (shape4 G).b ≤ g230MaxB (shape4 G).j ∧
    (shape4 G).b + 7 * (shape4 G).j ≤ 130`. -/
theorem gcd_u230_shape_bound {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (hbox : B.box = ⟨308, 129, 43⟩)
    (h1 : 1 ∈ Finset.Icc 1 B.maxOrder) (hd1 : 10544360 ≤ B.d 1)
    (G : GenJets) (hG0 : G ≠ 0) (hdvd : ∀ P ∈ B.U 1, G ∣ P) :
    (shape4 G).b ≤ 86 ∧ (shape4 G).j ≤ 17 ∧ (shape4 G).t ≤ 5 ∧
      (shape4 G).b ≤ g230MaxB (shape4 G).j ∧ (shape4 G).b + 7 * (shape4 G).j ≤ 130 := by
  have hdvd1 : ∀ P ∈ B.U 1, G ^ 1 ∣ P := fun P hP => by simpa only [pow_one] using hdvd P hP
  have h3t := shape4_three_t_le_j G
  have h2b := shape4_j_le_two_b_add_t G
  have hfail {b0 j0 t0 : ℕ} (hb0 : b0 ≤ (shape4 G).b) (hj0 : j0 ≤ (shape4 G).j) (ht0 : t0 ≤ (shape4 G).t)
      (hlt : box4Ub (308 - b0) (129 - j0) (43 - t0) < 10544360) : False := by
    have hcap := (bank_layer_dim_le_of_dvd B G hG0 hb0 hj0 ht0 h1 hdvd1).2
    rw [hbox] at hcap; dsimp only at hcap
    simp only [one_mul] at hcap
    have : B.d 1 ≤ box4Ub (308 - b0) (129 - j0) (43 - t0) := hcap.trans (min_le_right _ _)
    omega
  have hb86 : (shape4 G).b ≤ 86 := by
    by_contra hgt; push Not at hgt
    exact hfail (b0 := 87) (j0 := 0) (t0 := 0) (by omega) (Nat.zero_le _) (Nat.zero_le _) chk_u230_fail_b87
  have hj17 : (shape4 G).j ≤ 17 := by
    by_contra hgt; push Not at hgt
    exact hfail (b0 := 6) (j0 := 18) (t0 := 0) (by omega) (by omega) (Nat.zero_le _) chk_u230_fail_j18
  have ht5 : (shape4 G).t ≤ 5 := by omega
  have hb_max : (shape4 G).b ≤ g230MaxB (shape4 G).j := by
    by_contra hgt; push Not at hgt
    have hlt := chk_u230_maxB (shape4 G).j (Finset.mem_range.mpr (by omega))
    exact hfail (b0 := g230MaxB (shape4 G).j + 1) (j0 := (shape4 G).j) (t0 := 0)
      (by omega) le_rfl (Nat.zero_le _) hlt
  have hw17 : (shape4 G).b + 7 * (shape4 G).j ≤ 130 := by
    have hle := chk_u230_w17 (shape4 G).j (Finset.mem_range.mpr (by omega)); omega
  exact ⟨hb86, hj17, ht5, hb_max, hw17⟩

theorem chk_pr22_fail_81_0_0 :
    checkFactorFailBox4 4024 1679 500 81 0 0 427286700047 pr714LayerNeed77 22 = true := by decide +kernel

theorem chk_pr22_fail_7_21_0 :
    checkFactorFailBox4 4024 1679 500 7 21 0 427286700047 pr714LayerNeed77 22 = true := by decide +kernel

/-- **Exact `Pers_PR22` Shape Cap:** Any nonzero `F : GenJets` (including the full product of all
    coprime `Pers_PR22` factors) kept in `U_PR @ 22` has `b ≤ 80 ∧ j ≤ 20 ∧ t ≤ 6`. -/
theorem kept_pr22_shape {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (hbox : B.box = ⟨4024, 1679, 500⟩) (hsym : B.symCount = 427286700047)
    (hneed : B.layerNeed = pr714LayerNeed77) (hsh : B.shift = 22)
    (F : GenJets) (hF0 : F ≠ 0) (hkept : IsKeptFactor B F) :
    (shape4 F).b ≤ 80 ∧ (shape4 F).j ≤ 20 ∧ (shape4 F).t ≤ 6 := by
  have h3t := shape4_three_t_le_j F
  have h2b := shape4_j_le_two_b_add_t F
  have hfail {b j t : ℕ} (hb : b ≤ (shape4 F).b) (hj : j ≤ (shape4 F).j) (ht : t ≤ (shape4 F).t)
      (hc : checkFactorFailBox4 4024 1679 500 b j t 427286700047 pr714LayerNeed77 22 = true) : False :=
    not_isKeptFactor_of_box4Ub_lt B F hF0 hb hj ht (by rw [hbox, hsym, hneed, hsh]; exact hc) hkept
  have hb80 : (shape4 F).b ≤ 80 := by
    by_contra hgt; push Not at hgt
    exact hfail (b := 81) (j := 0) (t := 0) (by omega) (Nat.zero_le _) (Nat.zero_le _) chk_pr22_fail_81_0_0
  have hj20 : (shape4 F).j ≤ 20 := by
    by_contra hgt; push Not at hgt
    exact hfail (b := 7) (j := 21) (t := 0) (by omega) (by omega) (Nat.zero_le _) chk_pr22_fail_7_21_0
  exact ⟨hb80, hj20, by omega⟩

end ForcedL1

end
end Koala6978.Jet4.Subcase2bBoxUb
