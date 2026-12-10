import ProximityPrize.SubmissionLower.Left2276Base

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-!
# Exact O(1) Ambient Box Column Counts (`ambCount12Exact` and `ambCount4Exact`)

Proves bit-exact (`DIFF = 0`) O(1) closed-form formulas for:
- `Left2276Bank12072.ambCount12 b j t` (Bank 12: `B = 12072, J = 5179, T = 1726`)
- `Low6969GateBox.ambCount b j t` (Bank 4: `B = 4024, J = 1679, T = 500`)

Uses a single generic period-6 polynomial summation theorem `sumDenAP` for arithmetic progressions
`∑_{k=0}^{n-1} denN (a + s * k)` plus exact decomposition into:
- `I1 = [0, e1)` (`gradeCap q = q`, 1 call to `sumCappedAP`),
- `I2 = [e1, e2)` (`gradeCap q >= jc`, 1 multiplication `(e2 - e1) * cappedN jc jc tc`),
- `I3 = [e2, N)` (25 residue classes mod 25 with step 27 or 26, at most 25 calls to `sumCappedAP`).

Evaluates every box count in O(1) arithmetic operations inside `decide +kernel` with zero loss.
-/

namespace Koala6974.Left2276ExactAmb

open Low6969GateCell (denN dg cumPV cumQV cumP cumQ cappedN capped_eq)
open scoped BigOperators

/-! ### 1. Exact Period-6 Summation of `denN` Along Any Arithmetic Progression -/

def denN2Poly (r q : ℕ) : ℕ :=
  match r with
  | 0 => 2 + 11 * q + 21 * q * q + 12 * q * q * q
  | 1 => 4 + 19 * q + 27 * q * q + 12 * q * q * q
  | 2 => 8 + 29 * q + 33 * q * q + 12 * q * q * q
  | 3 => 14 + 41 * q + 39 * q * q + 12 * q * q * q
  | 4 => 22 + 55 * q + 45 * q * q + 12 * q * q * q
  | _ => 32 + 71 * q + 51 * q * q + 12 * q * q * q

private theorem two_mul_div2_mul_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hd : 2 ∣ (m + 1) * m := by
      rw [Nat.mul_comm]
      exact (Nat.even_mul_succ_self m).two_dvd
    exact Nat.mul_div_cancel' hd

private theorem two_mul_div2_mul_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have hd : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  exact Nat.mul_div_cancel' hd

theorem two_mul_denN_eq (u : ℕ) : 2 * denN u = denN2Poly (u % 6) (u / 6) := by
  unfold denN denN2Poly
  have hr : u % 6 < 6 := Nat.mod_lt u (by decide)
  have hq2 := two_mul_div2_mul_pred (u / 6)
  generalize u % 6 = r at hr ⊢
  generalize u / 6 = q at hq2 ⊢
  rcases q with _ | _ | q
  · interval_cases r <;> decide
  · interval_cases r <;> decide
  · have hq2' : 2 * ((q + 1 + 1) * (q + 1) / 2) = (q + 1 + 1) * (q + 1) := by simpa using hq2
    have hqsub : q + 1 + 1 - 2 = q := by omega
    interval_cases r <;> (
      simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
        Nat.add_sub_cancel, hqsub]
      nlinarith [hq2']
    )

def denCoeffs (r : ℕ) : ℕ × ℕ × ℕ :=
  match r with
  | 0 => (2, 11, 21)
  | 1 => (4, 19, 27)
  | 2 => (8, 29, 33)
  | 3 => (14, 41, 39)
  | 4 => (22, 55, 45)
  | _ => (32, 71, 51)

private theorem denN2Poly_eq_coeffs (r q : ℕ) :
    denN2Poly r q =
      (denCoeffs r).1 + (denCoeffs r).2.1 * q + (denCoeffs r).2.2 * q * q + 12 * q * q * q := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

def sumDenClass2 (r q0 s cnt : ℕ) : ℕ :=
  let c := denCoeffs r
  let k0 := c.1
  let k1 := c.2.1
  let k2 := c.2.2
  let p1 := cnt * (cnt - 1) / 2
  let p2 := cnt * (cnt - 1) * (2 * cnt - 1) / 6
  let p3 := p1 * p1
  let b0 := k0 + k1 * q0 + k2 * q0 * q0 + 12 * q0 * q0 * q0
  let b1 := (k1 + 2 * k2 * q0 + 36 * q0 * q0) * s
  let b2 := (k2 + 36 * q0) * s * s
  let b3 := 12 * s * s * s
  b0 * cnt + b1 * p1 + b2 * p2 + b3 * p3

private theorem six_dvd_sq_sum (n : ℕ) : 6 ∣ n * (n - 1) * (2 * n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h2 : 2 ∣ (m + 1) * m := by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
    have h2' : 2 ∣ (m + 1) * m * (2 * (m + 1) - 1) := dvd_mul_of_dvd_left h2 _
    have h3 : 3 ∣ (m + 1) * m * (2 * (m + 1) - 1) := by
      have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hm with h | h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _) _
      · refine dvd_mul_of_dvd_right ?_ _
        omega
      · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
        omega
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2' h3

private theorem six_mul_p2 (n : ℕ) :
    6 * (n * (n - 1) * (2 * n - 1) / 6) = n * (n - 1) * (2 * n - 1) :=
  Nat.mul_div_cancel' (six_dvd_sq_sum n)

private theorem sumDenClass2_succ (r q0 s n : ℕ) :
    sumDenClass2 r q0 s (n + 1) = sumDenClass2 r q0 s n + denN2Poly r (q0 + s * n) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12)
  rw [Nat.mul_add, denN2Poly_eq_coeffs]
  unfold sumDenClass2
  dsimp only
  set k0 := (denCoeffs r).1
  set k1 := (denCoeffs r).2.1
  set k2 := (denCoeffs r).2.2
  have h1a := two_mul_div2_mul_pred (n + 1)
  have h1b := two_mul_div2_mul_pred n
  have h2a := six_mul_p2 (n + 1)
  have h2b := six_mul_p2 n
  set p1a := (n + 1) * (n + 1 - 1) / 2
  set p1b := n * (n - 1) / 2
  set p2a := (n + 1) * (n + 1 - 1) * (2 * (n + 1) - 1) / 6
  set p2b := n * (n - 1) * (2 * n - 1) / 6
  have hp1 : p1a = p1b + n := by
    have : 2 * p1a = 2 * (p1b + n) := by
      rw [Nat.mul_add, h1a, h1b]
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have hp2 : p2a = p2b + n * n := by
    have : 6 * p2a = 6 * (p2b + n * n) := by
      rw [Nat.mul_add, h2a, h2b]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        ring
    omega
  have hp3 : p1a * p1a = p1b * p1b + n * n * n := by
    have h2b' : 2 * p1b + n = n * n := by
      rw [h1b]
      cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hp1]
    calc (p1b + n) * (p1b + n) = p1b * p1b + (2 * p1b + n) * n := by ring
      _ = p1b * p1b + n * n * n := by rw [h2b']
  rw [hp3, hp1, hp2]
  ring

theorem sumDenClass2_eq (r q0 s cnt : ℕ) :
    sumDenClass2 r q0 s cnt = ∑ j ∈ Finset.range cnt, denN2Poly r (q0 + s * j) := by
  induction cnt with
  | zero => simp [sumDenClass2]
  | succ n ih => rw [sumDenClass2_succ, ih, Finset.sum_range_succ]

def sumDenClassTerm (a s n m : ℕ) : ℕ :=
  if m < n then
    sumDenClass2 ((a + s * m) % 6) ((a + s * m) / 6) s ((n - 1 - m) / 6 + 1)
  else 0

def sumDenAP2 (a s n : ℕ) : ℕ :=
  sumDenClassTerm a s n 0 + sumDenClassTerm a s n 1 + sumDenClassTerm a s n 2 +
  sumDenClassTerm a s n 3 + sumDenClassTerm a s n 4 + sumDenClassTerm a s n 5

def sumDenAP (a s n : ℕ) : ℕ := sumDenAP2 a s n / 2

private theorem sumDenClassTerm_step_eq (a s n m : ℕ) (hm : m < 6) (h : n % 6 = m) :
    sumDenClassTerm a s (n + 1) m = sumDenClassTerm a s n m + 2 * denN (a + s * n) := by
  unfold sumDenClassTerm
  have hlt : m < n + 1 := by omega
  rw [ite_eq_left hlt]
  have hcnt : (n + 1 - 1 - m) / 6 = n / 6 := by omega
  have hmod : (a + s * m) % 6 = (a + s * n) % 6 := by
    have : a + s * n = a + s * m + 6 * (s * (n / 6)) := by
      have hn : n = m + 6 * (n / 6) := by omega
      conv_lhs => rw [hn]
      ring
    rw [this, Nat.add_mul_mod_self_left]
  have hdiv : (a + s * m) / 6 + s * (n / 6) = (a + s * n) / 6 := by
    have : a + s * n = a + s * m + 6 * (s * (n / 6)) := by
      have hn : n = m + 6 * (n / 6) := by omega
      conv_lhs => rw [hn]
      ring
    rw [this, Nat.add_mul_div_left _ _ (by decide : 0 < 6)]
  by_cases hmn : m < n
  · rw [ite_eq_left hmn, hcnt]
    have hprev : (n - 1 - m) / 6 + 1 = n / 6 := by omega
    rw [hprev, sumDenClass2_succ, hmod, hdiv, two_mul_denN_eq]
  · rw [ite_eq_right hmn, zero_add]
    have hn0 : n / 6 = 0 := by omega
    have hnm : n = m := by omega
    rw [hcnt, hn0, zero_add, sumDenClass2_succ]
    simp only [sumDenClass2, mul_zero, zero_mul, add_zero, zero_add, Nat.zero_div, hnm]
    exact (two_mul_denN_eq (a + s * m)).symm

private theorem sumDenClassTerm_step_ne (a s n m : ℕ) (hm : m < 6) (h : n % 6 ≠ m) :
    sumDenClassTerm a s (n + 1) m = sumDenClassTerm a s n m := by
  unfold sumDenClassTerm
  by_cases hmn : m < n
  · have hlt : m < n + 1 := by omega
    rw [ite_eq_left hlt, ite_eq_left hmn]
    congr 1
    omega
  · have hnlt : ¬ m < n + 1 := by omega
    rw [ite_eq_right hnlt, ite_eq_right hmn]

private theorem sumDenAP2_succ (a s n : ℕ) :
    sumDenAP2 a s (n + 1) = sumDenAP2 a s n + 2 * denN (a + s * n) := by
  unfold sumDenAP2
  have hr : n % 6 < 6 := Nat.mod_lt n (by decide)
  have h0 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h0 with h | h | h | h | h | h
  · rw [sumDenClassTerm_step_eq a s n 0 (by decide) h,
        sumDenClassTerm_step_ne a s n 1 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 2 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 3 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 4 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 5 (by decide) (by omega)]; ring
  · rw [sumDenClassTerm_step_ne a s n 0 (by decide) (by omega),
        sumDenClassTerm_step_eq a s n 1 (by decide) h,
        sumDenClassTerm_step_ne a s n 2 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 3 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 4 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 5 (by decide) (by omega)]; ring
  · rw [sumDenClassTerm_step_ne a s n 0 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 1 (by decide) (by omega),
        sumDenClassTerm_step_eq a s n 2 (by decide) h,
        sumDenClassTerm_step_ne a s n 3 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 4 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 5 (by decide) (by omega)]; ring
  · rw [sumDenClassTerm_step_ne a s n 0 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 1 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 2 (by decide) (by omega),
        sumDenClassTerm_step_eq a s n 3 (by decide) h,
        sumDenClassTerm_step_ne a s n 4 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 5 (by decide) (by omega)]; ring
  · rw [sumDenClassTerm_step_ne a s n 0 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 1 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 2 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 3 (by decide) (by omega),
        sumDenClassTerm_step_eq a s n 4 (by decide) h,
        sumDenClassTerm_step_ne a s n 5 (by decide) (by omega)]; ring
  · rw [sumDenClassTerm_step_ne a s n 0 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 1 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 2 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 3 (by decide) (by omega),
        sumDenClassTerm_step_ne a s n 4 (by decide) (by omega),
        sumDenClassTerm_step_eq a s n 5 (by decide) h]; ring

theorem sumDenAP_eq (a s n : ℕ) :
    sumDenAP a s n = ∑ k ∈ Finset.range n, denN (a + s * k) := by
  have h2 : sumDenAP2 a s n = 2 * ∑ k ∈ Finset.range n, denN (a + s * k) := by
    induction n with
    | zero => simp [sumDenAP2, sumDenClassTerm]
    | succ k ih => rw [sumDenAP2_succ, ih, Finset.sum_range_succ, Nat.mul_add]
  unfold sumDenAP
  rw [h2, Nat.mul_div_right _ (by decide : 0 < 2)]

/-! ### 2. Shifted Increasing / Decreasing `dg` Sums and `sumCumAP` / `sumCappedAP` -/

def sumDgInc (v0 c0 s n : ℕ) : ℕ :=
  if n = 0 then 0
  else if c0 ≤ v0 then sumDenAP (v0 - c0) s n
  else if s = 0 then 0
  else
    let k0 := (c0 - v0 + s - 1) / s
    if n ≤ k0 then 0 else sumDenAP (v0 + s * k0 - c0) s (n - k0)

theorem sumDgInc_eq (v0 c0 s n : ℕ) :
    sumDgInc v0 c0 s n = ∑ k ∈ Finset.range n, dg (v0 + s * k) c0 := by
  have hdg (k : ℕ) : dg (v0 + s * k) c0 = if c0 ≤ v0 + s * k then denN (v0 + s * k - c0) else 0 := by
    unfold dg
    by_cases h : c0 ≤ v0 + s * k
    · simp [Nat.ble_eq_true_of_le h, h]
    · have hb : Nat.ble c0 (v0 + s * k) = false := by
        cases e : Nat.ble c0 (v0 + s * k)
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true e) h
      simp [hb, h]
  simp_rw [hdg]
  unfold sumDgInc
  dsimp only
  split_ifs with hn hle hs hnk
  · subst hn; simp
  · rw [sumDenAP_eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [ite_eq_left (by omega)]
    congr 1; omega
  · subst hs
    symm; apply Finset.sum_eq_zero; intro k _
    rw [zero_mul, add_zero, ite_eq_right hle]
  · symm; apply Finset.sum_eq_zero; intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hks : s * k < c0 - v0 := by
      have : k < (c0 - v0 + s - 1) / s := lt_of_lt_of_le hkn hnk
      have hpos : 0 < s := Nat.pos_of_ne_zero hs
      have hmul := Nat.lt_iff_add_one_le.mp this
      have hdiv := (Nat.le_div_iff_mul_le hpos).mp hmul
      have : s * k + s = (k + 1) * s := by ring
      omega
    rw [ite_eq_right (by omega)]
  · set k0 := (c0 - v0 + s - 1) / s
    have hpos : 0 < s := Nat.pos_of_ne_zero hs
    have hge : c0 ≤ v0 + s * k0 := by
      have h1 : c0 - v0 ≤ s * k0 := by
        have hdm : s * k0 + (c0 - v0 + s - 1) % s = c0 - v0 + s - 1 := Nat.div_add_mod (c0 - v0 + s - 1) s
        have hlt := Nat.mod_lt (c0 - v0 + s - 1) hpos
        omega
      omega
    have hk0n : k0 ≤ n := by omega
    conv_rhs => rw [← Nat.add_sub_of_le hk0n, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range k0, (if c0 ≤ v0 + s * x then denN (v0 + s * x - c0) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hxk : x < k0 := Finset.mem_range.mp hx
      have hlt : s * x < c0 - v0 := by
        have h1 : x + 1 ≤ (c0 - v0 + s - 1) / s := hxk
        have h2 := (Nat.le_div_iff_mul_le hpos).mp h1
        have : s * x + s = (x + 1) * s := by ring
        omega
      rw [ite_eq_right (by omega)]
    rw [hzero, zero_add, sumDenAP_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [ite_eq_left (by nlinarith)]
    congr 1; rw [Nat.mul_add]; omega

def sumDgDec (v0 c0 s n : ℕ) : ℕ :=
  if n = 0 ∨ v0 < c0 then 0
  else if s = 0 then n * denN (v0 - c0)
  else
    let cnt := min n ((v0 - c0) / s + 1)
    sumDenAP (v0 - c0 - s * (cnt - 1)) s cnt

theorem sumDgDec_eq (v0 c0 s n : ℕ) :
    sumDgDec v0 c0 s n = ∑ k ∈ Finset.range n, dg v0 (c0 + s * k) := by
  have hdg (k : ℕ) : dg v0 (c0 + s * k) = if c0 + s * k ≤ v0 then denN (v0 - (c0 + s * k)) else 0 := by
    unfold dg
    by_cases h : c0 + s * k ≤ v0
    · simp [Nat.ble_eq_true_of_le h, h]
    · have hb : Nat.ble (c0 + s * k) v0 = false := by
        cases e : Nat.ble (c0 + s * k) v0
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true e) h
      simp [hb, h]
  simp_rw [hdg]
  unfold sumDgDec
  split_ifs with h0 hs
  · rcases h0 with rfl | hlt
    · simp
    · symm; apply Finset.sum_eq_zero; intro k _; rw [ite_eq_right (by omega)]
  · subst hs
    have hle : c0 ≤ v0 := by omega
    simp [hle]
  · push Not at h0
    have hpos : 0 < s := Nat.pos_of_ne_zero hs
    set cnt := min n ((v0 - c0) / s + 1)
    have hcnt_le : cnt ≤ n := min_le_left _ _
    have hcnt_pos : 1 ≤ cnt := le_min (by omega) (Nat.succ_pos _)
    have hbound : s * (cnt - 1) ≤ v0 - c0 := by
      have : cnt - 1 ≤ (v0 - c0) / s := Nat.sub_le_of_le_add (min_le_right n ((v0 - c0) / s + 1))
      have h1 := Nat.mul_le_mul_left s this
      exact h1.trans (Nat.mul_div_le (v0 - c0) s)
    rw [← Nat.add_sub_of_le hcnt_le, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range (n - cnt),
        (if c0 + s * (cnt + x) ≤ v0 then denN (v0 - (c0 + s * (cnt + x))) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hlt : cnt < n := by have := Finset.mem_range.mp hx; omega
      have hceq : cnt = (v0 - c0) / s + 1 := by
        have hmc : cnt = n ∨ cnt = (v0 - c0) / s + 1 := min_choice n ((v0 - c0) / s + 1); omega
      have hgt : v0 - c0 < s * (cnt + x) := by
        have hdm := Nat.div_add_mod (v0 - c0) s
        have hmod := Nat.mod_lt (v0 - c0) hpos
        nlinarith
      rw [ite_eq_right (by omega)]
    rw [htail, add_zero, sumDenAP_eq]
    rw [← Finset.sum_range_reflect (fun k => if c0 + s * k ≤ v0 then denN (v0 - (c0 + s * k)) else 0) cnt]
    apply Finset.sum_congr rfl
    intro j hj
    have hjc : j < cnt := Finset.mem_range.mp hj
    have hk : cnt - 1 - j ≤ cnt - 1 := by omega
    have hle' : c0 + s * (cnt - 1 - j) ≤ v0 := by
      have := Nat.mul_le_mul_left s hk
      omega
    rw [ite_eq_left hle']
    congr 1
    have : s * (cnt - 1 - j) + s * j = s * (cnt - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

def sumCumAP (a s n u : ℕ) : ℤ :=
  if n = 0 then 0
  else
    let kLo := if u < 3 * a then 0 else min n ((u - 3 * a) / (3 * s) + 1)
    let part1 : ℤ :=
      if kLo = 0 then 0
      else
        ((sumDenAP (3 * a) (3 * s) kLo + sumDgInc a 3 s kLo +
          sumDgInc a 4 s kLo + sumDgInc a 5 s kLo : ℕ) : ℤ) -
        ((sumDgInc (2 * a) 1 (2 * s) kLo + sumDgInc (2 * a) 2 (2 * s) kLo +
          sumDgInc (2 * a) 3 (2 * s) kLo : ℕ) : ℤ)
    let n2 := n - kLo
    let a2 := a + s * kLo
    let part2 : ℤ :=
      if n2 = 0 then 0
      else
        ((n2 * denN u + sumDgDec u (2 * a2 + 3) (2 * s) n2 +
          sumDgDec u (2 * a2 + 4) (2 * s) n2 + sumDgDec u (2 * a2 + 5) (2 * s) n2 : ℕ) : ℤ) -
        ((sumDgDec u (a2 + 1) s n2 + sumDgDec u (a2 + 2) s n2 +
          sumDgDec u (a2 + 3) s n2 + sumDgDec u (3 * a2 + 6) (3 * s) n2 : ℕ) : ℤ)
    part1 + part2

private theorem dg_sub_eq (a b c : ℕ) (h : b ≤ a) : dg a (b + c) = dg (a - b) c := by
  unfold dg
  by_cases h1 : b + c ≤ a
  · have h2 : c ≤ a - b := by omega
    simp only [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Bool.cond_true]
    congr 1; omega
  · have h2 : ¬ c ≤ a - b := by omega
    have hb1 : Nat.ble (b + c) a = false := by
      cases e : Nat.ble (b + c) a
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h1
    have hb2 : Nat.ble c (a - b) = false := by
      cases e : Nat.ble c (a - b)
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h2
    simp [hb1, hb2]

private theorem dg_zero_of_lt (a b : ℕ) (h : a < b) : dg a b = 0 := by
  unfold dg
  have hb : Nat.ble b a = false := by
    cases e : Nat.ble b a
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
  simp [hb]

theorem sumCumAP_eq (a s n u : ℕ) (hs : 0 < s) :
    sumCumAP a s n u = ∑ k ∈ Finset.range n, ((cumP (a + s * k) u : ℤ) - (cumQ (a + s * k) u : ℤ)) := by
  by_cases hn : n = 0
  · subst hn; simp [sumCumAP]
  unfold sumCumAP
  rw [ite_eq_right hn]
  dsimp only
  set kLo := if u < 3 * a then 0 else min n ((u - 3 * a) / (3 * s) + 1)
  have hkLo_le : kLo ≤ n := by
    dsimp only [kLo]; split_ifs
    · exact Nat.zero_le _
    · exact min_le_left _ _
  conv_rhs => rw [← Nat.add_sub_of_le hkLo_le, Finset.sum_range_add]
  have hp1 :
      (if kLo = 0 then (0 : ℤ)
       else ((sumDenAP (3 * a) (3 * s) kLo + sumDgInc a 3 s kLo +
             sumDgInc a 4 s kLo + sumDgInc a 5 s kLo : ℕ) : ℤ) -
            ((sumDgInc (2 * a) 1 (2 * s) kLo + sumDgInc (2 * a) 2 (2 * s) kLo +
             sumDgInc (2 * a) 3 (2 * s) kLo : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range kLo, ((cumP (a + s * k) u : ℤ) - (cumQ (a + s * k) u : ℤ)) := by
    split_ifs with hk0
    · rw [hk0]; simp
    rw [sumDenAP_eq, sumDgInc_eq, sumDgInc_eq, sumDgInc_eq, sumDgInc_eq, sumDgInc_eq, sumDgInc_eq]
    push_cast
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : 3 * (a + s * k) ≤ u := by
      have hk' : k < kLo := Finset.mem_range.mp hk
      by_cases hua : u < 3 * a
      · have hkLo0 : kLo = 0 := ite_eq_left hua; omega
      · have hkLo_eq : kLo = min n ((u - 3 * a) / (3 * s) + 1) := ite_eq_right hua
        have h1 : k ≤ (u - 3 * a) / (3 * s) := by
          have := min_le_right n ((u - 3 * a) / (3 * s) + 1); omega
        have h2 := Nat.mul_le_mul_left (3 * s) h1
        have h3 := h2.trans (Nat.mul_div_le (u - 3 * a) (3 * s))
        have : 3 * (a + s * k) = 3 * a + 3 * s * k := by ring
        omega
    set d := a + s * k
    have hmin : min u (3 * d) = 3 * d := min_eq_right hkle
    unfold cumP cumQ cumPV cumQV
    rw [hmin]
    have hd0 : dg (3 * d) 0 = denN (3 * a + 3 * s * k) := by
      unfold dg; simp [Nat.ble_eq]; congr 1; ring
    have hd1 : dg (3 * d) (2 * d + 3) = dg (a + s * k) 3 := by
      rw [dg_sub_eq (3 * d) (2 * d) 3 (by omega)]; congr 1; omega
    have hd2 : dg (3 * d) (2 * d + 4) = dg (a + s * k) 4 := by
      rw [dg_sub_eq (3 * d) (2 * d) 4 (by omega)]; congr 1; omega
    have hd3 : dg (3 * d) (2 * d + 5) = dg (a + s * k) 5 := by
      rw [dg_sub_eq (3 * d) (2 * d) 5 (by omega)]; congr 1; omega
    have hq1 : dg (3 * d) (d + 1) = dg (2 * a + 2 * s * k) 1 := by
      rw [dg_sub_eq (3 * d) d 1 (by omega)]
      have h3d : 3 * d - d = 2 * a + 2 * s * k := by
        have : 3 * d - d = 2 * d := by omega
        rw [this]; dsimp only [d]; ring
      rw [h3d]
    have hq2 : dg (3 * d) (d + 2) = dg (2 * a + 2 * s * k) 2 := by
      rw [dg_sub_eq (3 * d) d 2 (by omega)]
      have h3d : 3 * d - d = 2 * a + 2 * s * k := by
        have : 3 * d - d = 2 * d := by omega
        rw [this]; dsimp only [d]; ring
      rw [h3d]
    have hq3 : dg (3 * d) (d + 3) = dg (2 * a + 2 * s * k) 3 := by
      rw [dg_sub_eq (3 * d) d 3 (by omega)]
      have h3d : 3 * d - d = 2 * a + 2 * s * k := by
        have : 3 * d - d = 2 * d := by omega
        rw [this]; dsimp only [d]; ring
      rw [h3d]
    have hq4 : dg (3 * d) (3 * d + 6) = 0 := dg_zero_of_lt _ _ (by omega)
    rw [hd0, hd1, hd2, hd3, hq1, hq2, hq3, hq4, add_zero]
    push_cast; ring
  have hp2 :
      (if n - kLo = 0 then (0 : ℤ)
       else (((n - kLo) * denN u + sumDgDec u (2 * (a + s * kLo) + 3) (2 * s) (n - kLo) +
             sumDgDec u (2 * (a + s * kLo) + 4) (2 * s) (n - kLo) +
             sumDgDec u (2 * (a + s * kLo) + 5) (2 * s) (n - kLo) : ℕ) : ℤ) -
            ((sumDgDec u (a + s * kLo + 1) s (n - kLo) +
             sumDgDec u (a + s * kLo + 2) s (n - kLo) +
             sumDgDec u (a + s * kLo + 3) s (n - kLo) +
             sumDgDec u (3 * (a + s * kLo) + 6) (3 * s) (n - kLo) : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range (n - kLo),
        ((cumP (a + s * (kLo + j)) u : ℤ) - (cumQ (a + s * (kLo + j)) u : ℤ)) := by
    split_ifs with hn2
    · rw [hn2]; simp
    rw [sumDgDec_eq, sumDgDec_eq, sumDgDec_eq, sumDgDec_eq, sumDgDec_eq, sumDgDec_eq, sumDgDec_eq]
    have hconst : (n - kLo) * denN u = ∑ _j ∈ Finset.range (n - kLo), denN u := by simp
    rw [hconst]
    push_cast
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hge : u ≤ 3 * (a + s * (kLo + j)) := by
      by_cases hua : u < 3 * a
      · have hkLo0 : kLo = 0 := ite_eq_left hua; rw [hkLo0]; nlinarith
      · have hkLo_eq : kLo = min n ((u - 3 * a) / (3 * s) + 1) := ite_eq_right hua
        have hmc : kLo = n ∨ kLo = (u - 3 * a) / (3 * s) + 1 := hkLo_eq ▸ min_choice n _
        have hkLo_val : kLo = (u - 3 * a) / (3 * s) + 1 := by omega
        rw [hkLo_val]
        have hdm := Nat.div_add_mod (u - 3 * a) (3 * s)
        have hmod := Nat.mod_lt (u - 3 * a) (by omega : 0 < 3 * s)
        have hexp : 3 * (a + s * ((u - 3 * a) / (3 * s) + 1 + j)) =
            3 * a + 3 * s * ((u - 3 * a) / (3 * s)) + 3 * s + 3 * s * j := by ring
        omega
    set d := a + s * (kLo + j)
    have hmin : min u (3 * d) = u := min_eq_left hge
    unfold cumP cumQ cumPV cumQV
    rw [hmin]
    have hd0 : dg u 0 = denN u := by unfold dg; simp [Nat.ble_eq]
    have e1 : 2 * d + 3 = 2 * (a + s * kLo) + 3 + 2 * s * j := by dsimp only [d]; ring
    have e2 : 2 * d + 4 = 2 * (a + s * kLo) + 4 + 2 * s * j := by dsimp only [d]; ring
    have e3 : 2 * d + 5 = 2 * (a + s * kLo) + 5 + 2 * s * j := by dsimp only [d]; ring
    have f1 : d + 1 = a + s * kLo + 1 + s * j := by dsimp only [d]; ring
    have f2 : d + 2 = a + s * kLo + 2 + s * j := by dsimp only [d]; ring
    have f3 : d + 3 = a + s * kLo + 3 + s * j := by dsimp only [d]; ring
    have f4 : 3 * d + 6 = 3 * (a + s * kLo) + 6 + 3 * s * j := by dsimp only [d]; ring
    rw [hd0, e1, e2, e3, f1, f2, f3, f4]
    push_cast; ring
  rw [hp1, hp2]

def sumCappedAP (a s n u c : ℕ) : ℤ :=
  if n = 0 then 0
  else
    let base := sumCumAP a s n u
    if 3 * (c + 1) ≤ u then
      let k0 := if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s
      if n ≤ k0 then base
      else base - sumCumAP (a + s * k0 - (c + 1)) s (n - k0) (u - 3 * (c + 1))
    else base

theorem sumCappedAP_eq (a s n u c : ℕ) (hs : 0 < s) :
    sumCappedAP a s n u c = ∑ k ∈ Finset.range n, cappedN (a + s * k) u c := by
  by_cases hn : n = 0
  · subst hn; simp [sumCappedAP]
  unfold sumCappedAP
  rw [ite_eq_right hn]
  dsimp only
  by_cases h3c : 3 * (c + 1) ≤ u
  · rw [ite_eq_left h3c]
    have hsub :
        (if n ≤ (if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s) then sumCumAP a s n u
         else sumCumAP a s n u -
           sumCumAP (a + s * (if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s) - (c + 1)) s
             (n - (if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s)) (u - 3 * (c + 1))) =
        ∑ k ∈ Finset.range n, cappedN (a + s * k) u c := by
      set k0 := if c + 1 ≤ a then 0 else (c + 1 - a + s - 1) / s
      have hk0_lt (k : ℕ) (hk : k < k0) : a + s * k < c + 1 := by
        by_cases hca : c + 1 ≤ a
        · have : k0 = 0 := ite_eq_left hca; omega
        · have : k0 = (c + 1 - a + s - 1) / s := ite_eq_right hca
          have h1 : k + 1 ≤ (c + 1 - a + s - 1) / s := by omega
          have h2 := (Nat.le_div_iff_mul_le hs).mp h1
          have hmul : s * k + s = (k + 1) * s := by ring
          omega
      have hk0_ge (k : ℕ) (hk : k0 ≤ k) : c + 1 ≤ a + s * k := by
        by_cases hca : c + 1 ≤ a
        · omega
        · have : k0 = (c + 1 - a + s - 1) / s := ite_eq_right hca
          have hdm := Nat.div_add_mod (c + 1 - a + s - 1) s
          have hmod := Nat.mod_lt (c + 1 - a + s - 1) hs
          have hsk : s * ((c + 1 - a + s - 1) / s) ≤ s * k := Nat.mul_le_mul_left s (by omega)
          omega
      have hterm (k : ℕ) :
          cappedN (a + s * k) u c =
            ((cumP (a + s * k) u : ℤ) - (cumQ (a + s * k) u : ℤ)) -
            (if k0 ≤ k then
              ((cumP (a + s * k - (c + 1)) (u - 3 * (c + 1)) : ℤ) -
                (cumQ (a + s * k - (c + 1)) (u - 3 * (c + 1)) : ℤ))
            else 0) := by
        unfold cappedN
        have h3b : Nat.ble (3 * (c + 1)) u = true := Nat.ble_eq_true_of_le h3c
        by_cases hk : k0 ≤ k
        · have h1 : c + 1 ≤ a + s * k := hk0_ge k hk
          have hb1 : Nat.ble (c + 1) (a + s * k) = true := Nat.ble_eq_true_of_le h1
          simp only [hb1, h3b, Bool.and_self, Bool.cond_true, ite_eq_left hk]
          have hsub1 : a + s * k - c - 1 = a + s * k - (c + 1) := by omega
          rw [hsub1]
        · have h1 : a + s * k < c + 1 := hk0_lt k (by omega)
          have hb1 : Nat.ble (c + 1) (a + s * k) = false := by
            cases e : Nat.ble (c + 1) (a + s * k)
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
          simp only [hb1, Bool.false_and, Bool.cond_false, ite_eq_right hk]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← sumCumAP_eq a s n u hs]
      split_ifs with hnk
      · have hzero : ∑ k ∈ Finset.range n,
            (if k0 ≤ k then ((cumP (a + s * k - (c + 1)) (u - 3 * (c + 1)) : ℤ) -
              (cumQ (a + s * k - (c + 1)) (u - 3 * (c + 1)) : ℤ)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have : k < n := Finset.mem_range.mp hk
          rw [ite_eq_right (by omega)]
        rw [hzero, sub_zero]
      · have hk0n : k0 ≤ n := by omega
        congr 1
        rw [sumCumAP_eq _ s (n - k0) _ hs]
        conv_rhs => rw [← Nat.add_sub_of_le hk0n, Finset.sum_range_add]
        have hzero : ∑ x ∈ Finset.range k0,
            (if k0 ≤ x then ((cumP (a + s * x - (c + 1)) (u - 3 * (c + 1)) : ℤ) -
              (cumQ (a + s * x - (c + 1)) (u - 3 * (c + 1)) : ℤ)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          rw [ite_eq_right (by have := Finset.mem_range.mp hx; omega)]
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl
        intro j _
        rw [ite_eq_left (by omega)]
        have hge0 := hk0_ge k0 le_rfl
        have heq : a + s * k0 - (c + 1) + s * j = a + s * (k0 + j) - (c + 1) := by
          rw [Nat.mul_add]; omega
        rw [heq]
    exact hsub
  · rw [ite_eq_right h3c, sumCumAP_eq a s n u hs]
    apply Finset.sum_congr rfl
    intro k _
    unfold cappedN
    have hb : Nat.ble (3 * (c + 1)) u = false := by
      cases e : Nat.ble (3 * (c + 1)) u
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h3c
    simp [hb]

/-! ### 3. Plateau Property (`d >= u`) and Mod-25 Taper Summation -/

private theorem cum_of_ge (d u : ℕ) (h : u ≤ d) :
    (cumP d u : ℤ) - (cumQ d u : ℤ) = (denN u : ℤ) := by
  unfold cumP cumQ cumPV cumQV
  rw [min_eq_left (by omega : u ≤ 3 * d)]
  have h0 : dg u 0 = denN u := by unfold dg; simp [Nat.ble_eq]
  rw [h0, dg_zero_of_lt u (2 * d + 3) (by omega), dg_zero_of_lt u (2 * d + 4) (by omega),
      dg_zero_of_lt u (2 * d + 5) (by omega), dg_zero_of_lt u (d + 1) (by omega),
      dg_zero_of_lt u (d + 2) (by omega), dg_zero_of_lt u (d + 3) (by omega),
      dg_zero_of_lt u (3 * d + 6) (by omega)]
  simp

theorem cappedN_of_ge (d u c : ℕ) (h : u ≤ d) : cappedN d u c = cappedN u u c := by
  unfold cappedN
  rw [cum_of_ge d u h, cum_of_ge u u le_rfl]
  by_cases h3 : 3 * (c + 1) ≤ u
  · have h1d : c + 1 ≤ d := by omega
    have h1u : c + 1 ≤ u := by omega
    simp only [Nat.ble_eq_true_of_le h1d, Nat.ble_eq_true_of_le h1u, Nat.ble_eq_true_of_le h3,
      Bool.and_self, Bool.cond_true]
    rw [cum_of_ge (d - c - 1) (u - 3 * (c + 1)) (by omega),
        cum_of_ge (u - c - 1) (u - 3 * (c + 1)) (by omega)]
  · have hb3 : Nat.ble (3 * (c + 1)) u = false := by
      cases e : Nat.ble (3 * (c + 1)) u
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h3
    simp [hb3]

private def taperTerm (num step e2 rem jc tc r : ℕ) : ℤ :=
  if r < rem then
    let cnt := (rem - 1 - r) / 25 + 1
    let qLast := e2 + r + 25 * (cnt - 1)
    sumCappedAP ((num - step * qLast) / 25) step cnt jc tc
  else 0

private def sumTaperLoop (num step e2 rem jc tc : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sumTaperLoop num step e2 rem jc tc k + taperTerm num step e2 rem jc tc k

private theorem sumTaperLoop_eq_sum (num step e2 rem jc tc k : ℕ) :
    sumTaperLoop num step e2 rem jc tc k =
      ∑ r ∈ Finset.range k, taperTerm num step e2 rem jc tc r := by
  induction k with
  | zero => simp [sumTaperLoop]
  | succ m ih => rw [sumTaperLoop, ih, Finset.sum_range_succ]

private theorem taperTerm_step_eq (num step e2 rem jc tc r : ℕ) (hs : 0 < step) (hr : r < 25)
    (hrem : rem % 25 = r) (hfit : step * (e2 + rem) ≤ num) :
    taperTerm num step e2 (rem + 1) jc tc r =
      taperTerm num step e2 rem jc tc r + cappedN ((num - step * (e2 + rem)) / 25) jc tc := by
  unfold taperTerm
  have hlt : r < rem + 1 := by omega
  rw [ite_eq_left hlt]
  dsimp only
  have hcnt : (rem + 1 - 1 - r) / 25 = rem / 25 := by omega
  have hqLast : e2 + r + 25 * (rem / 25) = e2 + rem := by omega
  rw [hcnt, Nat.add_sub_cancel, hqLast]
  by_cases hrm : r < rem
  · rw [ite_eq_left hrm]
    have hprev : (rem - 1 - r) / 25 + 1 = rem / 25 := by omega
    set k := rem / 25
    have hk_pos : 1 ≤ k := by omega
    rw [hprev]
    rw [sumCappedAP_eq _ step (k + 1) jc tc hs, sumCappedAP_eq _ step k jc tc hs]
    rw [Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hqprev : e2 + r + 25 * (k - 1) = e2 + rem - 25 := by omega
    rw [hqprev]
    have hstep_le : step * (e2 + rem - 25) + 25 * step = step * (e2 + rem) := by
      have h25 : 25 ≤ e2 + rem := by omega
      have hmul : step * 25 ≤ step * (e2 + rem) := Nat.mul_le_mul_left step h25
      rw [Nat.mul_sub_left_distrib]
      have : 25 * step = step * 25 := Nat.mul_comm 25 step
      omega
    have hnum_eq : num - step * (e2 + rem - 25) = (num - step * (e2 + rem)) + 25 * step := by omega
    rw [hnum_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 25)]
    ring
  · rw [ite_eq_right hrm, zero_add]
    have hk0 : rem / 25 = 0 := by omega
    rw [hk0, zero_add, sumCappedAP_eq _ step 1 jc tc hs]
    simp

private theorem taperTerm_step_ne (num step e2 rem jc tc r : ℕ) (hr : r < 25)
    (hrem : rem % 25 ≠ r) :
    taperTerm num step e2 (rem + 1) jc tc r = taperTerm num step e2 rem jc tc r := by
  unfold taperTerm
  by_cases hrm : r < rem
  · rw [ite_eq_left (by omega), ite_eq_left hrm]
    have hcnt : (rem + 1 - 1 - r) / 25 = (rem - 1 - r) / 25 := by omega
    rw [hcnt]
  · rw [ite_eq_right (by omega), ite_eq_right hrm]

private theorem sumTaperLoop_eq (num step e2 rem jc tc : ℕ) (hs : 0 < step)
    (hfit : ∀ m < rem, step * (e2 + m) ≤ num) :
    sumTaperLoop num step e2 rem jc tc 25 =
      ∑ m ∈ Finset.range rem, cappedN ((num - step * (e2 + m)) / 25) jc tc := by
  induction rem with
  | zero =>
    rw [sumTaperLoop_eq_sum]
    simp [taperTerm]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (fun j hj => hfit j (Nat.lt_succ_of_lt hj))]
    rw [sumTaperLoop_eq_sum, sumTaperLoop_eq_sum]
    set r0 := m % 25
    have hr0 : r0 ∈ Finset.range 25 := Finset.mem_range.mpr (Nat.mod_lt m (by decide))
    rw [← Finset.add_sum_erase _ _ hr0, ← Finset.add_sum_erase _ _ hr0]
    have hrest :
        ∑ r ∈ (Finset.range 25).erase r0, taperTerm num step e2 (m + 1) jc tc r =
        ∑ r ∈ (Finset.range 25).erase r0, taperTerm num step e2 m jc tc r := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
      exact taperTerm_step_ne num step e2 m jc tc r (Finset.mem_range.mp hmem) (Ne.symm hne)
    rw [hrest, taperTerm_step_eq num step e2 m jc tc r0 hs (Nat.mod_lt m (by decide)) rfl
      (hfit m (Nat.lt_succ_self m))]
    ring

/-! ### 4. Bank 12 (`B = 12072, J = 5179, T = 1726`) Exact O(1) Formula -/

def ambCount12Exact (b j t : ℕ) : ℤ :=
  let bc := min b 12072
  let jc := min j 5179
  let tc := min t 1726
  let N := bc + 1
  let e1 := min N jc
  let qHi := max 10541 (min 12072 ((401808 - 25 * jc) / 27))
  let e2 := max e1 (min N (qHi + 1))
  (if e1 = 0 then 0 else sumCappedAP 0 1 e1 jc tc) +
  (if e2 ≤ e1 then 0 else ((e2 - e1 : ℕ) : ℤ) * cappedN jc jc tc) +
  (if N ≤ e2 then 0 else sumTaperLoop 401808 27 e2 (N - e2) jc tc 25)

theorem ambCount12_eq_exact (b j t : ℕ) :
    (Left2276Bank12072.ambCount12 b j t : ℤ) = ambCount12Exact b j t := by
  have hclamp : Left2276Bank12072.ambCount12 b j t =
      Left2276Bank12072.ambCount12 (min b 12072) (min j 5179) (min t 1726) := by
    unfold Left2276Bank12072.ambCount12
    congr 1
    apply Finset.filter_congr
    intro m hm
    have hexp := Left2276Bank12072.jetExponents12_finite.mem_toFinset.mp hm
    simp only [Left2276Bank12072.fitsBox12]
    constructor
    · rintro ⟨a, c, d⟩; exact ⟨le_min a hexp.1, le_min c hexp.2.1, le_min d hexp.2.2.1⟩
    · rintro ⟨a, c, d⟩
      exact ⟨a.trans (min_le_left _ _), c.trans (min_le_left _ _), d.trans (min_le_left _ _)⟩
  rw [hclamp, Koala6974.Left2276Base.ambCount12_eq (min b 12072) (min j 5179) (min t 1726)
    (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)]
  set bc := min b 12072
  set jc := min j 5179
  set tc := min t 1726
  have hbc : bc ≤ 12072 := min_le_right _ _
  have hjc : jc ≤ 5179 := min_le_right _ _
  have htc : tc ≤ 1726 := min_le_right _ _
  set N := bc + 1
  set e1 := min N jc
  set qHi := max 10541 (min 12072 ((401808 - 25 * jc) / 27))
  set e2 := max e1 (min N (qHi + 1))
  have he1_le : e1 ≤ e2 := le_max_left _ _
  have he2_le : e2 ≤ N := max_le (min_le_left _ _) (min_le_left _ _)
  simp_rw [capped_eq]
  have hsplit : ∑ q ∈ Finset.range N, cappedN (Left2276Bank12072.gradeCap12 q) jc tc =
      (∑ q ∈ Finset.range e1, cappedN (Left2276Bank12072.gradeCap12 q) jc tc) +
      (∑ x ∈ Finset.range (e2 - e1), cappedN (Left2276Bank12072.gradeCap12 (e1 + x)) jc tc) +
      (∑ m ∈ Finset.range (N - e2), cappedN (Left2276Bank12072.gradeCap12 (e2 + m)) jc tc) := by
    conv_lhs => rw [← Nat.add_sub_of_le he2_le]
    rw [Finset.sum_range_add]
    congr 1
    conv_lhs => rw [← Nat.add_sub_of_le he1_le]
    rw [Finset.sum_range_add]
  rw [hsplit]
  unfold ambCount12Exact
  dsimp only
  change _ = (if e1 = 0 then 0 else sumCappedAP 0 1 e1 jc tc) +
    (if e2 ≤ e1 then 0 else ((e2 - e1 : ℕ) : ℤ) * cappedN jc jc tc) +
    (if N ≤ e2 then 0 else sumTaperLoop 401808 27 e2 (N - e2) jc tc 25)
  congr 1
  · congr 1
    · split_ifs with h1
      · rw [h1]; simp
      · rw [sumCappedAP_eq 0 1 e1 jc tc (by decide)]
        apply Finset.sum_congr rfl
        intro q hq
        have hq1 : q < e1 := Finset.mem_range.mp hq
        have hqjc : q < jc := lt_of_lt_of_le hq1 (min_le_right _ _)
        have hgc : Left2276Bank12072.gradeCap12 q = q := by
          unfold Left2276Bank12072.gradeCap12 Left2276Bank12072.cap12
          rw [ite_eq_left (by omega)]
          omega
        rw [hgc, zero_add, one_mul]
    · split_ifs with h2
      · have : e2 - e1 = 0 := by omega
        rw [this]; simp
      · have hconst : ∑ x ∈ Finset.range (e2 - e1),
            cappedN (Left2276Bank12072.gradeCap12 (e1 + x)) jc tc =
            ∑ _x ∈ Finset.range (e2 - e1), cappedN jc jc tc := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxlt : x < e2 - e1 := Finset.mem_range.mp hx
          have hqlo : jc ≤ e1 + x := by
            have : e1 < e2 := by omega
            have he1_lt_N : e1 < N := lt_of_lt_of_le this he2_le
            have : e1 = jc := by
              have := min_choice N jc; omega
            omega
          have hqhi : e1 + x ≤ qHi := by
            have : e2 = min N (qHi + 1) := by
              have := max_choice e1 (min N (qHi + 1)); omega
            have : e1 + x < qHi + 1 := lt_of_lt_of_le (by omega) (this ▸ min_le_right N (qHi + 1))
            omega
          have hgc_ge : jc ≤ Left2276Bank12072.gradeCap12 (e1 + x) := by
            unfold Left2276Bank12072.gradeCap12 Left2276Bank12072.cap12
            split_ifs with h105
            · omega
            · have : e1 + x ≤ (401808 - 25 * jc) / 27 := by
                have hqhi' : 10541 < e1 + x := by omega
                have hqmax : qHi = min 12072 ((401808 - 25 * jc) / 27) := by
                  have := max_choice 10541 (min 12072 ((401808 - 25 * jc) / 27)); omega
                have : e1 + x ≤ min 12072 ((401808 - 25 * jc) / 27) := hqmax ▸ hqhi
                exact this.trans (min_le_right _ _)
              have hmul := Nat.mul_le_mul_left 27 this
              have hle := hmul.trans (Nat.mul_div_le (401808 - 25 * jc) 27)
              omega
          exact cappedN_of_ge _ _ _ hgc_ge
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · split_ifs with h3
    · have : N - e2 = 0 := by omega
      rw [this]; simp
    · rw [sumTaperLoop_eq 401808 27 e2 (N - e2) jc tc (by decide) (fun m hm => by omega)]
      apply Finset.sum_congr rfl
      intro m hm
      have hmlt : m < N - e2 := Finset.mem_range.mp hm
      have he2_eq : e2 = qHi + 1 := by
        have hlt : e2 < N := by omega
        have h1 : min N (qHi + 1) ≤ e2 := le_max_right _ _
        have h2 : min N (qHi + 1) = qHi + 1 := by
          have := min_choice N (qHi + 1); omega
        have h3' : e1 ≤ qHi + 1 := by
          have : e1 ≤ 5179 := (min_le_right _ _).trans hjc
          have : 10541 ≤ qHi := le_max_left _ _
          omega
        omega
      have hqge : 10542 ≤ e2 + m := by
        have : 10541 ≤ qHi := le_max_left _ _
        omega
      have hgc : Left2276Bank12072.gradeCap12 (e2 + m) = (401808 - 27 * (e2 + m)) / 25 := by
        unfold Left2276Bank12072.gradeCap12 Left2276Bank12072.cap12
        rw [ite_eq_right (by omega)]
        omega
      rw [hgc]

/-! ### 5. Bank 4 (`B = 4024, J = 1679, T = 500`) Exact O(1) Formula -/

def ambCount4Exact (b j t : ℕ) : ℤ :=
  let bc := min b 4024
  let jc := min j 1679
  let tc := min t 500
  let N := bc + 1
  let e1 := min N jc
  let qHi := max 3513 (min 4024 ((131312 - 25 * jc) / 26))
  let e2 := max e1 (min N (qHi + 1))
  (if e1 = 0 then 0 else sumCappedAP 0 1 e1 jc tc) +
  (if e2 ≤ e1 then 0 else ((e2 - e1 : ℕ) : ℤ) * cappedN jc jc tc) +
  (if N ≤ e2 then 0 else sumTaperLoop 131312 26 e2 (N - e2) jc tc 25)

theorem ambCount4_eq_exact (b j t : ℕ) :
    (Low6969GateBox.ambCount b j t : ℤ) = ambCount4Exact b j t := by
  have h4eq : Low6969GateBox.ambCount b j t = ExpandedGateBox6970.ambCount b j t := rfl
  rw [h4eq, ← ExpandedExactAmbient6970.count_eq b j t]
  unfold ExpandedExactAmbient6970.count ExpandedExactAmbient6970.bound ExpandedExactAmbient6970.index
  rw [Low6969GateCell.sumUpTo_eq]
  have hN : min 4025 (b + 1) = min b 4024 + 1 := by omega
  have hjc_eq : min 1679 j = min j 1679 := min_comm _ _
  have htc_eq : min 500 t = min t 500 := min_comm _ _
  rw [hN, hjc_eq, htc_eq]
  set bc := min b 4024
  set jc := min j 1679
  set tc := min t 500
  have hbc : bc ≤ 4024 := min_le_right _ _
  have hjc : jc ≤ 1679 := min_le_right _ _
  set N := bc + 1
  set e1 := min N jc
  set qHi := max 3513 (min 4024 ((131312 - 25 * jc) / 26))
  set e2 := max e1 (min N (qHi + 1))
  have he1_le : e1 ≤ e2 := le_max_left _ _
  have he2_le : e2 ≤ N := max_le (min_le_left _ _) (min_le_left _ _)
  have hsplit : ∑ q ∈ Finset.range N, cappedN (ExpandedColumns6970.gradeCap q) jc tc =
      (∑ q ∈ Finset.range e1, cappedN (ExpandedColumns6970.gradeCap q) jc tc) +
      (∑ x ∈ Finset.range (e2 - e1), cappedN (ExpandedColumns6970.gradeCap (e1 + x)) jc tc) +
      (∑ m ∈ Finset.range (N - e2), cappedN (ExpandedColumns6970.gradeCap (e2 + m)) jc tc) := by
    conv_lhs => rw [← Nat.add_sub_of_le he2_le]
    rw [Finset.sum_range_add]
    congr 1
    conv_lhs => rw [← Nat.add_sub_of_le he1_le]
    rw [Finset.sum_range_add]
  rw [hsplit]
  unfold ambCount4Exact
  dsimp only
  change _ = (if e1 = 0 then 0 else sumCappedAP 0 1 e1 jc tc) +
    (if e2 ≤ e1 then 0 else ((e2 - e1 : ℕ) : ℤ) * cappedN jc jc tc) +
    (if N ≤ e2 then 0 else sumTaperLoop 131312 26 e2 (N - e2) jc tc 25)
  congr 1
  · congr 1
    · split_ifs with h1
      · rw [h1]; simp
      · rw [sumCappedAP_eq 0 1 e1 jc tc (by decide)]
        apply Finset.sum_congr rfl
        intro q hq
        have hq1 : q < e1 := Finset.mem_range.mp hq
        have hqjc : q < jc := lt_of_lt_of_le hq1 (min_le_right _ _)
        have hgc : ExpandedColumns6970.gradeCap q = q := by
          unfold ExpandedColumns6970.gradeCap ExpandedTaper6970.cap
          rw [ite_eq_left (by omega)]
          omega
        rw [hgc, zero_add, one_mul]
    · split_ifs with h2
      · have : e2 - e1 = 0 := by omega
        rw [this]; simp
      · have hconst : ∑ x ∈ Finset.range (e2 - e1),
            cappedN (ExpandedColumns6970.gradeCap (e1 + x)) jc tc =
            ∑ _x ∈ Finset.range (e2 - e1), cappedN jc jc tc := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxlt : x < e2 - e1 := Finset.mem_range.mp hx
          have hqlo : jc ≤ e1 + x := by
            have : e1 < e2 := by omega
            have he1_lt_N : e1 < N := lt_of_lt_of_le this he2_le
            have : e1 = jc := by
              have := min_choice N jc; omega
            omega
          have hqhi : e1 + x ≤ qHi := by
            have : e2 = min N (qHi + 1) := by
              have := max_choice e1 (min N (qHi + 1)); omega
            have : e1 + x < qHi + 1 := lt_of_lt_of_le (by omega) (this ▸ min_le_right N (qHi + 1))
            omega
          have hgc_ge : jc ≤ ExpandedColumns6970.gradeCap (e1 + x) := by
            unfold ExpandedColumns6970.gradeCap ExpandedTaper6970.cap
            split_ifs with h3514
            · omega
            · have : e1 + x ≤ (131312 - 25 * jc) / 26 := by
                have hqhi' : 3513 < e1 + x := by omega
                have hqmax : qHi = min 4024 ((131312 - 25 * jc) / 26) := by
                  have := max_choice 3513 (min 4024 ((131312 - 25 * jc) / 26)); omega
                have : e1 + x ≤ min 4024 ((131312 - 25 * jc) / 26) := hqmax ▸ hqhi
                exact this.trans (min_le_right _ _)
              have hmul := Nat.mul_le_mul_left 26 this
              have hle := hmul.trans (Nat.mul_div_le (131312 - 25 * jc) 26)
              omega
          exact cappedN_of_ge _ _ _ hgc_ge
        rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · split_ifs with h3
    · have : N - e2 = 0 := by omega
      rw [this]; simp
    · rw [sumTaperLoop_eq 131312 26 e2 (N - e2) jc tc (by decide) (fun m hm => by omega)]
      apply Finset.sum_congr rfl
      intro m hm
      have hmlt : m < N - e2 := Finset.mem_range.mp hm
      have he2_eq : e2 = qHi + 1 := by
        have hlt : e2 < N := by omega
        have h1 : min N (qHi + 1) ≤ e2 := le_max_right _ _
        have h2 : min N (qHi + 1) = qHi + 1 := by
          have := min_choice N (qHi + 1); omega
        have h3' : e1 ≤ qHi + 1 := by
          have : e1 ≤ 1679 := (min_le_right _ _).trans hjc
          have : 3513 ≤ qHi := le_max_left _ _
          omega
        omega
      have hqge : 3514 ≤ e2 + m := by
        have : 3513 ≤ qHi := le_max_left _ _
        omega
      have hgc : ExpandedColumns6970.gradeCap (e2 + m) = (131312 - 26 * (e2 + m)) / 25 := by
        unfold ExpandedColumns6970.gradeCap ExpandedTaper6970.cap
        rw [ite_eq_right (by omega)]
        omega
      rw [hgc]

end Koala6974.Left2276ExactAmb
