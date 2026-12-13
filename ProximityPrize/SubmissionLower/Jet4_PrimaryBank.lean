import ProximityPrize.SubmissionLower.Jet4_NodeRank
import ArkLib.Data.Polynomial.Bivariate
import ProximityPrize.SubmissionLower.ExactPeelRankD2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Order-4 (`JetVariable 4`) 0-Pivot Primary Bank (`m_p = 1000`) for Operation Mog-6978

Untapered `m_p = 1000` Euler bank on `Box₅(1350, 720, 180)` at `A = 179643`, `D = 133415`:
- `bank4SymCount = |Box₅(1350, 720, 180)| = 505,355,661,711`
- `dim(primarySpace1000) ≥ 35,450,368,251,058,798,862`
- Per-node rank `≤ 132,444,875,770,063` (via 6-line closed-form split `aCut1000`, verified in 14 fast `decide +kernel` chunks!)
- Kernel dimension `sourceRank ≥ 730,738,737,191,403,790`
- Layer width `layerWidth4 = 179643 - 133415 + 4 = 46232`
- `bank4LayerNeed = 15,817,540,525,378` (`= 31.30 * bank4SymCount ≥ 28 * bank4SymCount`)
- Exports frozen Module Group 1 interface:
  `bank4SymCount`, `bank4LayerNeed`, `bank4_layer_sum`, `bank4_support`.
-/

namespace Koala6978.Jet4

/-- Exact cardinality `|Box₅(1350, 720, 180)|`. -/
def bank4SymCount : ℕ := 505355661711

/-- Verified lower bound on `∑ l ∈ range 1000, finrank (bank4ContactSpace Γ s (l + 1))` (`≥ 28 * bank4SymCount`). -/
def bank4LayerNeed : ℕ := 15817540525378

theorem bank4LayerNeed_ge_28_mul : 28 * bank4SymCount ≤ bank4LayerNeed := by
  decide

section PrimaryBankData

open NodeRank

/-! ### `O(1)` Closed-Form `k`-Summation via Faulhaber & Hockey-Stick Identities -/

private def S1N (Q : ℕ) : ℕ := Q * (Q - 1) / 2
private def S2N (Q : ℕ) : ℕ := Q * (Q - 1) * (2 * Q - 1) / 6
private def S3N (Q : ℕ) : ℕ := let s := Q * (Q - 1) / 2; s * s
private def S4N (Q : ℕ) : ℕ := Q * (Q - 1) * (2 * Q - 1) * (3 * Q * Q - 3 * Q - 1) / 30

private def twiceDenN' (n : ℕ) : ℕ :=
  let q := n / 6; let r := n % 6
  2 + r * (r + 1) + q * (11 + r * (7 + r) + q * (21 + 6 * r + 12 * q))

private def denPrefixN' (n : ℕ) : ℕ :=
  let q := n / 6; let r := n % 6
  r * (20 + 4 * r * r) +
    q * (60 + r * (92 + r * (36 + 4 * r)) +
      q * (276 + r * (216 + 36 * r) + q * (432 + 144 * r + 216 * q)))

private def sumDenProg6 (m0 step Q : ℕ) : ℕ :=
  if Q = 0 then 0 else
    let q0 := m0 / 6; let r := m0 % 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q
    let sq1 := q0 * Q + step * p1
    let sq2 := q0 * q0 * Q + 2 * q0 * step * p1 + step * step * p2
    let sq3 := q0 * q0 * q0 * Q + 3 * q0 * q0 * step * p1 + 3 * q0 * step * step * p2 + step * step * step * p3
    ((2 + r * (r + 1)) * Q + (11 + 7 * r + r * r) * sq1 + (21 + 6 * r) * sq2 + 12 * sq3) / 2

private def sumPreProg6 (m0 step Q : ℕ) : ℕ :=
  if Q = 0 then 0 else
    let q0 := m0 / 6; let r := m0 % 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q; let p4 := S4N Q
    let sq1 := q0 * Q + step * p1
    let sq2 := q0 * q0 * Q + 2 * q0 * step * p1 + step * step * p2
    let sq3 := q0 * q0 * q0 * Q + 3 * q0 * q0 * step * p1 + 3 * q0 * step * step * p2 + step * step * step * p3
    let sq4 := q0 * q0 * q0 * q0 * Q + 4 * q0 * q0 * q0 * step * p1 + 6 * q0 * q0 * step * step * p2
             + 4 * q0 * step * step * step * p3 + step * step * step * step * p4
    r * (20 + 4 * r * r) * Q + (60 + 92 * r + 36 * r * r + 4 * r * r * r) * sq1
      + (276 + 216 * r + 36 * r * r) * sq2 + (432 + 144 * r) * sq3 + 216 * sq4

private def sumDenStep (a0 step n : ℕ) : ℕ :=
  if n = 0 then 0 else
    sumDenProg6 a0 step ((n + 5) / 6) +
    sumDenProg6 (a0 + step) step ((n + 4) / 6) +
    sumDenProg6 (a0 + 2 * step) step ((n + 3) / 6) +
    sumDenProg6 (a0 + 3 * step) step ((n + 2) / 6) +
    sumDenProg6 (a0 + 4 * step) step ((n + 1) / 6) +
    sumDenProg6 (a0 + 5 * step) step (n / 6)

private def sumPreStep (a0 step n : ℕ) : ℕ :=
  if n = 0 then 0 else
    sumPreProg6 a0 step ((n + 5) / 6) +
    sumPreProg6 (a0 + step) step ((n + 4) / 6) +
    sumPreProg6 (a0 + 2 * step) step ((n + 3) / 6) +
    sumPreProg6 (a0 + 3 * step) step ((n + 2) / 6) +
    sumPreProg6 (a0 + 4 * step) step ((n + 1) / 6) +
    sumPreProg6 (a0 + 5 * step) step (n / 6)

private def sumStepLin (stepFn : ℕ → ℕ → ℕ → ℕ) (A B : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0 else
  if B > 0 then
    let A0 := A + B * lo; let len := hi - lo
    let skip := if A0 ≥ 0 then 0 else ((-A0) + B - 1).toNat / B.toNat
    if len ≤ skip then 0 else Int.ofNat (stepFn (A0 + B * skip).toNat B.toNat (len - skip))
  else
    let step := (-B).toNat; let A_last := A + B * (hi - 1 : ℕ); let len := hi - lo
    let skip := if A_last ≥ 0 then 0 else ((-A_last).toNat + step - 1) / step
    if len ≤ skip then 0 else Int.ofNat (stepFn (A_last + (step : ℤ) * skip).toNat step (len - skip))

private def sumDenLin (A B : ℤ) (lo hi : ℕ) : ℤ := sumStepLin sumDenStep A B lo hi
private def sumPreLin (A B : ℤ) (lo hi : ℕ) : ℤ := sumStepLin sumPreStep A B lo hi

private def hockeyPref (c0 c1 : ℤ) (N : ℕ) : ℤ :=
  let h4 := Int.ofNat (N * (N + 1) * (N + 2) * (N + 3) / 4)
  let h5 := Int.ofNat (N * (N + 1) * (N + 2) * (N + 3) * (N + 4) / 5)
  (c0 - 4 * c1) * h4 + c1 * h5

private def hockeyCum (N : ℕ) : ℤ :=
  Int.ofNat (N * (N + 1) * (N + 2) * (N + 3) / 24)

private def sumCum4 (d : ℕ) (A : ℤ) (K : ℕ) : ℤ :=
  if K = 0 || A < 0 then 0 else
    let K1 := min K (A.toNat / 4 + 1)
    let k0 := min K1 (A - 3 * (d : ℤ)).toNat
    let ov := hockeyCum (d + 1) - hockeyCum (d + 1 - k0)
    let base := sumDenLin A (-4) k0 K1
      - sumDenLin (A - d - 1) (-3) k0 K1 - sumDenLin (A - d - 2) (-3) k0 K1 - sumDenLin (A - d - 3) (-3) k0 K1
      + sumDenLin (A - 2 * d - 3) (-2) k0 K1 + sumDenLin (A - 2 * d - 4) (-2) k0 K1 + sumDenLin (A - 2 * d - 5) (-2) k0 K1
      - sumDenLin (A - 3 * d - 6) (-1) k0 K1
    ov + base

private def sumPrefLin (d : ℕ) (A B : ℤ) (lo hi : ℕ) : ℤ :=
  if hi ≤ lo then 0 else
  let (ka, kb) := if B == -4 then (lo, if A < 1 then 0 else min hi ((A - 1).toNat / 4 + 1))
                  else (max lo (1 - A).toNat, hi)
  if kb ≤ ka then 0 else
  let (olo, ohi, blo, bhi) :=
    if B == -4 then
      let mid := min kb (max ka (A - 3 * (d : ℤ) - 1).toNat)
      (ka, mid, mid, kb)
    else
      let diff : ℤ := 3 * (d : ℤ) + 1 - A
      let thresh := if diff < 0 then 0 else diff.toNat / 4 + 1
      let mid := min kb (max ka thresh)
      (mid, kb, ka, mid)
  let ov := if ohi ≤ olo then 0 else
    let c0 := 4 * A + 4 * B * d; let c1 := -4 * B - 6
    hockeyPref c0 c1 (d + 1 - olo) - hockeyPref c0 c1 (d + 1 - ohi)
  let base := if bhi ≤ blo then 0 else
    sumPreLin A B blo bhi
      - sumPreLin (A - d - 1) (B + 1) blo bhi - sumPreLin (A - d - 2) (B + 1) blo bhi - sumPreLin (A - d - 3) (B + 1) blo bhi
      + sumPreLin (A - 2 * d - 3) (B + 2) blo bhi + sumPreLin (A - 2 * d - 4) (B + 2) blo bhi + sumPreLin (A - 2 * d - 5) (B + 2) blo bhi
      - sumPreLin (A - 3 * d - 6) (B + 3) blo bhi
  ov + base

private def sumBandLin (d : ℕ) (loA hiA B : ℤ) (K : ℕ) : ℤ :=
  if K = 0 || hiA < loA then 0 else
  let (ka, kb) := if B == -4 then (0, if hiA < 0 then 0 else min K (hiA.toNat / 4 + 1))
                  else ((-hiA).toNat, K)
  if kb ≤ ka then 0 else sumPrefLin d (hiA + 1) B ka kb - sumPrefLin d loA B ka kb

private def rowSum24O1 (m J T d s a_cut : ℕ) : ℤ :=
  let a_end := m + J - s
  if a_end = 0 then 0 else
  let ac := min a_cut a_end
  let K1 := min d T + 1
  let p1 := 24 * Int.ofNat (min ac m) * sumCum4 d J K1
    + (if m < ac then sumBandLin d ((m : ℤ) - 1 + J - (ac - 1 : ℕ)) ((J : ℤ) - 1) (-4) K1 else 0)
    - (if 0 < min ac J then sumBandLin d ((J : ℤ) - (min ac J : ℕ)) ((J : ℤ) - 1) (-4) K1 else 0)
  let a_mid := min a_end J
  let p2a := if ac < a_mid then
      let bal : ℤ := (m : ℤ) - s - 1 + d
      if bal < 0 then 0 else
      let K2 := (min (d : ℤ) (bal / 5) + 1).toNat
      sumBandLin d ((m : ℤ) - s + J - 1 - (a_mid - 1 : ℕ)) ((m : ℤ) - s + J - 1 - ac) (-4) K2
      - sumBandLin d ((J : ℤ) - (a_mid - 1 : ℕ) - d - 1) ((J : ℤ) - ac - d - 1) 1 K2
    else 0
  let a_st2 := max ac J
  let p2b := if a_st2 < a_end then sumPrefLin d ((m : ℤ) - s + J - a_st2) (-4) 0 (d + 1) else 0
  p1 + p2a + p2b

/-! ### Correctness Proofs for `O(1)` `k`-Summation -/

private theorem S1N_eq (Q : ℕ) : ∑ t ∈ Finset.range Q, t = S1N Q := by
  suffices h : 2 * ∑ t ∈ Finset.range Q, t = Q * (Q - 1) by unfold S1N; omega
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases Q with
    | zero => simp
    | succ Q => simp only [Nat.add_sub_cancel]; ring

private theorem S2N_eq (Q : ℕ) : ∑ t ∈ Finset.range Q, t * t = S2N Q := by
  suffices h : 6 * ∑ t ∈ Finset.range Q, t * t = Q * (Q - 1) * (2 * Q - 1) by unfold S2N; omega
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases Q with
    | zero => simp
    | succ Q =>
      have h1 : Q + 1 - 1 = Q := by omega
      have h2 : 2 * (Q + 1) - 1 = 2 * Q + 1 := by omega
      have h3 : 2 * (Q + 1 + 1) - 1 = 2 * Q + 3 := by omega
      rw [h1, Nat.add_sub_cancel, h2, h3]
      ring

private theorem S3N_eq (Q : ℕ) : ∑ t ∈ Finset.range Q, t * t * t = S3N Q := by
  have h4 : 4 * ∑ t ∈ Finset.range Q, t * t * t = (Q * (Q - 1)) * (Q * (Q - 1)) := by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      cases Q with
      | zero => simp
      | succ Q =>
        have hsub : Q + 1 - 1 = Q := by omega
        rw [hsub, Nat.add_sub_cancel]
        ring
  have h1 : 2 * (Q * (Q - 1) / 2) = Q * (Q - 1) := by
    have h2 : ∀ n : ℕ, 2 * ∑ t ∈ Finset.range n, t = n * (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
    have hs := S1N_eq Q
    unfold S1N at hs
    have hq := h2 Q
    omega
  unfold S3N; dsimp only
  set a := Q * (Q - 1) / 2
  have hsq : 4 * (a * a) = (Q * (Q - 1)) * (Q * (Q - 1)) := by
    rw [← h1]; ring
  omega

private theorem S4N_eq (Q : ℕ) : ∑ t ∈ Finset.range Q, t * t * t * t = S4N Q := by
  suffices h : 30 * ∑ t ∈ Finset.range Q, t * t * t * t =
      Q * (Q - 1) * (2 * Q - 1) * (3 * Q * Q - 3 * Q - 1) by unfold S4N; omega
  have hpoly (n : ℕ) (hn : 2 ≤ n) :
      ((3 * n * n - 3 * n - 1 : ℕ) : ℤ) = 3 * (n : ℤ) * (n : ℤ) - 3 * (n : ℤ) - 1 := by
    have hle : 3 * n + 1 ≤ 3 * n * n := by nlinarith
    have h1 : 3 * n ≤ 3 * n * n := by omega
    have h2 : 1 ≤ 3 * n * n - 3 * n := by omega
    zify [h1, h2]
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases Q with
    | zero => simp
    | succ Q =>
      cases Q with
      | zero => decide
      | succ Q =>
        rw [show Q + 1 + 1 - 1 = Q + 1 by omega,
            show Q + 1 + 1 + 1 - 1 = Q + 2 by omega,
            show 2 * (Q + 1 + 1) - 1 = 2 * Q + 3 by omega,
            show 2 * (Q + 1 + 1 + 1) - 1 = 2 * Q + 5 by omega]
        have hp1 := hpoly (Q + 2) (by omega)
        have hp2 := hpoly (Q + 3) (by omega)
        have hz1 : ((3 * (Q + 1 + 1) * (Q + 1 + 1) - 3 * (Q + 1 + 1) - 1 : ℕ) : ℤ) =
            3 * ((Q : ℤ) + 2) * ((Q : ℤ) + 2) - 3 * ((Q : ℤ) + 2) - 1 := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hp1
        have hz2 : ((3 * (Q + 1 + 1 + 1) * (Q + 1 + 1 + 1) - 3 * (Q + 1 + 1 + 1) - 1 : ℕ) : ℤ) =
            3 * ((Q : ℤ) + 3) * ((Q : ℤ) + 3) - 3 * ((Q : ℤ) + 3) - 1 := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hp2
        zify
        rw [hz1, hz2]
        ring

private theorem twiceDenN'_even (n : ℕ) : 2 * (twiceDenN' n / 2) = twiceDenN' n := by
  have hev (k : ℕ) : ∃ m : ℕ, k * (k + 1) = 2 * m := by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  unfold twiceDenN'
  dsimp only
  set q := n / 6
  set r := n % 6
  obtain ⟨mr, hmr⟩ := hev r
  obtain ⟨mq, hmq⟩ := hev q
  have h2 : 2 + r * (r + 1) + q * (11 + r * (7 + r) + q * (21 + 6 * r + 12 * q)) =
      2 * (1 + mr + q * (5 + 3 * r + mr + 10 * q + 3 * q * r + 6 * q * q) + mq) := by
    zify at hmr hmq ⊢
    linear_combination hmr + (q : ℤ) * hmr + hmq
  rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem fden_ofNat_eq (n : ℕ) : fden (Int.ofNat n) = Int.ofNat (twiceDenN' n / 2) := rfl
private theorem fpre_ofNat_eq (n : ℕ) : fpre (Int.ofNat n) = Int.ofNat (denPrefixN' n) := rfl

private theorem sumDenProg6_eq (m0 step Q : ℕ) :
    sumDenProg6 m0 step Q = ∑ t ∈ Finset.range Q, twiceDenN' (m0 + 6 * step * t) / 2 := by
  by_cases hQ : Q = 0
  · subst hQ; simp [sumDenProg6]
  · unfold sumDenProg6
    rw [if_neg hQ]
    dsimp only
    set q0 := m0 / 6
    set r := m0 % 6
    suffices h2 : 2 * ∑ t ∈ Finset.range Q, (twiceDenN' (m0 + 6 * step * t) / 2) =
        (2 + r * (r + 1)) * Q +
          (11 + 7 * r + r * r) * (q0 * Q + step * S1N Q) +
          (21 + 6 * r) * (q0 * q0 * Q + 2 * q0 * step * S1N Q + step * step * S2N Q) +
          12 * (q0 * q0 * q0 * Q + 3 * q0 * q0 * step * S1N Q + 3 * q0 * step * step * S2N Q +
            step * step * step * S3N Q) by
      omega
    rw [Finset.mul_sum]
    have hterm (t : ℕ) : 2 * (twiceDenN' (m0 + 6 * step * t) / 2) =
        ((2 + r * (r + 1)) + (11 + 7 * r + r * r) * q0 + (21 + 6 * r) * (q0 * q0) + 12 * (q0 * q0 * q0)) +
        ((11 + 7 * r + r * r) * step + (21 + 6 * r) * (2 * q0 * step) + 12 * (3 * q0 * q0 * step)) * t +
        ((21 + 6 * r) * (step * step) + 12 * (3 * q0 * step * step)) * (t * t) +
        (12 * (step * step * step)) * (t * t * t) := by
      rw [twiceDenN'_even]
      have hdiv : (m0 + 6 * step * t) / 6 = q0 + step * t := by
        rw [show m0 + 6 * step * t = m0 + 6 * (step * t) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
      have hmod : (m0 + 6 * step * t) % 6 = r := by
        rw [show m0 + 6 * step * t = m0 + 6 * (step * t) by ring, Nat.add_mul_mod_self_left]
      unfold twiceDenN'
      dsimp only
      rw [hdiv, hmod]
      ring
    simp_rw [hterm]
    have hmul1 (c : ℕ) : ∑ t ∈ Finset.range Q, c * t = c * S1N Q := by
      rw [← Finset.mul_sum, S1N_eq]
    simp only [Finset.sum_add_distrib, hmul1, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, S2N_eq, S3N_eq]
    ring

private theorem sumPreProg6_eq (m0 step Q : ℕ) :
    sumPreProg6 m0 step Q = ∑ t ∈ Finset.range Q, denPrefixN' (m0 + 6 * step * t) := by
  by_cases hQ : Q = 0
  · subst hQ; simp [sumPreProg6]
  · unfold sumPreProg6
    rw [if_neg hQ]
    dsimp only
    set q0 := m0 / 6
    set r := m0 % 6
    have hterm (t : ℕ) : denPrefixN' (m0 + 6 * step * t) =
        (r * (20 + 4 * r * r) + (60 + 92 * r + 36 * r * r + 4 * r * r * r) * q0 +
          (276 + 216 * r + 36 * r * r) * (q0 * q0) + (432 + 144 * r) * (q0 * q0 * q0) +
          216 * (q0 * q0 * q0 * q0)) +
        ((60 + 92 * r + 36 * r * r + 4 * r * r * r) * step +
          (276 + 216 * r + 36 * r * r) * (2 * q0 * step) +
          (432 + 144 * r) * (3 * q0 * q0 * step) +
          216 * (4 * q0 * q0 * q0 * step)) * t +
        ((276 + 216 * r + 36 * r * r) * (step * step) +
          (432 + 144 * r) * (3 * q0 * step * step) +
          216 * (6 * q0 * q0 * step * step)) * (t * t) +
        ((432 + 144 * r) * (step * step * step) +
          216 * (4 * q0 * step * step * step)) * (t * t * t) +
        (216 * (step * step * step * step)) * (t * t * t * t) := by
      have hdiv : (m0 + 6 * step * t) / 6 = q0 + step * t := by
        rw [show m0 + 6 * step * t = m0 + 6 * (step * t) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
      have hmod : (m0 + 6 * step * t) % 6 = r := by
        rw [show m0 + 6 * step * t = m0 + 6 * (step * t) by ring, Nat.add_mul_mod_self_left]
      unfold denPrefixN'
      dsimp only
      rw [hdiv, hmod]
      ring
    simp_rw [hterm]
    have hmul1 (c : ℕ) : ∑ t ∈ Finset.range Q, c * t = c * S1N Q := by
      rw [← Finset.mul_sum, S1N_eq]
    simp only [Finset.sum_add_distrib, hmul1, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, S2N_eq, S3N_eq, S4N_eq]
    ring

private theorem sum_range_mod6 (g : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, g j =
      (∑ t ∈ Finset.range ((n + 5) / 6), g (6 * t)) +
      (∑ t ∈ Finset.range ((n + 4) / 6), g (6 * t + 1)) +
      (∑ t ∈ Finset.range ((n + 3) / 6), g (6 * t + 2)) +
      (∑ t ∈ Finset.range ((n + 2) / 6), g (6 * t + 3)) +
      (∑ t ∈ Finset.range ((n + 1) / 6), g (6 * t + 4)) +
      (∑ t ∈ Finset.range (n / 6), g (6 * t + 5)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    set q := n / 6
    have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
    have hq : 6 * q + n % 6 = n := Nat.div_add_mod n 6
    interval_cases h : n % 6
    · have hstep : ∑ t ∈ Finset.range (q + 1), g (6 * t) =
          (∑ t ∈ Finset.range q, g (6 * t)) + g n := by
        rw [Finset.sum_range_succ, show 6 * q = n by omega]
      rw [show (n + 1 + 5) / 6 = q + 1 by omega, show (n + 5) / 6 = q by omega,
          show (n + 4) / 6 = q by omega, show (n + 3) / 6 = q by omega,
          show (n + 2) / 6 = q by omega, show (n + 1) / 6 = q by omega, hstep]
      omega
    · have hstep : ∑ t ∈ Finset.range (q + 1), g (6 * t + 1) =
          (∑ t ∈ Finset.range q, g (6 * t + 1)) + g n := by
        rw [Finset.sum_range_succ, hq]
      rw [show (n + 1 + 5) / 6 = q + 1 by omega, show (n + 5) / 6 = q + 1 by omega,
          show (n + 4) / 6 = q by omega, show (n + 3) / 6 = q by omega,
          show (n + 2) / 6 = q by omega, show (n + 1) / 6 = q by omega, hstep]
      omega
    · have hstep : ∑ t ∈ Finset.range (q + 1), g (6 * t + 2) =
          (∑ t ∈ Finset.range q, g (6 * t + 2)) + g n := by
        rw [Finset.sum_range_succ, hq]
      rw [show (n + 1 + 5) / 6 = q + 1 by omega, show (n + 5) / 6 = q + 1 by omega,
          show (n + 4) / 6 = q + 1 by omega, show (n + 3) / 6 = q by omega,
          show (n + 2) / 6 = q by omega, show (n + 1) / 6 = q by omega, hstep]
      omega
    · have hstep : ∑ t ∈ Finset.range (q + 1), g (6 * t + 3) =
          (∑ t ∈ Finset.range q, g (6 * t + 3)) + g n := by
        rw [Finset.sum_range_succ, hq]
      rw [show (n + 1 + 5) / 6 = q + 1 by omega, show (n + 5) / 6 = q + 1 by omega,
          show (n + 4) / 6 = q + 1 by omega, show (n + 3) / 6 = q + 1 by omega,
          show (n + 2) / 6 = q by omega, show (n + 1) / 6 = q by omega, hstep]
      omega
    · have hstep : ∑ t ∈ Finset.range (q + 1), g (6 * t + 4) =
          (∑ t ∈ Finset.range q, g (6 * t + 4)) + g n := by
        rw [Finset.sum_range_succ, hq]
      rw [show (n + 1 + 5) / 6 = q + 1 by omega, show (n + 5) / 6 = q + 1 by omega,
          show (n + 4) / 6 = q + 1 by omega, show (n + 3) / 6 = q + 1 by omega,
          show (n + 2) / 6 = q + 1 by omega, show (n + 1) / 6 = q by omega, hstep]
      omega
    · have hstep : ∑ t ∈ Finset.range (q + 1), g (6 * t + 5) =
          (∑ t ∈ Finset.range q, g (6 * t + 5)) + g n := by
        rw [Finset.sum_range_succ, hq]
      rw [show (n + 1 + 5) / 6 = q + 1 by omega, show (n + 5) / 6 = q + 1 by omega,
          show (n + 4) / 6 = q + 1 by omega, show (n + 3) / 6 = q + 1 by omega,
          show (n + 2) / 6 = q + 1 by omega, show (n + 1) / 6 = q + 1 by omega, hstep]
      omega

private theorem sumDenStep_eq (a0 step n : ℕ) :
    sumDenStep a0 step n = ∑ j ∈ Finset.range n, twiceDenN' (a0 + step * j) / 2 := by
  by_cases hn : n = 0
  · subst hn; simp [sumDenStep]
  · unfold sumDenStep
    rw [if_neg hn, sum_range_mod6 (fun j => twiceDenN' (a0 + step * j) / 2) n]
    simp only [sumDenProg6_eq]
    have e0 : ∑ t ∈ Finset.range ((n + 5) / 6), twiceDenN' (a0 + 6 * step * t) / 2 =
        ∑ t ∈ Finset.range ((n + 5) / 6), twiceDenN' (a0 + step * (6 * t)) / 2 :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    have e1 : ∑ t ∈ Finset.range ((n + 4) / 6), twiceDenN' (a0 + step + 6 * step * t) / 2 =
        ∑ t ∈ Finset.range ((n + 4) / 6), twiceDenN' (a0 + step * (6 * t + 1)) / 2 :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    have e2 : ∑ t ∈ Finset.range ((n + 3) / 6), twiceDenN' (a0 + 2 * step + 6 * step * t) / 2 =
        ∑ t ∈ Finset.range ((n + 3) / 6), twiceDenN' (a0 + step * (6 * t + 2)) / 2 :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    have e3 : ∑ t ∈ Finset.range ((n + 2) / 6), twiceDenN' (a0 + 3 * step + 6 * step * t) / 2 =
        ∑ t ∈ Finset.range ((n + 2) / 6), twiceDenN' (a0 + step * (6 * t + 3)) / 2 :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    have e4 : ∑ t ∈ Finset.range ((n + 1) / 6), twiceDenN' (a0 + 4 * step + 6 * step * t) / 2 =
        ∑ t ∈ Finset.range ((n + 1) / 6), twiceDenN' (a0 + step * (6 * t + 4)) / 2 :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    have e5 : ∑ t ∈ Finset.range (n / 6), twiceDenN' (a0 + 5 * step + 6 * step * t) / 2 =
        ∑ t ∈ Finset.range (n / 6), twiceDenN' (a0 + step * (6 * t + 5)) / 2 :=
      Finset.sum_congr rfl fun t _ => by congr 2; ring
    rw [e0, e1, e2, e3, e4, e5]

private theorem sumPreStep_eq (a0 step n : ℕ) :
    sumPreStep a0 step n = ∑ j ∈ Finset.range n, denPrefixN' (a0 + step * j) := by
  by_cases hn : n = 0
  · subst hn; simp [sumPreStep]
  · unfold sumPreStep
    rw [if_neg hn, sum_range_mod6 (fun j => denPrefixN' (a0 + step * j)) n]
    simp only [sumPreProg6_eq]
    have e0 : ∑ t ∈ Finset.range ((n + 5) / 6), denPrefixN' (a0 + 6 * step * t) =
        ∑ t ∈ Finset.range ((n + 5) / 6), denPrefixN' (a0 + step * (6 * t)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    have e1 : ∑ t ∈ Finset.range ((n + 4) / 6), denPrefixN' (a0 + step + 6 * step * t) =
        ∑ t ∈ Finset.range ((n + 4) / 6), denPrefixN' (a0 + step * (6 * t + 1)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    have e2 : ∑ t ∈ Finset.range ((n + 3) / 6), denPrefixN' (a0 + 2 * step + 6 * step * t) =
        ∑ t ∈ Finset.range ((n + 3) / 6), denPrefixN' (a0 + step * (6 * t + 2)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    have e3 : ∑ t ∈ Finset.range ((n + 2) / 6), denPrefixN' (a0 + 3 * step + 6 * step * t) =
        ∑ t ∈ Finset.range ((n + 2) / 6), denPrefixN' (a0 + step * (6 * t + 3)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    have e4 : ∑ t ∈ Finset.range ((n + 1) / 6), denPrefixN' (a0 + 4 * step + 6 * step * t) =
        ∑ t ∈ Finset.range ((n + 1) / 6), denPrefixN' (a0 + step * (6 * t + 4)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    have e5 : ∑ t ∈ Finset.range (n / 6), denPrefixN' (a0 + 5 * step + 6 * step * t) =
        ∑ t ∈ Finset.range (n / 6), denPrefixN' (a0 + step * (6 * t + 5)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    rw [e0, e1, e2, e3, e4, e5]

private theorem sumStepLin_eq {fN : ℕ → ℕ} {fZ : ℤ → ℤ} {stepFn : ℕ → ℕ → ℕ → ℕ}
    (hf_nat : ∀ n : ℕ, fZ (Int.ofNat n) = Int.ofNat (fN n))
    (hf_neg : ∀ z : ℤ, z < 0 → fZ z = 0)
    (hstep : ∀ a0 step n, stepFn a0 step n = ∑ j ∈ Finset.range n, fN (a0 + step * j))
    (A B : ℤ) (hB : B ≠ 0) (lo hi : ℕ) :
    sumStepLin stepFn A B lo hi = ∑ k ∈ Finset.Ico lo hi, fZ (A + B * k) := by
  unfold sumStepLin
  by_cases hhl : hi ≤ lo
  · rw [if_pos hhl, Finset.Ico_eq_empty (not_lt.mpr hhl), Finset.sum_empty]
  · rw [if_neg hhl]
    have hlt : lo < hi := Nat.lt_of_not_ge hhl
    by_cases hBp : B > 0
    · rw [if_pos hBp]
      dsimp only
      set A0 := A + B * (lo : ℤ)
      set len := hi - lo
      set skip := if A0 ≥ 0 then 0 else ((-A0) + B - 1).toNat / B.toNat
      have hskip_neg : ∀ j < skip, A0 + B * (j : ℤ) < 0 := by
        intro j hj
        dsimp only [skip] at hj
        split_ifs at hj with hA0
        · omega
        · have hBt : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
          have hdm := Nat.div_mul_le_self ((-A0) + B - 1).toNat B.toNat
          have hjle : j + 1 ≤ ((-A0) + B - 1).toNat / B.toNat := hj
          have hmul : (j + 1) * B.toNat ≤ ((-A0) + B - 1).toNat :=
            (Nat.mul_le_mul_right B.toNat hjle).trans hdm
          have hmul_z : ((j + 1 : ℕ) : ℤ) * (B.toNat : ℤ) ≤ (((-A0) + B - 1).toNat : ℤ) := by
            exact_mod_cast hmul
          have htn : (((-A0) + B - 1).toNat : ℤ) = -A0 + B - 1 := Int.toNat_of_nonneg (by omega)
          rw [hBt, htn] at hmul_z
          push_cast at hmul_z
          linarith
      have hskip_pos : 0 ≤ A0 + B * (skip : ℤ) := by
        dsimp only [skip]
        split_ifs with hA0
        · omega
        · have hBt : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
          have hdiv := Nat.div_add_mod ((-A0) + B - 1).toNat B.toNat
          have hmod := Nat.mod_lt ((-A0) + B - 1).toNat (show 0 < B.toNat by omega)
          have hdiv_z : (B.toNat : ℤ) * (((-A0) + B - 1).toNat / B.toNat : ℕ) +
              (((-A0) + B - 1).toNat % B.toNat : ℕ) = (((-A0) + B - 1).toNat : ℤ) := by
            exact_mod_cast hdiv
          have hmod_z : ((((-A0) + B - 1).toNat % B.toNat : ℕ) : ℤ) ≤ B - 1 := by omega
          have htn : (((-A0) + B - 1).toNat : ℤ) = -A0 + B - 1 := Int.toNat_of_nonneg (by omega)
          rw [hBt, htn] at hdiv_z
          linarith
      have hshift : ∑ k ∈ Finset.Ico lo hi, fZ (A + B * k) =
          ∑ j ∈ Finset.range len, fZ (A0 + B * j) := by
        refine Finset.sum_bij (fun k _ => k - lo) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k1 h1 k2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨lo + j, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; congr 1
          dsimp only [A0]
          have : ((k - lo : ℕ) : ℤ) = (k : ℤ) - lo := by omega
          rw [this]; ring
      rw [hshift]
      by_cases hls : len ≤ skip
      · rw [if_pos hls]
        symm; apply Finset.sum_eq_zero; intro j hj
        exact hf_neg _ (hskip_neg j (lt_of_lt_of_le (Finset.mem_range.mp hj) hls))
      · rw [if_neg hls]
        have hsl : skip ≤ len := Nat.le_of_not_ge hls
        rw [← Finset.sum_range_add_sum_Ico _ hsl]
        have hz : ∑ j ∈ Finset.range skip, fZ (A0 + B * j) = 0 :=
          Finset.sum_eq_zero fun j hj => hf_neg _ (hskip_neg j (Finset.mem_range.mp hj))
        rw [hz, zero_add, hstep]
        change ((∑ j ∈ Finset.range (len - skip), fN ((A0 + B * skip).toNat + B.toNat * j) : ℕ) : ℤ) = _
        rw [Nat.cast_sum]
        refine Finset.sum_bij (fun j _ => skip + j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro j1 _ j2 _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - skip, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hBt : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
          have hAt : ((A0 + B * skip).toNat : ℤ) = A0 + B * skip := Int.toNat_of_nonneg hskip_pos
          have heq : Int.ofNat ((A0 + B * skip).toNat + B.toNat * j) = A0 + B * ((skip + j : ℕ) : ℤ) := by
            change (((A0 + B * skip).toNat + B.toNat * j : ℕ) : ℤ) = _
            push_cast; rw [hAt, hBt]; ring
          change Int.ofNat (fN _) = _
          rw [← hf_nat, heq]
    · rw [if_neg hBp]
      dsimp only
      have hBn : B < 0 := lt_of_le_of_ne (not_lt.mp hBp) hB
      set step := (-B).toNat
      have hstep_z : (step : ℤ) = -B := Int.toNat_of_nonneg (by omega)
      set A_last := A + B * ((hi - 1 : ℕ) : ℤ)
      set len := hi - lo
      set skip := if A_last ≥ 0 then 0 else ((-A_last).toNat + step - 1) / step
      have hskip_neg : ∀ j < skip, A_last + (step : ℤ) * (j : ℤ) < 0 := by
        intro j hj
        dsimp only [skip] at hj
        split_ifs at hj with hAl
        · omega
        · have hst : 0 < step := by omega
          have hdm := Nat.div_mul_le_self ((-A_last).toNat + step - 1) step
          have hjle : j + 1 ≤ ((-A_last).toNat + step - 1) / step := hj
          have hmul : (j + 1) * step ≤ (-A_last).toNat + step - 1 :=
            (Nat.mul_le_mul_right step hjle).trans hdm
          have hmul_z : ((j + 1 : ℕ) : ℤ) * (step : ℤ) ≤ (((-A_last).toNat + step - 1 : ℕ) : ℤ) := by
            exact_mod_cast hmul
          have htn : (((-A_last).toNat + step - 1 : ℕ) : ℤ) = -A_last + step - 1 := by omega
          rw [htn] at hmul_z
          push_cast at hmul_z
          linarith
      have hskip_pos : 0 ≤ A_last + (step : ℤ) * (skip : ℤ) := by
        dsimp only [skip]
        split_ifs with hAl
        · omega
        · have hst : 0 < step := by omega
          have hdiv := Nat.div_add_mod ((-A_last).toNat + step - 1) step
          have hmod := Nat.mod_lt ((-A_last).toNat + step - 1) hst
          have hdiv_z : (step : ℤ) * (((-A_last).toNat + step - 1) / step : ℕ) +
              (((-A_last).toNat + step - 1) % step : ℕ) = (((-A_last).toNat + step - 1 : ℕ) : ℤ) := by
            exact_mod_cast hdiv
          have hmod_z : ((((-A_last).toNat + step - 1) % step : ℕ) : ℤ) ≤ (step : ℤ) - 1 := by omega
          have htn : (((-A_last).toNat + step - 1 : ℕ) : ℤ) = -A_last + step - 1 := by omega
          rw [htn] at hdiv_z
          linarith
      have hrev : ∑ k ∈ Finset.Ico lo hi, fZ (A + B * k) =
          ∑ j ∈ Finset.range len, fZ (A_last + (step : ℤ) * j) := by
        refine Finset.sum_bij (fun k _ => hi - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k1 h1 k2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨hi - 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; congr 1
          dsimp only [A_last]
          have h1 : ((hi - 1 - k : ℕ) : ℤ) = ((hi - 1 : ℕ) : ℤ) - k := by omega
          rw [h1, hstep_z]; ring
      rw [hrev]
      by_cases hls : len ≤ skip
      · rw [if_pos hls]
        symm; apply Finset.sum_eq_zero; intro j hj
        exact hf_neg _ (hskip_neg j (lt_of_lt_of_le (Finset.mem_range.mp hj) hls))
      · rw [if_neg hls]
        have hsl : skip ≤ len := Nat.le_of_not_ge hls
        rw [← Finset.sum_range_add_sum_Ico _ hsl]
        have hz : ∑ j ∈ Finset.range skip, fZ (A_last + (step : ℤ) * j) = 0 :=
          Finset.sum_eq_zero fun j hj => hf_neg _ (hskip_neg j (Finset.mem_range.mp hj))
        rw [hz, zero_add, hstep]
        change ((∑ j ∈ Finset.range (len - skip),
          fN ((A_last + (step : ℤ) * skip).toNat + step * j) : ℕ) : ℤ) = _
        rw [Nat.cast_sum]
        refine Finset.sum_bij (fun j _ => skip + j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro j1 _ j2 _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - skip, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hAt : ((A_last + (step : ℤ) * skip).toNat : ℤ) = A_last + (step : ℤ) * skip :=
            Int.toNat_of_nonneg hskip_pos
          have heq : Int.ofNat ((A_last + (step : ℤ) * skip).toNat + step * j) =
              A_last + (step : ℤ) * ((skip + j : ℕ) : ℤ) := by
            change (((A_last + (step : ℤ) * skip).toNat + step * j : ℕ) : ℤ) = _
            push_cast; rw [hAt]; ring
          change Int.ofNat (fN _) = _
          rw [← hf_nat, heq]

private theorem sumDenLin_eq (A B : ℤ) (hB : B ≠ 0) (lo hi : ℕ) :
    sumDenLin A B lo hi = ∑ k ∈ Finset.Ico lo hi, fden (A + B * k) :=
  sumStepLin_eq fden_ofNat_eq
    (fun z hz => by cases z with | ofNat n => exact absurd hz (not_lt.mpr (Int.natCast_nonneg n)) | negSucc _ => rfl)
    sumDenStep_eq A B hB lo hi

private theorem sumPreLin_eq (A B : ℤ) (hB : B ≠ 0) (lo hi : ℕ) :
    sumPreLin A B lo hi = ∑ k ∈ Finset.Ico lo hi, fpre (A + B * k) :=
  sumStepLin_eq fpre_ofNat_eq
    (fun z hz => by cases z with | ofNat n => exact absurd hz (not_lt.mpr (Int.natCast_nonneg n)) | negSucc _ => rfl)
    sumPreStep_eq A B hB lo hi

private theorem fden_nat_formula (n : ℕ) :
    2 * fden (n : ℤ) =
      2 + ((n % 6 : ℕ) : ℤ) * (((n % 6 : ℕ) : ℤ) + 1) +
        ((n / 6 : ℕ) : ℤ) * (11 + ((n % 6 : ℕ) : ℤ) * (7 + ((n % 6 : ℕ) : ℤ)) +
          ((n / 6 : ℕ) : ℤ) * (21 + 6 * ((n % 6 : ℕ) : ℤ) + 12 * ((n / 6 : ℕ) : ℤ))) := by
  have h1 : fden (n : ℤ) = Int.ofNat (twiceDenN' n / 2) := rfl
  have h2 := twiceDenN'_even n
  rw [h1]
  have h3 : (2 * (twiceDenN' n / 2) : ℤ) = (twiceDenN' n : ℤ) := by exact_mod_cast h2
  change 2 * ((twiceDenN' n / 2 : ℕ) : ℤ) = _
  rw [show (2 : ℤ) * ((twiceDenN' n / 2 : ℕ) : ℤ) = (2 * (twiceDenN' n / 2) : ℤ) by push_cast; ring, h3]
  unfold twiceDenN'
  push_cast
  ring

private theorem fpre_nat_formula (n : ℕ) :
    fpre (n : ℤ) =
      ((n % 6 : ℕ) : ℤ) * (20 + 4 * ((n % 6 : ℕ) : ℤ) * ((n % 6 : ℕ) : ℤ)) +
        ((n / 6 : ℕ) : ℤ) * (60 + ((n % 6 : ℕ) : ℤ) * (92 + ((n % 6 : ℕ) : ℤ) * (36 + 4 * ((n % 6 : ℕ) : ℤ))) +
          ((n / 6 : ℕ) : ℤ) * (276 + ((n % 6 : ℕ) : ℤ) * (216 + 36 * ((n % 6 : ℕ) : ℤ)) +
            ((n / 6 : ℕ) : ℤ) * (432 + 144 * ((n % 6 : ℕ) : ℤ) + 216 * ((n / 6 : ℕ) : ℤ)))) := by
  have h1 : fpre (n : ℤ) = Int.ofNat (denPrefixN' n) := rfl
  rw [h1]
  change (denPrefixN' n : ℤ) = _
  unfold denPrefixN'
  push_cast
  ring

private theorem fcum_top_eq (d : ℕ) :
    6 * fcum (d : ℤ) (3 * d : ℤ) = ((d : ℤ) + 3) * ((d : ℤ) + 2) * ((d : ℤ) + 1) := by
  by_cases hd6 : d < 6
  · interval_cases d <;> decide +kernel
  · have hcond : ¬ ((d : ℤ) < 0 || 3 * (d : ℤ) < 0) = true := by simp
    unfold fcum
    rw [if_neg hcond]
    dsimp only
    rw [min_self]
    have hneg : fden (3 * (d : ℤ) - 3 * d - 6) = 0 := by
      have : 3 * (d : ℤ) - 3 * d - 6 = -6 := by ring
      rw [this]; rfl
    rw [hneg, sub_zero]
    have ha0 : 3 * (d : ℤ) = ((3 * d : ℕ) : ℤ) := by push_cast; ring
    have ha1 : 3 * (d : ℤ) - d - 1 = ((2 * d - 1 : ℕ) : ℤ) := by omega
    have ha2 : 3 * (d : ℤ) - d - 2 = ((2 * d - 2 : ℕ) : ℤ) := by omega
    have ha3 : 3 * (d : ℤ) - d - 3 = ((2 * d - 3 : ℕ) : ℤ) := by omega
    have ha4 : 3 * (d : ℤ) - 2 * d - 3 = ((d - 3 : ℕ) : ℤ) := by omega
    have ha5 : 3 * (d : ℤ) - 2 * d - 4 = ((d - 4 : ℕ) : ℤ) := by omega
    have ha6 : 3 * (d : ℤ) - 2 * d - 5 = ((d - 5 : ℕ) : ℤ) := by omega
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ha0]
    have h0 := fden_nat_formula (3 * d)
    have h1 := fden_nat_formula (2 * d - 1)
    have h2 := fden_nat_formula (2 * d - 2)
    have h3 := fden_nat_formula (2 * d - 3)
    have h4 := fden_nat_formula (d - 3)
    have h5 := fden_nat_formula (d - 4)
    have h6 := fden_nat_formula (d - 5)
    set q := d / 6
    have hm : d % 6 < 6 := Nat.mod_lt d (by decide)
    have hdm : 6 * q + d % 6 = d := Nat.div_add_mod d 6
    interval_cases hr : d % 6
    · rw [show (3 * d) / 6 = 3 * q by omega, show (3 * d) % 6 = 0 by omega] at h0
      rw [show (2 * d - 1) / 6 = 2 * q - 1 by omega, show (2 * d - 1) % 6 = 5 by omega] at h1
      rw [show (2 * d - 2) / 6 = 2 * q - 1 by omega, show (2 * d - 2) % 6 = 4 by omega] at h2
      rw [show (2 * d - 3) / 6 = 2 * q - 1 by omega, show (2 * d - 3) % 6 = 3 by omega] at h3
      rw [show (d - 3) / 6 = q - 1 by omega, show (d - 3) % 6 = 3 by omega] at h4
      rw [show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 2 by omega] at h5
      rw [show (d - 5) / 6 = q - 1 by omega, show (d - 5) % 6 = 1 by omega] at h6
      have hq1 : 1 ≤ q := by omega
      have hq2 : 1 ≤ 2 * q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) := by omega
      push_cast [hq1, hq2] at h0 h1 h2 h3 h4 h5 h6
      rw [← ha0]; rw [hdz] at h0 ⊢; linear_combination 3 * (h0 - h1 - h2 - h3 + h4 + h5 + h6)
    · rw [show (3 * d) / 6 = 3 * q by omega, show (3 * d) % 6 = 3 by omega] at h0
      rw [show (2 * d - 1) / 6 = 2 * q by omega, show (2 * d - 1) % 6 = 1 by omega] at h1
      rw [show (2 * d - 2) / 6 = 2 * q by omega, show (2 * d - 2) % 6 = 0 by omega] at h2
      rw [show (2 * d - 3) / 6 = 2 * q - 1 by omega, show (2 * d - 3) % 6 = 5 by omega] at h3
      rw [show (d - 3) / 6 = q - 1 by omega, show (d - 3) % 6 = 4 by omega] at h4
      rw [show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 3 by omega] at h5
      rw [show (d - 5) / 6 = q - 1 by omega, show (d - 5) % 6 = 2 by omega] at h6
      have hq1 : 1 ≤ q := by omega
      have hq2 : 1 ≤ 2 * q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 1 := by omega
      push_cast [hq1, hq2] at h0 h1 h2 h3 h4 h5 h6
      rw [← ha0]; rw [hdz] at h0 ⊢; linear_combination 3 * (h0 - h1 - h2 - h3 + h4 + h5 + h6)
    · rw [show (3 * d) / 6 = 3 * q + 1 by omega, show (3 * d) % 6 = 0 by omega] at h0
      rw [show (2 * d - 1) / 6 = 2 * q by omega, show (2 * d - 1) % 6 = 3 by omega] at h1
      rw [show (2 * d - 2) / 6 = 2 * q by omega, show (2 * d - 2) % 6 = 2 by omega] at h2
      rw [show (2 * d - 3) / 6 = 2 * q by omega, show (2 * d - 3) % 6 = 1 by omega] at h3
      rw [show (d - 3) / 6 = q - 1 by omega, show (d - 3) % 6 = 5 by omega] at h4
      rw [show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 4 by omega] at h5
      rw [show (d - 5) / 6 = q - 1 by omega, show (d - 5) % 6 = 3 by omega] at h6
      have hq1 : 1 ≤ q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 2 := by omega
      push_cast [hq1] at h0 h1 h2 h3 h4 h5 h6
      rw [← ha0]; rw [hdz] at h0 ⊢; linear_combination 3 * (h0 - h1 - h2 - h3 + h4 + h5 + h6)
    · rw [show (3 * d) / 6 = 3 * q + 1 by omega, show (3 * d) % 6 = 3 by omega] at h0
      rw [show (2 * d - 1) / 6 = 2 * q by omega, show (2 * d - 1) % 6 = 5 by omega] at h1
      rw [show (2 * d - 2) / 6 = 2 * q by omega, show (2 * d - 2) % 6 = 4 by omega] at h2
      rw [show (2 * d - 3) / 6 = 2 * q by omega, show (2 * d - 3) % 6 = 3 by omega] at h3
      rw [show (d - 3) / 6 = q by omega, show (d - 3) % 6 = 0 by omega] at h4
      rw [show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 5 by omega] at h5
      rw [show (d - 5) / 6 = q - 1 by omega, show (d - 5) % 6 = 4 by omega] at h6
      have hq1 : 1 ≤ q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 3 := by omega
      push_cast [hq1] at h0 h1 h2 h3 h4 h5 h6
      rw [← ha0]; rw [hdz] at h0 ⊢; linear_combination 3 * (h0 - h1 - h2 - h3 + h4 + h5 + h6)
    · rw [show (3 * d) / 6 = 3 * q + 2 by omega, show (3 * d) % 6 = 0 by omega] at h0
      rw [show (2 * d - 1) / 6 = 2 * q + 1 by omega, show (2 * d - 1) % 6 = 1 by omega] at h1
      rw [show (2 * d - 2) / 6 = 2 * q + 1 by omega, show (2 * d - 2) % 6 = 0 by omega] at h2
      rw [show (2 * d - 3) / 6 = 2 * q by omega, show (2 * d - 3) % 6 = 5 by omega] at h3
      rw [show (d - 3) / 6 = q by omega, show (d - 3) % 6 = 1 by omega] at h4
      rw [show (d - 4) / 6 = q by omega, show (d - 4) % 6 = 0 by omega] at h5
      rw [show (d - 5) / 6 = q - 1 by omega, show (d - 5) % 6 = 5 by omega] at h6
      have hq1 : 1 ≤ q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 4 := by omega
      push_cast [hq1] at h0 h1 h2 h3 h4 h5 h6
      rw [← ha0]; rw [hdz] at h0 ⊢; linear_combination 3 * (h0 - h1 - h2 - h3 + h4 + h5 + h6)
    · rw [show (3 * d) / 6 = 3 * q + 2 by omega, show (3 * d) % 6 = 3 by omega] at h0
      rw [show (2 * d - 1) / 6 = 2 * q + 1 by omega, show (2 * d - 1) % 6 = 3 by omega] at h1
      rw [show (2 * d - 2) / 6 = 2 * q + 1 by omega, show (2 * d - 2) % 6 = 2 by omega] at h2
      rw [show (2 * d - 3) / 6 = 2 * q + 1 by omega, show (2 * d - 3) % 6 = 1 by omega] at h3
      rw [show (d - 3) / 6 = q by omega, show (d - 3) % 6 = 2 by omega] at h4
      rw [show (d - 4) / 6 = q by omega, show (d - 4) % 6 = 1 by omega] at h5
      rw [show (d - 5) / 6 = q by omega, show (d - 5) % 6 = 0 by omega] at h6
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 5 := by omega
      push_cast at h0 h1 h2 h3 h4 h5 h6
      rw [← ha0]; rw [hdz] at h0 ⊢; linear_combination 3 * (h0 - h1 - h2 - h3 + h4 + h5 + h6)

private theorem fbase_top_eq (d : ℕ) :
    fbase (d : ℤ) (3 * d + 1 : ℤ) =
      2 * (3 * (d : ℤ) + 2) * ((d : ℤ) + 3) * ((d : ℤ) + 2) * ((d : ℤ) + 1) := by
  by_cases hd6 : d < 6
  · interval_cases d <;> decide +kernel
  · unfold fbase
    have hneg : fpre (3 * (d : ℤ) + 1 - (3 * d + 6)) = 0 := by
      have : 3 * (d : ℤ) + 1 - (3 * d + 6) = -5 := by ring
      rw [this]; rfl
    rw [hneg, sub_zero]
    have ha0 : 3 * (d : ℤ) + 1 = ((3 * d + 1 : ℕ) : ℤ) := by push_cast; ring
    have ha1 : 3 * (d : ℤ) + 1 - (d + 1) = ((2 * d : ℕ) : ℤ) := by omega
    have ha2 : 3 * (d : ℤ) + 1 - (d + 2) = ((2 * d - 1 : ℕ) : ℤ) := by omega
    have ha3 : 3 * (d : ℤ) + 1 - (d + 3) = ((2 * d - 2 : ℕ) : ℤ) := by omega
    have ha4 : 3 * (d : ℤ) + 1 - (2 * d + 3) = ((d - 2 : ℕ) : ℤ) := by omega
    have ha5 : 3 * (d : ℤ) + 1 - (2 * d + 4) = ((d - 3 : ℕ) : ℤ) := by omega
    have ha6 : 3 * (d : ℤ) + 1 - (2 * d + 5) = ((d - 4 : ℕ) : ℤ) := by omega
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ha0,
      fpre_nat_formula, fpre_nat_formula, fpre_nat_formula, fpre_nat_formula,
      fpre_nat_formula, fpre_nat_formula, fpre_nat_formula]
    set q := d / 6
    have hm : d % 6 < 6 := Nat.mod_lt d (by decide)
    have hdm : 6 * q + d % 6 = d := Nat.div_add_mod d 6
    interval_cases hr : d % 6
    · rw [show (3 * d + 1) / 6 = 3 * q by omega, show (3 * d + 1) % 6 = 1 by omega,
          show (2 * d) / 6 = 2 * q by omega, show (2 * d) % 6 = 0 by omega,
          show (2 * d - 1) / 6 = 2 * q - 1 by omega, show (2 * d - 1) % 6 = 5 by omega,
          show (2 * d - 2) / 6 = 2 * q - 1 by omega, show (2 * d - 2) % 6 = 4 by omega,
          show (d - 2) / 6 = q - 1 by omega, show (d - 2) % 6 = 4 by omega,
          show (d - 3) / 6 = q - 1 by omega, show (d - 3) % 6 = 3 by omega,
          show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 2 by omega]
      have h1 : 1 ≤ q := by omega
      have h2 : 1 ≤ 2 * q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) := by omega
      rw [hdz]; push_cast [h1, h2]; ring
    · rw [show (3 * d + 1) / 6 = 3 * q by omega, show (3 * d + 1) % 6 = 4 by omega,
          show (2 * d) / 6 = 2 * q by omega, show (2 * d) % 6 = 2 by omega,
          show (2 * d - 1) / 6 = 2 * q by omega, show (2 * d - 1) % 6 = 1 by omega,
          show (2 * d - 2) / 6 = 2 * q by omega, show (2 * d - 2) % 6 = 0 by omega,
          show (d - 2) / 6 = q - 1 by omega, show (d - 2) % 6 = 5 by omega,
          show (d - 3) / 6 = q - 1 by omega, show (d - 3) % 6 = 4 by omega,
          show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 3 by omega]
      have h1 : 1 ≤ q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 1 := by omega
      rw [hdz]; push_cast [h1]; ring
    · rw [show (3 * d + 1) / 6 = 3 * q + 1 by omega, show (3 * d + 1) % 6 = 1 by omega,
          show (2 * d) / 6 = 2 * q by omega, show (2 * d) % 6 = 4 by omega,
          show (2 * d - 1) / 6 = 2 * q by omega, show (2 * d - 1) % 6 = 3 by omega,
          show (2 * d - 2) / 6 = 2 * q by omega, show (2 * d - 2) % 6 = 2 by omega,
          show (d - 2) / 6 = q by omega, show (d - 2) % 6 = 0 by omega,
          show (d - 3) / 6 = q - 1 by omega, show (d - 3) % 6 = 5 by omega,
          show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 4 by omega]
      have h1 : 1 ≤ q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 2 := by omega
      rw [hdz]; push_cast [h1]; ring
    · rw [show (3 * d + 1) / 6 = 3 * q + 1 by omega, show (3 * d + 1) % 6 = 4 by omega,
          show (2 * d) / 6 = 2 * q + 1 by omega, show (2 * d) % 6 = 0 by omega,
          show (2 * d - 1) / 6 = 2 * q by omega, show (2 * d - 1) % 6 = 5 by omega,
          show (2 * d - 2) / 6 = 2 * q by omega, show (2 * d - 2) % 6 = 4 by omega,
          show (d - 2) / 6 = q by omega, show (d - 2) % 6 = 1 by omega,
          show (d - 3) / 6 = q by omega, show (d - 3) % 6 = 0 by omega,
          show (d - 4) / 6 = q - 1 by omega, show (d - 4) % 6 = 5 by omega]
      have h1 : 1 ≤ q := by omega
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 3 := by omega
      rw [hdz]; push_cast [h1]; ring
    · rw [show (3 * d + 1) / 6 = 3 * q + 2 by omega, show (3 * d + 1) % 6 = 1 by omega,
          show (2 * d) / 6 = 2 * q + 1 by omega, show (2 * d) % 6 = 2 by omega,
          show (2 * d - 1) / 6 = 2 * q + 1 by omega, show (2 * d - 1) % 6 = 1 by omega,
          show (2 * d - 2) / 6 = 2 * q + 1 by omega, show (2 * d - 2) % 6 = 0 by omega,
          show (d - 2) / 6 = q by omega, show (d - 2) % 6 = 2 by omega,
          show (d - 3) / 6 = q by omega, show (d - 3) % 6 = 1 by omega,
          show (d - 4) / 6 = q by omega, show (d - 4) % 6 = 0 by omega]
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 4 := by omega
      rw [hdz]; push_cast; ring
    · rw [show (3 * d + 1) / 6 = 3 * q + 2 by omega, show (3 * d + 1) % 6 = 4 by omega,
          show (2 * d) / 6 = 2 * q + 1 by omega, show (2 * d) % 6 = 4 by omega,
          show (2 * d - 1) / 6 = 2 * q + 1 by omega, show (2 * d - 1) % 6 = 3 by omega,
          show (2 * d - 2) / 6 = 2 * q + 1 by omega, show (2 * d - 2) % 6 = 2 by omega,
          show (d - 2) / 6 = q by omega, show (d - 2) % 6 = 3 by omega,
          show (d - 3) / 6 = q by omega, show (d - 3) % 6 = 2 by omega,
          show (d - 4) / 6 = q by omega, show (d - 4) % 6 = 1 by omega]
      have hdz : (d : ℤ) = 6 * (q : ℤ) + 5 := by omega
      rw [hdz]; push_cast; ring

private theorem fcumPrefix_over_eq (d n : ℕ) (hn : 3 * d + 1 ≤ n) :
    fcumPrefix d n =
      (4 * (n : ℤ) - 6 * (d : ℤ)) * ((d : ℤ) + 3) * ((d : ℤ) + 2) * ((d : ℤ) + 1) := by
  unfold fcumPrefix
  dsimp only
  rw [min_eq_right hn]
  have h1 : fbase (d : ℤ) ((3 * d + 1 : ℕ) : ℤ) =
      2 * (3 * (d : ℤ) + 2) * ((d : ℤ) + 3) * ((d : ℤ) + 2) * ((d : ℤ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using fbase_top_eq d
  have h2 := fcum_top_eq d
  have hsub : ((n - (3 * d + 1) : ℕ) : ℤ) = (n : ℤ) - 3 * d - 1 := by omega
  rw [h1, hsub]
  linear_combination 4 * ((n : ℤ) - 3 * d - 1) * h2

private theorem hockeyCum_eq (N : ℕ) :
    hockeyCum N = ∑ x ∈ Finset.range N, fcum (x : ℤ) (3 * x : ℤ) := by
  suffices h : 24 * ∑ x ∈ Finset.range N, fcum (x : ℤ) (3 * x : ℤ) =
      ((N * (N + 1) * (N + 2) * (N + 3) : ℕ) : ℤ) by
    unfold hockeyCum
    have hdiv : 24 ∣ N * (N + 1) * (N + 2) * (N + 3) := by
      have : (24 : ℤ) ∣ ((N * (N + 1) * (N + 2) * (N + 3) : ℕ) : ℤ) := ⟨_, h.symm⟩
      exact_mod_cast this
    have h2 : 24 * (N * (N + 1) * (N + 2) * (N + 3) / 24) = N * (N + 1) * (N + 2) * (N + 3) :=
      Nat.mul_div_cancel' hdiv
    change ((N * (N + 1) * (N + 2) * (N + 3) / 24 : ℕ) : ℤ) = _
    omega
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have htop := fcum_top_eq N
    push_cast
    linear_combination 4 * htop

private theorem hockeyPref_eq (c0 c1 : ℤ) (N : ℕ) :
    hockeyPref c0 c1 N =
      ∑ x ∈ Finset.range N, (c0 + c1 * (x : ℤ)) * ((x : ℤ) + 3) * ((x : ℤ) + 2) * ((x : ℤ) + 1) := by
  have h4 (n : ℕ) : 4 * (n * (n + 1) * (n + 2) * (n + 3) / 4) = n * (n + 1) * (n + 2) * (n + 3) := by
    have hdvd : 4 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
      obtain ⟨q, rfl | rfl | rfl | rfl⟩ :
          ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := ⟨n / 4, by omega⟩
      · exact ⟨q * (4 * q + 1) * (4 * q + 2) * (4 * q + 3), by ring⟩
      · exact ⟨(4 * q + 1) * (4 * q + 2) * (4 * q + 3) * (q + 1), by ring⟩
      · exact ⟨(4 * q + 2) * (4 * q + 3) * (q + 1) * (4 * q + 5), by ring⟩
      · exact ⟨(4 * q + 3) * (q + 1) * (4 * q + 5) * (4 * q + 6), by ring⟩
    exact Nat.mul_div_cancel' hdvd
  have h5 (n : ℕ) : 5 * (n * (n + 1) * (n + 2) * (n + 3) * (n + 4) / 5) =
      n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
    have hdvd : 5 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
      obtain ⟨q, rfl | rfl | rfl | rfl | rfl⟩ :
          ∃ q, n = 5 * q ∨ n = 5 * q + 1 ∨ n = 5 * q + 2 ∨ n = 5 * q + 3 ∨ n = 5 * q + 4 :=
        ⟨n / 5, by omega⟩
      · exact ⟨q * (5 * q + 1) * (5 * q + 2) * (5 * q + 3) * (5 * q + 4), by ring⟩
      · exact ⟨(5 * q + 1) * (5 * q + 2) * (5 * q + 3) * (5 * q + 4) * (q + 1), by ring⟩
      · exact ⟨(5 * q + 2) * (5 * q + 3) * (5 * q + 4) * (q + 1) * (5 * q + 6), by ring⟩
      · exact ⟨(5 * q + 3) * (5 * q + 4) * (q + 1) * (5 * q + 6) * (5 * q + 7), by ring⟩
      · exact ⟨(5 * q + 4) * (q + 1) * (5 * q + 6) * (5 * q + 7) * (5 * q + 8), by ring⟩
    exact Nat.mul_div_cancel' hdvd
  induction N with
  | zero => simp [hockeyPref]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold hockeyPref
    dsimp only
    set A4 : ℤ := ((N * (N + 1) * (N + 2) * (N + 3) / 4 : ℕ) : ℤ)
    set B4 : ℤ := (((N + 1) * (N + 1 + 1) * (N + 1 + 2) * (N + 1 + 3) / 4 : ℕ) : ℤ)
    set A5 : ℤ := ((N * (N + 1) * (N + 2) * (N + 3) * (N + 4) / 5 : ℕ) : ℤ)
    set B5 : ℤ := (((N + 1) * (N + 1 + 1) * (N + 1 + 2) * (N + 1 + 3) * (N + 1 + 4) / 5 : ℕ) : ℤ)
    have ha4 : 4 * A4 = ((N : ℤ)) * ((N : ℤ) + 1) * ((N : ℤ) + 2) * ((N : ℤ) + 3) := by
      dsimp only [A4]; exact_mod_cast h4 N
    have hb4 : 4 * B4 = ((N : ℤ) + 1) * ((N : ℤ) + 2) * ((N : ℤ) + 3) * ((N : ℤ) + 4) := by
      have hz : 4 * B4 = (((N + 1) * (N + 1 + 1) * (N + 1 + 2) * (N + 1 + 3) : ℕ) : ℤ) := by
        dsimp only [B4]; exact_mod_cast h4 (N + 1)
      rw [hz]; push_cast; ring
    have ha5 : 5 * A5 = ((N : ℤ)) * ((N : ℤ) + 1) * ((N : ℤ) + 2) * ((N : ℤ) + 3) * ((N : ℤ) + 4) := by
      dsimp only [A5]; exact_mod_cast h5 N
    have hb5 : 5 * B5 = ((N : ℤ) + 1) * ((N : ℤ) + 2) * ((N : ℤ) + 3) * ((N : ℤ) + 4) * ((N : ℤ) + 5) := by
      have hz : 5 * B5 = (((N + 1) * (N + 1 + 1) * (N + 1 + 2) * (N + 1 + 3) * (N + 1 + 4) : ℕ) : ℤ) := by
        dsimp only [B5]; exact_mod_cast h5 (N + 1)
      rw [hz]; push_cast; ring
    have hdiff4 : B4 - A4 = ((N : ℤ) + 3) * ((N : ℤ) + 2) * ((N : ℤ) + 1) := by linarith
    have hdiff5 : B5 - A5 = ((N : ℤ) + 4) * ((N : ℤ) + 3) * ((N : ℤ) + 2) * ((N : ℤ) + 1) := by linarith
    change (c0 - 4 * c1) * B4 + c1 * B5 =
      (c0 - 4 * c1) * A4 + c1 * A5 +
      (c0 + c1 * (N : ℤ)) * ((N : ℤ) + 3) * ((N : ℤ) + 2) * ((N : ℤ) + 1)
    linear_combination (c0 - 4 * c1) * hdiff4 + c1 * hdiff5

private theorem sumCum4_eq (d : ℕ) (A : ℤ) (K : ℕ) (hK : K ≤ d + 1) :
    sumCum4 d A K = ∑ k ∈ Finset.range K, fcum (d - k : ℤ) (A - 4 * k) := by
  unfold sumCum4
  by_cases hemp : K = 0 ∨ A < 0
  · have hc : (K = 0 || A < 0) = true := by
      rcases hemp with rfl | hA
      · simp
      · simp [hA]
    rw [if_pos (by simpa using hc)]
    symm
    rcases hemp with rfl | hA
    · simp
    · apply Finset.sum_eq_zero; intro k _
      unfold fcum
      have : ((d : ℤ) - k < 0 || A - 4 * k < 0) = true := by simp; right; omega
      rw [if_pos (by simpa using this)]
  · push Not at hemp
    have hc : ¬ ((K = 0 || A < 0) = true) := by simp [hemp.1, not_lt.mpr hemp.2]
    rw [if_neg hc]
    dsimp only
    set K1 := min K (A.toNat / 4 + 1)
    set k0 := min K1 (A - 3 * (d : ℤ)).toNat
    have hK1_le : K1 ≤ K := Nat.min_le_left _ _
    have hk0_le : k0 ≤ K1 := Nat.min_le_left _ _
    rw [← Finset.sum_range_add_sum_Ico _ hK1_le]
    have htail : ∑ k ∈ Finset.Ico K1 K, fcum (d - k : ℤ) (A - 4 * k) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hneg : A - 4 * (k : ℤ) < 0 := by dsimp [K1] at hk'; omega
      unfold fcum
      have : ((d : ℤ) - k < 0 || A - 4 * k < 0) = true := by simp [hneg]
      rw [if_pos (by simpa using this)]
    rw [htail, add_zero, ← Finset.sum_range_add_sum_Ico _ hk0_le]
    congr 1
    · -- Overflow [0, k0): x = d - k runs over [d + 1 - k0, d + 1)
      rw [hockeyCum_eq (d + 1), hockeyCum_eq (d + 1 - k0)]
      have hle : d + 1 - k0 ≤ d + 1 := Nat.sub_le _ _
      rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
      refine Finset.sum_bij (fun x _ => d - x) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      · intro x1 h1 x2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨d - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro x hx
        rw [Finset.mem_Ico] at hx
        have hd_eq : (d : ℤ) - ((d - x : ℕ) : ℤ) = (x : ℤ) := by omega
        rw [hd_eq]
        unfold fcum
        have hc1 : ¬ ((x : ℤ) < 0 || 3 * (x : ℤ) < 0) = true := by simp
        have hc2 : ¬ ((x : ℤ) < 0 || A - 4 * ((d - x : ℕ) : ℤ) < 0) = true := by
          simp; dsimp [k0, K1] at hx; omega
        rw [if_neg hc1, if_neg hc2, min_self,
          min_eq_right (by dsimp [k0] at hx; omega : 3 * (x : ℤ) ≤ A - 4 * ((d - x : ℕ) : ℤ))]
    · -- Base [k0, K1): 8 sumDenLin calls
      rw [sumDenLin_eq _ (-4) (by decide), sumDenLin_eq _ (-3) (by decide),
          sumDenLin_eq _ (-3) (by decide), sumDenLin_eq _ (-3) (by decide),
          sumDenLin_eq _ (-2) (by decide), sumDenLin_eq _ (-2) (by decide),
          sumDenLin_eq _ (-2) (by decide), sumDenLin_eq _ (-1) (by decide)]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      unfold fcum
      have hcond : ¬ ((d : ℤ) - k < 0 || A - 4 * k < 0) = true := by
        simp; dsimp [K1] at hk'; omega
      rw [if_neg hcond, min_eq_left (by dsimp [k0] at hk'; omega : A - 4 * (k : ℤ) ≤ 3 * ((d : ℤ) - k))]
      have e0 : A + (-4 : ℤ) * k = A - 4 * k := by ring
      have e1 : A - d - 1 + (-3 : ℤ) * k = A - 4 * k - (d - k) - 1 := by ring
      have e2 : A - d - 2 + (-3 : ℤ) * k = A - 4 * k - (d - k) - 2 := by ring
      have e3 : A - d - 3 + (-3 : ℤ) * k = A - 4 * k - (d - k) - 3 := by ring
      have e4 : A - 2 * d - 3 + (-2 : ℤ) * k = A - 4 * k - 2 * (d - k) - 3 := by ring
      have e5 : A - 2 * d - 4 + (-2 : ℤ) * k = A - 4 * k - 2 * (d - k) - 4 := by ring
      have e6 : A - 2 * d - 5 + (-2 : ℤ) * k = A - 4 * k - 2 * (d - k) - 5 := by ring
      have e7 : A - 3 * d - 6 + (-1 : ℤ) * k = A - 4 * k - 3 * (d - k) - 6 := by ring
      rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem fcumPrefix_zero_right (d : ℕ) : fcumPrefix d 0 = 0 := by
  rw [fcumPrefix_eq, ← TaperMoments.cumulative_prefix]; simp

private theorem sumPrefLin_eq (d : ℕ) (A B : ℤ) (hB : B = -4 ∨ B = 1) (lo hi : ℕ) (hhi : hi ≤ d + 1) :
    sumPrefLin d A B lo hi =
      ∑ k ∈ Finset.Ico lo hi, fcumPrefix (d - k) (max 0 (A + B * k)).toNat := by
  unfold sumPrefLin
  by_cases hhl : hi ≤ lo
  · rw [if_pos hhl, Finset.Ico_eq_empty (not_lt.mpr hhl), Finset.sum_empty]
  · rw [if_neg hhl]
    -- Establish clipping [ka, kb) where A + B*k ≥ 1
    have hmain : ∀ (ka kb : ℕ), lo ≤ ka → kb ≤ hi →
        (∀ k ∈ Finset.Ico lo ka, A + B * k ≤ 0) →
        (∀ k ∈ Finset.Ico kb hi, A + B * k ≤ 0) →
        (∀ k ∈ Finset.Ico ka kb, 1 ≤ A + B * k) →
        (if kb ≤ ka then 0 else
          let (olo, ohi, blo, bhi) :=
            if B == -4 then
              let mid := min kb (max ka (A - 3 * (d : ℤ) - 1).toNat)
              (ka, mid, mid, kb)
            else
              let diff : ℤ := 3 * (d : ℤ) + 1 - A
              let thresh := if diff < 0 then 0 else diff.toNat / 4 + 1
              let mid := min kb (max ka thresh)
              (mid, kb, ka, mid)
          (if ohi ≤ olo then 0 else
            let c0 := 4 * A + 4 * B * d; let c1 := -4 * B - 6
            hockeyPref c0 c1 (d + 1 - olo) - hockeyPref c0 c1 (d + 1 - ohi)) +
          (if bhi ≤ blo then 0 else
            sumPreLin A B blo bhi
              - sumPreLin (A - d - 1) (B + 1) blo bhi - sumPreLin (A - d - 2) (B + 1) blo bhi - sumPreLin (A - d - 3) (B + 1) blo bhi
              + sumPreLin (A - 2 * d - 3) (B + 2) blo bhi + sumPreLin (A - 2 * d - 4) (B + 2) blo bhi + sumPreLin (A - 2 * d - 5) (B + 2) blo bhi
              - sumPreLin (A - 3 * d - 6) (B + 3) blo bhi)) =
        ∑ k ∈ Finset.Ico lo hi, fcumPrefix (d - k) (max 0 (A + B * k)).toNat := by
      intro ka kb hlo_ka hkb_hi hpre hpost hact
      by_cases hkba : kb ≤ ka
      · rw [if_pos hkba]
        symm; apply Finset.sum_eq_zero; intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hle0 : A + B * k ≤ 0 := by
          by_cases h1 : k < ka
          · exact hpre k (Finset.mem_Ico.mpr ⟨hk'.1, h1⟩)
          · exact hpost k (Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩)
        have hz : (max (0 : ℤ) (A + B * k)).toNat = 0 := by omega
        rw [hz, fcumPrefix_zero_right]
      · rw [if_neg hkba]
        have hkab : ka ≤ kb := Nat.le_of_not_ge hkba
        have hclip : ∑ k ∈ Finset.Ico lo hi, fcumPrefix (d - k) (max 0 (A + B * k)).toNat =
            ∑ k ∈ Finset.Ico ka kb, fcumPrefix (d - k) (A + B * k).toNat := by
          rw [← Finset.sum_Ico_consecutive _ hlo_ka (hkab.trans hkb_hi),
              ← Finset.sum_Ico_consecutive _ hkab hkb_hi]
          have hz1 : ∑ k ∈ Finset.Ico lo ka, fcumPrefix (d - k) (max 0 (A + B * k)).toNat = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have : (max (0 : ℤ) (A + B * k)).toNat = 0 := by have := hpre k hk; omega
              rw [this, fcumPrefix_zero_right]
          have hz2 : ∑ k ∈ Finset.Ico kb hi, fcumPrefix (d - k) (max 0 (A + B * k)).toNat = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have : (max (0 : ℤ) (A + B * k)).toNat = 0 := by have := hpost k hk; omega
              rw [this, fcumPrefix_zero_right]
          rw [hz1, zero_add, hz2, add_zero]
          apply Finset.sum_congr rfl; intro k hk
          have h1 := hact k hk
          rw [max_eq_right (by omega)]
        rw [hclip]
        have hover_eq : ∀ olo ohi : ℕ, ka ≤ olo → ohi ≤ kb →
            (∀ k ∈ Finset.Ico olo ohi, 3 * (d - k) + 1 ≤ (A + B * k).toNat) →
            (if ohi ≤ olo then 0 else
              let c0 := 4 * A + 4 * B * d; let c1 := -4 * B - 6
              hockeyPref c0 c1 (d + 1 - olo) - hockeyPref c0 c1 (d + 1 - ohi)) =
            ∑ k ∈ Finset.Ico olo ohi, fcumPrefix (d - k) (A + B * k).toNat := by
          intro olo ohi holo hohi hov
          by_cases h0 : ohi ≤ olo
          · rw [if_pos h0, Finset.Ico_eq_empty (not_lt.mpr h0), Finset.sum_empty]
          · rw [if_neg h0]
            dsimp only
            set c0 := 4 * A + 4 * B * d
            set c1 := -4 * B - 6
            rw [hockeyPref_eq, hockeyPref_eq]
            have hle : d + 1 - ohi ≤ d + 1 - olo := Nat.sub_le_sub_left (Nat.le_of_not_ge h0) _
            rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
            refine Finset.sum_bij (fun x _ => d - x) ?_ ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
            · intro x1 h1 x2 h2 h; rw [Finset.mem_Ico] at h1 h2; omega
            · intro k hk; rw [Finset.mem_Ico] at hk
              exact ⟨d - k, Finset.mem_Ico.mpr (by omega), by omega⟩
            · intro x hx
              rw [Finset.mem_Ico] at hx
              have hk_mem : d - x ∈ Finset.Ico olo ohi := Finset.mem_Ico.mpr (by omega)
              have hact_k := hact (d - x) (Finset.mem_Ico.mpr (by omega))
              have hov_k := hov (d - x) hk_mem
              rw [fcumPrefix_over_eq _ _ hov_k]
              have hdx : d - (d - x) = x := by omega
              have hkx : ((d - x : ℕ) : ℤ) = (d : ℤ) - x := by omega
              have htn : ((A + B * ((d - x : ℕ) : ℤ)).toNat : ℤ) = A + B * ((d - x : ℕ) : ℤ) :=
                Int.toNat_of_nonneg (by omega)
              rw [hdx, htn, hkx]
              dsimp only [c0, c1]
              ring
        have hbase_eq : ∀ blo bhi : ℕ, ka ≤ blo → bhi ≤ kb →
            (∀ k ∈ Finset.Ico blo bhi, (A + B * k).toNat ≤ 3 * (d - k) + 1) →
            (if bhi ≤ blo then 0 else
              sumPreLin A B blo bhi
                - sumPreLin (A - d - 1) (B + 1) blo bhi - sumPreLin (A - d - 2) (B + 1) blo bhi - sumPreLin (A - d - 3) (B + 1) blo bhi
                + sumPreLin (A - 2 * d - 3) (B + 2) blo bhi + sumPreLin (A - 2 * d - 4) (B + 2) blo bhi + sumPreLin (A - 2 * d - 5) (B + 2) blo bhi
                - sumPreLin (A - 3 * d - 6) (B + 3) blo bhi) =
            ∑ k ∈ Finset.Ico blo bhi, fcumPrefix (d - k) (A + B * k).toNat := by
          intro blo bhi hblo hbhi hba
          by_cases h0 : bhi ≤ blo
          · rw [if_pos h0, Finset.Ico_eq_empty (not_lt.mpr h0), Finset.sum_empty]
          · rw [if_neg h0]
            have hB0 : B ≠ 0 := by rcases hB with rfl | rfl <;> decide
            have hB1 : B + 1 ≠ 0 := by rcases hB with rfl | rfl <;> decide
            have hB2 : B + 2 ≠ 0 := by rcases hB with rfl | rfl <;> decide
            have hB3 : B + 3 ≠ 0 := by rcases hB with rfl | rfl <;> decide
            rw [sumPreLin_eq _ _ hB0, sumPreLin_eq _ _ hB1, sumPreLin_eq _ _ hB1, sumPreLin_eq _ _ hB1,
                sumPreLin_eq _ _ hB2, sumPreLin_eq _ _ hB2, sumPreLin_eq _ _ hB2, sumPreLin_eq _ _ hB3]
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' := Finset.mem_Ico.mp hk
            have hact_k := hact k (Finset.mem_Ico.mpr (by omega))
            have hba_k := hba k hk
            unfold fcumPrefix fbase
            dsimp only
            rw [min_eq_left hba_k, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
            have htn : ((A + B * k).toNat : ℤ) = A + B * k := Int.toNat_of_nonneg (by omega)
            have hdk : ((d - k : ℕ) : ℤ) = (d : ℤ) - k := by omega
            rw [htn, hdk]
            have e1 : A - d - 1 + (B + 1) * k = A + B * k - ((d : ℤ) - k + 1) := by ring
            have e2 : A - d - 2 + (B + 1) * k = A + B * k - ((d : ℤ) - k + 2) := by ring
            have e3 : A - d - 3 + (B + 1) * k = A + B * k - ((d : ℤ) - k + 3) := by ring
            have e4 : A - 2 * d - 3 + (B + 2) * k = A + B * k - (2 * ((d : ℤ) - k) + 3) := by ring
            have e5 : A - 2 * d - 4 + (B + 2) * k = A + B * k - (2 * ((d : ℤ) - k) + 4) := by ring
            have e6 : A - 2 * d - 5 + (B + 2) * k = A + B * k - (2 * ((d : ℤ) - k) + 5) := by ring
            have e7 : A - 3 * d - 6 + (B + 3) * k = A + B * k - (3 * ((d : ℤ) - k) + 6) := by ring
            rw [e1, e2, e3, e4, e5, e6, e7]
        rcases hB with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte]
          set mid := min kb (max ka (A - 3 * (d : ℤ) - 1).toNat)
          have hm1 : ka ≤ mid := le_min hkab (le_max_left _ _)
          have hm2 : mid ≤ kb := min_le_left _ _
          rw [hover_eq ka mid le_rfl hm2 (fun k hk => by
                have hk' := Finset.mem_Ico.mp hk; have ha := hact k (Finset.mem_Ico.mpr (by omega))
                dsimp [mid] at hk'; omega),
              hbase_eq mid kb hm1 le_rfl (fun k hk => by
                have hk' := Finset.mem_Ico.mp hk; have ha := hact k (Finset.mem_Ico.mpr (by omega))
                dsimp [mid] at hk'; omega),
              Finset.sum_Ico_consecutive _ hm1 hm2]
        · simp only [show ((1 : ℤ) == -4) = false by decide, Bool.false_eq_true, ↓reduceIte]
          set diff : ℤ := 3 * (d : ℤ) + 1 - A
          set thresh := if diff < 0 then 0 else diff.toNat / 4 + 1
          set mid := min kb (max ka thresh)
          have hm1 : ka ≤ mid := le_min hkab (le_max_left _ _)
          have hm2 : mid ≤ kb := min_le_left _ _
          rw [hover_eq mid kb hm1 le_rfl (fun k hk => by
                have hk' := Finset.mem_Ico.mp hk; have ha := hact k (Finset.mem_Ico.mpr (by omega))
                dsimp [mid, thresh, diff] at hk'
                split_ifs at hk' <;> omega),
              hbase_eq ka mid le_rfl hm2 (fun k hk => by
                have hk' := Finset.mem_Ico.mp hk; have ha := hact k (Finset.mem_Ico.mpr (by omega))
                dsimp [mid, thresh, diff] at hk'
                split_ifs at hk' <;> omega),
              add_comm, Finset.sum_Ico_consecutive _ hm1 hm2]
    rcases hB with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hA1 : A < 1
      · rw [if_pos hA1]
        have := hmain lo 0 le_rfl (Nat.zero_le hi)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
        simpa only [beq_self_eq_true, ↓reduceIte] using this
      · rw [if_neg hA1]
        have := hmain lo (min hi ((A - 1).toNat / 4 + 1)) le_rfl (Nat.min_le_left _ _)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
        simpa only [beq_self_eq_true, ↓reduceIte] using this
    · simp only [show ((1 : ℤ) == -4) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have := hmain (max lo (1 - A).toNat) hi (le_max_left _ _) le_rfl
        (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
        (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
        (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
      simpa only [show ((1 : ℤ) == -4) = false by decide, Bool.false_eq_true, ↓reduceIte] using this

private theorem sumBandLin_eq (d : ℕ) (loA hiA B : ℤ) (hB : B = -4 ∨ B = 1) (hlo : loA ≤ hiA)
    (K : ℕ) (hK : K ≤ d + 1) :
    sumBandLin d loA hiA B K =
      ∑ k ∈ Finset.range K, sumCum3_24 (d - k : ℤ) (loA + B * k) (hiA + B * k) := by
  unfold sumBandLin
  by_cases hK0 : K = 0
  · subst hK0; simp
  · have hcond : ¬ ((K = 0 || hiA < loA) = true) := by simp [hK0, not_lt.mpr hlo]
    rw [if_neg hcond]
    have hact : ∀ (ka kb : ℕ), kb ≤ K →
        (∀ k < ka, hiA + B * k < 0) →
        (∀ k ∈ Finset.Ico kb K, hiA + B * k < 0) →
        (∀ k ∈ Finset.Ico ka kb, 0 ≤ hiA + B * k) →
        (if kb ≤ ka then 0 else sumPrefLin d (hiA + 1) B ka kb - sumPrefLin d loA B ka kb) =
        ∑ k ∈ Finset.range K, sumCum3_24 (d - k : ℤ) (loA + B * k) (hiA + B * k) := by
      intro ka kb hkb hpre hpost hgood
      by_cases hkba : kb ≤ ka
      · rw [if_pos hkba]
        symm; apply Finset.sum_eq_zero; intro k hk
        have hk' := Finset.mem_range.mp hk
        have hneg : hiA + B * k < 0 := by
          by_cases h1 : k < ka
          · exact hpre k h1
          · exact hpost k (Finset.mem_Ico.mpr ⟨by omega, hk'⟩)
        unfold sumCum3_24; simp [hneg]
      · rw [if_neg hkba]
        have hkab : ka ≤ kb := Nat.le_of_not_ge hkba
        rw [← Finset.sum_range_add_sum_Ico _ hkb, ← Finset.sum_range_add_sum_Ico _ hkab]
        have hz1 : ∑ k ∈ Finset.range ka, sumCum3_24 (d - k : ℤ) (loA + B * k) (hiA + B * k) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hneg := hpre k (Finset.mem_range.mp hk); unfold sumCum3_24; simp [hneg]
        have hz2 : ∑ k ∈ Finset.Ico kb K, sumCum3_24 (d - k : ℤ) (loA + B * k) (hiA + B * k) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hneg := hpost k hk; unfold sumCum3_24; simp [hneg]
        rw [hz1, zero_add, hz2, add_zero,
          sumPrefLin_eq d (hiA + 1) B hB ka kb (hkb.trans hK),
          sumPrefLin_eq d loA B hB ka kb (hkb.trans hK), ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hnn := hgood k hk
        unfold sumCum3_24
        have hc : ¬ ((d : ℤ) - k < 0 || hiA + B * k < loA + B * k || hiA + B * k < 0) = true := by
          simp; omega
        rw [if_neg hc, fcumPrefix_eq, fcumPrefix_eq]
        have hdk : ((d : ℤ) - k).toNat = d - k := by omega
        have hhi1 : (max (0 : ℤ) (hiA + 1 + B * k)).toNat = (hiA + B * k + 1).toNat := by omega
        rw [hdk, hhi1]
    rcases hB with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hh : hiA < 0
      · rw [if_pos hh]
        exact hact 0 0 (Nat.zero_le _) (fun k hk => by omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
      · rw [if_neg hh]
        exact hact 0 (min K (hiA.toNat / 4 + 1)) (Nat.min_le_left _ _)
          (fun k hk => by omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
          (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
    · simp only [show ((1 : ℤ) == -4) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact hact (-hiA).toNat K le_rfl
        (fun k hk => by omega)
        (fun k hk => by have := Finset.mem_Ico.mp hk; omega)
        (fun k hk => by have := Finset.mem_Ico.mp hk; omega)

private theorem rowSum24O1_eq (m J T d s a_cut : ℕ) :
    rowSum24O1 m J T d s a_cut = rowSum24 m J T d s a_cut := by
  unfold rowSum24O1 rowSum24
  dsimp only
  by_cases hend : m + J - s = 0
  · rw [if_pos hend, if_pos hend]
  · rw [if_neg hend, if_neg hend]
    set a_end := m + J - s
    set ac := min a_cut a_end
    set K1 := min d T + 1
    have hK1 : K1 ≤ d + 1 := by dsimp [K1]; omega
    congr 1
    · congr 1
      · -- part1
        rw [sumCum4_eq d J K1 hK1, Finset.mul_sum]
        have hm_eq : (if m < ac then sumBandLin d ((m : ℤ) - 1 + J - (ac - 1 : ℕ)) ((J : ℤ) - 1) (-4) K1 else 0) =
            ∑ k ∈ Finset.range K1, if m < ac then
              sumCum3_24 (d - k : ℤ) ((m : ℤ) - 1 + J - (ac - 1 : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k) else 0 := by
          by_cases hma : m < ac
          · rw [if_pos hma, sumBandLin_eq d _ _ (-4) (Or.inl rfl) (by omega) K1 hK1]
            apply Finset.sum_congr rfl; intro k _; rw [if_pos hma]; congr 1 <;> ring
          · rw [if_neg hma]; symm; apply Finset.sum_eq_zero; intro k _; rw [if_neg hma]
        have hJ_eq : (if 0 < min ac J then sumBandLin d ((J : ℤ) - (min ac J : ℕ)) ((J : ℤ) - 1) (-4) K1 else 0) =
            ∑ k ∈ Finset.range K1, if 0 < min ac J then
              sumCum3_24 (d - k : ℤ) ((J : ℤ) - (min ac J : ℕ) - 4 * k) ((J : ℤ) - 1 - 4 * k) else 0 := by
          by_cases hp : 0 < min ac J
          · rw [if_pos hp, sumBandLin_eq d _ _ (-4) (Or.inl rfl) (by omega) K1 hK1]
            apply Finset.sum_congr rfl; intro k _; rw [if_pos hp]; congr 1 <;> ring
          · rw [if_neg hp]; symm; apply Finset.sum_eq_zero; intro k _; rw [if_neg hp]
        rw [hm_eq, hJ_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [fcum_eq]
        have hcm : (Int.ofNat (min ac m) : ℤ) = min (ac : ℤ) (m : ℤ) := by
          change ((min ac m : ℕ) : ℤ) = _; omega
        rw [hcm]
      · -- part2a
        set a_mid := min a_end J
        by_cases hmid : ac < a_mid
        · rw [if_pos hmid, if_pos hmid]
          set bal : ℤ := (m : ℤ) - s - 1 + d
          by_cases hbal : bal < 0
          · rw [if_pos hbal, if_pos hbal]
          · rw [if_neg hbal, if_neg hbal]
            set K2 := (min (d : ℤ) (bal / 5) + 1).toNat
            have hK2 : K2 ≤ d + 1 := by dsimp [K2]; omega
            rw [sumBandLin_eq d _ _ (-4) (Or.inl rfl) (by omega) K2 hK2,
                sumBandLin_eq d _ _ 1 (Or.inr rfl) (by omega) K2 hK2,
                ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _
            congr 1 <;> congr 1 <;> ring
        · rw [if_neg hmid, if_neg hmid]
    · -- part2b
      set a_st2 := max ac J
      by_cases hst : a_st2 < a_end
      · rw [if_pos hst, if_pos hst, sumPrefLin_eq d _ (-4) (Or.inl rfl) 0 (d + 1) le_rfl]
        have hico : Finset.Ico 0 (d + 1) = Finset.range (d + 1) := by ext x; simp
        rw [hico]
        apply Finset.sum_congr rfl; intro k hk
        have hk' := Finset.mem_range.mp hk
        unfold sumCum3_24
        by_cases hhi : (m : ℤ) - s + J - 1 - 4 * k - a_st2 < 0
        · have hc : ((d : ℤ) - k < 0 || (m : ℤ) - s + J - 1 - 4 * k - a_st2 < 0 ||
              (m : ℤ) - s + J - 1 - 4 * k - a_st2 < 0) = true := by simp [hhi]
          rw [if_pos (by simpa using hc)]
          have hz : (max (0 : ℤ) ((m : ℤ) - s + J - a_st2 + (-4) * k)).toNat = 0 := by omega
          rw [hz, fcumPrefix_zero_right]
        · have hc : ¬ ((d : ℤ) - k < 0 || (m : ℤ) - s + J - 1 - 4 * k - a_st2 < 0 ||
              (m : ℤ) - s + J - 1 - 4 * k - a_st2 < 0) = true := by simp; omega
          rw [if_neg hc, fcumPrefix_eq]
          have h0 : TaperMoments.cumPrefix ((d : ℤ) - k).toNat (max (0 : ℤ) 0).toNat = 0 := by
            rw [show (max (0 : ℤ) 0).toNat = 0 from rfl, ← fcumPrefix_eq]
            exact fcumPrefix_zero_right _
          rw [h0, sub_zero]
          have ha : ((d : ℤ) - k).toNat = d - k := by omega
          have hb : ((m : ℤ) - s + J - 1 - 4 * k - a_st2 + 1).toNat =
              (max (0 : ℤ) ((m : ℤ) - s + J - a_st2 + (-4) * k)).toNat := by omega
          rw [ha, hb]
      · rw [if_neg hst, if_neg hst]

private theorem layerCard5_eq_sumCum4 (s J T : ℕ) :
    layerCard5 s J T = sumCum4 s J (min s T + 1) := by
  rw [sumCum4_eq s J (min s T + 1) (by omega)]
  unfold layerCard5
  apply Finset.sum_congr rfl; intro k _; exact (fcum_eq _ _).symm

private theorem layerIdx24_eq_O1 (s J T : ℕ) :
    layerIdx24 s J T =
      24 * (J : ℤ) * sumCum4 s J (min s T + 1) - sumPrefLin s J (-4) 0 (min s T + 1) := by
  rw [sumCum4_eq s J (min s T + 1) (by omega),
      sumPrefLin_eq s J (-4) (Or.inl rfl) 0 (min s T + 1) (by omega),
      Finset.mul_sum, show Finset.Ico 0 (min s T + 1) = Finset.range (min s T + 1) by ext x; simp,
      ← Finset.sum_sub_distrib]
  unfold layerIdx24
  apply Finset.sum_congr rfl; intro k _
  by_cases hJ : J < 4 * k
  · rw [if_pos hJ]
    have hc : fcum (s - k : ℤ) (J - 4 * k : ℤ) = 0 := by
      unfold fcum; have : ((s : ℤ) - k < 0 || (J : ℤ) - 4 * k < 0) = true := by simp; right; omega
      rw [if_pos (by simpa using this)]
    have hz : (max (0 : ℤ) ((J : ℤ) + (-4) * k)).toNat = 0 := by omega
    rw [hc, hz, fcumPrefix_zero_right]; ring
  · rw [if_neg hJ, fcum_eq, fcumPrefix_eq]
    have htn : (max (0 : ℤ) ((J : ℤ) + (-4) * k)).toNat = J - 4 * k := by omega
    rw [htn]

/-! ### Fast `O(1)` Kernel Verification (`~50s` Total for All 1,351 Rows!) -/

/-- Smooth 6-piece closed-form split schedule `a_cut(s)` for `m = 1000, B = 1350, J = 720, T₄ = 180`. -/
private def aCut1000 (s : ℕ) : ℕ :=
  if s < 180 then 0
  else if s ≤ 500 then 1000 - s
  else if s ≤ 750 then 501 - (s - 500) * 224 / 250
  else if s ≤ 1000 then 277 - (s - 750) * 162 / 250
  else if s ≤ 1200 then 115 - (s - 1000) * 76 / 200
  else 39 - (s - 1200) * 28 / 150

private theorem plateau_card : sumCum4 720 720 181 = 480966031 := by decide +kernel
private theorem plateau_idx24 :
    24 * 720 * sumCum4 720 720 181 - sumPrefLin 720 720 (-4) 0 181 = 6641976120336 := by
  decide +kernel

private theorem sym_0_720 :
    fsum (fun s => sumCum4 s 720 (min s 180 + 1)) 0 720 = 201866096150 := by decide +kernel

private theorem dim_0_720 :
    (548421882153967220232 : ℤ) ≤
      fsum (fun s =>
        24 * ((1000 * 179643 : ℤ) - 133415 * (s : ℤ)) * sumCum4 s 720 (min s 180 + 1) +
        (24 * 720 * sumCum4 s 720 (min s 180 + 1) - sumPrefLin s 720 (-4) 0 (min s 180 + 1))) 0 720 := by
  decide +kernel

private def rkChunkO1 (lo len : ℕ) : ℤ :=
  fsum (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) lo len

private theorem rk_c0 : rkChunkO1 0 250 ≤ 158208018503232 := by decide +kernel
private theorem rk_c1 : rkChunkO1 250 250 ≤ 1290822259937928 := by decide +kernel
private theorem rk_c2 : rkChunkO1 500 250 ≤ 1089338071659792 := by decide +kernel
private theorem rk_c3 : rkChunkO1 750 250 ≤ 495487447719960 := by decide +kernel
private theorem rk_c4 : rkChunkO1 1000 250 ≤ 133930875667344 := by decide +kernel
private theorem rk_c5 : rkChunkO1 1250 101 ≤ 10890344993256 := by decide +kernel

private theorem fsum_split (f : ℕ → ℤ) (lo a b : ℕ) :
    fsum f lo (a + b) = fsum f lo a + fsum f (lo + a) b := by
  induction b with
  | zero => simp [fsum]
  | succ b ih => rw [Nat.add_succ, fsum, fsum, ih, Nat.add_assoc, add_assoc]

private theorem sum_Ico_linear_z (lo n : ℕ) :
    2 * ∑ s ∈ Finset.Ico lo (lo + n), (s : ℤ) = (2 * (lo : ℤ) + (n : ℤ) - 1) * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right lo n), mul_add, ih]
    push_cast
    ring

private theorem sym_plateau_eq :
    ∑ s ∈ Finset.Ico 720 1351, layerCard5 s 720 180 = 303489565561 := by
  have hconst : ∀ s ∈ Finset.Ico 720 1351, layerCard5 s 720 180 = 480966031 := by
    intro s hs
    rw [layerCard5_plateau (Finset.mem_Ico.mp hs).1, layerCard5_eq_sumCum4]
    exact plateau_card
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  decide

private theorem dim_plateau_eq :
    ∑ s ∈ Finset.Ico (720 : ℕ) 1351,
      (24 * ((1000 * 179643 : ℤ) - 133415 * (s : ℤ)) * layerCard5 s 720 180 + layerIdx24 s 720 180) =
      302705715641996239416 := by
  have hconst : ∀ s ∈ Finset.Ico (720 : ℕ) 1351,
      24 * ((1000 * 179643 : ℤ) - 133415 * (s : ℤ)) * layerCard5 s 720 180 + layerIdx24 s 720 180 =
      (24 * (1000 * 179643 : ℤ) * 480966031 + 6641976120336) -
        (24 * 133415 * 480966031) * (s : ℤ) := by
    intro s hs
    have hge := (Finset.mem_Ico.mp hs).1
    rw [layerCard5_plateau hge, layerCard5_eq_sumCum4]
    have hpc : sumCum4 720 (720 : ℤ) (min 720 180 + 1) = 480966031 := plateau_card
    simp only [Nat.cast_ofNat]
    rw [hpc, layerIdx24_plateau hge, layerIdx24_eq_O1]
    simp only [Nat.cast_ofNat]
    have hpi : 24 * (720 : ℤ) * sumCum4 720 720 (min 720 180 + 1) -
        sumPrefLin 720 720 (-4) 0 (min 720 180 + 1) = 6641976120336 := plateau_idx24
    rw [hpi]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hlin : ∑ s ∈ Finset.Ico (720 : ℕ) 1351, (s : ℤ) = 653085 := by
    have h := sum_Ico_linear_z 720 631
    norm_num at h
    omega
  rw [hlin]
  decide

private theorem sym_total_eq :
    ∑ s ∈ Finset.range 1351, layerCard5 s 720 180 = (bank4SymCount : ℤ) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by decide : 720 ≤ 1351), sym_plateau_eq]
  have hhead : ∑ s ∈ Finset.range 720, layerCard5 s 720 180 =
      fsum (fun s => sumCum4 s 720 (min s 180 + 1)) 0 720 := by
    rw [fsum_zero_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => layerCard5_eq_sumCum4 s 720 180
  rw [hhead, sym_0_720]
  decide

private theorem dim_total_ge :
    (24 * 35463649908165144152 : ℤ) ≤
      ∑ s ∈ Finset.range 1351,
        (24 * ((1000 * 179643 : ℤ) - 133415 * (s : ℤ)) * layerCard5 s 720 180 + layerIdx24 s 720 180) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by decide : 720 ≤ 1351), dim_plateau_eq]
  have hhead : ∑ s ∈ Finset.range 720,
      (24 * ((1000 * 179643 : ℤ) - 133415 * (s : ℤ)) * layerCard5 s 720 180 + layerIdx24 s 720 180) =
      fsum (fun s =>
        24 * ((1000 * 179643 : ℤ) - 133415 * (s : ℤ)) * sumCum4 s 720 (min s 180 + 1) +
        (24 * 720 * sumCum4 s 720 (min s 180 + 1) - sumPrefLin s 720 (-4) 0 (min s 180 + 1))) 0 720 := by
    rw [fsum_zero_eq_sum_range]
    apply Finset.sum_congr rfl; intro s _
    rw [layerCard5_eq_sumCum4, layerIdx24_eq_O1]
    simp only [Nat.cast_ofNat]
  rw [hhead]
  linarith [dim_0_720]

private theorem rk_total_le :
    ∑ s ∈ Finset.range 1351, rowSum24 1000 720 180 (min s 720) s (aCut1000 s) ≤
      24 * 132444875770063 := by
  have hrew : ∑ s ∈ Finset.range 1351, rowSum24 1000 720 180 (min s 720) s (aCut1000 s) =
      fsum (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 1351 := by
    rw [fsum_zero_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => (rowSum24O1_eq _ _ _ _ _ _).symm
  rw [hrew]
  have h5 := fsum_split (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 1250 101
  have h4 := fsum_split (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 1000 250
  have h3 := fsum_split (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 750 250
  have h2 := fsum_split (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 500 250
  have h1 := fsum_split (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 250 250
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  have hsp : fsum (fun s => rowSum24O1 1000 720 180 (min s 720) s (aCut1000 s)) 0 1351 =
      rkChunkO1 0 250 + rkChunkO1 250 250 + rkChunkO1 500 250 +
      rkChunkO1 750 250 + rkChunkO1 1000 250 + rkChunkO1 1250 101 := by
    unfold rkChunkO1
    linarith [h1, h2, h3, h4, h5]
  rw [hsp]
  linarith [rk_c0, rk_c1, rk_c2, rk_c3, rk_c4, rk_c5]

private def primaryCutoff4 : ℕ := 1000 * 179643 - 1
private def layerWidth4 : ℕ := 46232
private def sourceRank4 : ℕ := 744020394297749080
private def requiredOrder4 (T : ℕ) : ℕ := 1 + (primaryCutoff4 - T) / layerWidth4

private theorem primary_kernel_room :
    262144 * 132444875770063 + sourceRank4 ≤ 35463649908165144152 := by
  decide

private theorem primary_ceil_gt :
    layerWidth4 * (bank4LayerNeed - 1) < sourceRank4 := by
  decide

end PrimaryBankData

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 K1_13_6 PolynomialDifferential ReedSolomon.HiddenDerivative FrobeniusLocator
open NodeRank
open scoped BigOperators

/-! ### Part 1: Exact Dimension of `bank4AmbientSpace` and `bank4_support` -/

theorem finrank_bank4AmbientSpace :
    Module.finrank K1_13_6.GenericField bank4AmbientSpace = bank4SymCount := by
  classical
  have hset : Box5Support 1350 720 180 = (box5SymFinset 1350 720 180 : Set JetExp5) := by
    ext e
    simp only [Box5Support, Set.mem_ofPred_eq, Finset.mem_coe, mem_box5SymFinset]
    have h1 : e.sum (fun _ a => a) = e.weight gradeWeight5 := by
      rw [weight_gradeWeight5]; simp [Finsupp.sum_fintype, Fin.sum_univ_five]
    have h2 : e.sum (fun i a => i.val * a) = e.weight oldWeight5 := by
      rw [weight_oldWeight5]; simp [Finsupp.sum_fintype, Fin.sum_univ_five]
    rw [h1, h2]
  have hfin : (Box5Support 1350 720 180).Finite := by
    rw [hset]; exact (box5SymFinset 1350 720 180).finite_toSet
  letI : Fintype (Box5Support 1350 720 180) := hfin.fintype
  have hfr : Module.finrank K1_13_6.GenericField bank4AmbientSpace =
      (box5SymFinset 1350 720 180).card := by
    unfold bank4AmbientSpace
    rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K1_13_6.GenericField _)]
    rw [← Set.toFinset_card _]
    congr 1
    ext e
    simp [hset]
  have hcard : ((box5SymFinset 1350 720 180).card : ℤ) = (bank4SymCount : ℤ) := by
    rw [box5SymFinset_card, sym_total_eq]
  rw [hfr]
  omega

/-- Frozen Module Group 1 export: every polynomial in `bank4ContactSpace` has total degree `≤ 1350`. -/
theorem bank4_support {Γ s l} {Q : GeoJets5} (hQ : Q ∈ bank4ContactSpace Γ s l) :
    Q.totalDegree ≤ 1350 :=
  bank4ContactSpace_support hQ

/-! ### Part 2: Order-4 (`Row5`) Specialization, Locator Lines, and Contact Order -/

private abbrev Symbol5 := MvPolynomial (Fin 5) K1_13.Geom

private def symbolAt5 (x : K1_13.Geom) : Row5 →+* Symbol5 :=
  MvPolynomial.map (Polynomial.evalRingHom x)

private def symbolLinear5 (x : K1_13.Geom) : Row5 →ₗ[K1_13.Geom] Symbol5 where
  toFun P := symbolAt5 x P
  map_add' := map_add _
  map_smul' c P := by
    simp only [RingHom.id_apply]
    have h1 : c • P = MvPolynomial.C (Polynomial.C c) * P := by
      ext m; simp [Polynomial.smul_eq_C_mul]
    have h2 : c • symbolAt5 x P = MvPolynomial.C c * symbolAt5 x P := by
      ext m; simp
    rw [h1, h2, map_mul]
    simp [symbolAt5]

private def linearFactor5 (x : K1_13.Geom) : Polynomial K1_13.Geom :=
  Polynomial.X - Polynomial.C x

private theorem linearFactor5_ne (x : K1_13.Geom) : linearFactor5 x ≠ 0 :=
  Polynomial.X_sub_C_ne_zero x

private theorem linearFactor5_degree (x : K1_13.Geom) : (linearFactor5 x).natDegree = 1 :=
  Polynomial.natDegree_X_sub_C x

private theorem support_linear_mul5 (x : K1_13.Geom) (P : Row5) :
    (MvPolynomial.C (linearFactor5 x) * P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, mul_ne_zero_iff]
  exact and_iff_right (linearFactor5_ne x)

private theorem divide_specialization5 (P : Row5) (x : K1_13.Geom) (hP : symbolAt5 x P = 0) :
    ∃ Q : Row5, MvPolynomial.C (linearFactor5 x) * Q = P := by
  let Q : Row5 := AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange.linearMap (Polynomial.divByMonicHom (linearFactor5 x))
      (AddMonoidAlgebra.coeff P))
  refine ⟨Q, MvPolynomial.ext _ _ fun m => ?_⟩
  have hroot : (P.coeff m).eval x = 0 := by
    have h := congrArg (fun B : Symbol5 => B.coeff m) hP
    change (symbolAt5 x P).coeff m = (0 : Symbol5).coeff m at h
    rw [symbolAt5, MvPolynomial.coeff_map] at h
    exact h
  rw [MvPolynomial.coeff_C_mul]
  change (linearFactor5 x) * ((P.coeff m) /ₘ (linearFactor5 x)) = P.coeff m
  exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot

private theorem exists_fresh5 : ∃ x : K1_13.Geom, ∀ i : K1.I, x ≠ K1_13.embed (K1.node i) := by
  classical
  let bad : Finset K1_13.Geom := Finset.univ.image (fun i : K1.I => K1_13.embed (K1.node i))
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
  refine ⟨x, fun i h => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)⟩

private def line5 (P : Row5) (S U : Polynomial K1_13.Geom) :
    Polynomial (Polynomial K1_13.Geom) :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 5 => Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) P

private theorem eval_line5 (P : Row5) (S U : Polynomial K1_13.Geom) (c : K1_13.Geom) :
    (line5 P S U).eval (Polynomial.C c) = K1_13.atJet P (S + c • U) := by
  let ev : Polynomial (Polynomial K1_13.Geom) →+* Polynomial K1_13.Geom :=
    Polynomial.evalRingHom (Polynomial.C c)
  unfold line5 K1_13.atJet
  change ev (MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 5 => Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) P) =
    MvPolynomial.eval₂ (RingHom.id _) (K1_13.jet (S + c • U)) P
  rw [MvPolynomial.hom_eval₂]
  have hC : ev.comp Polynomial.C = RingHom.id (Polynomial K1_13.Geom) :=
    RingHom.ext fun p => Polynomial.eval_C
  rw [hC]
  congr 1
  funext i
  simp only [ev, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, K1_13.jet, map_add, map_smul]
  rw [Polynomial.smul_eq_C_mul, mul_comm]

private theorem swapped_coeff5 (Q : Polynomial (Polynomial K1_13.Geom)) (i j : ℕ) :
    ((Bivariate.swap Q).coeff i).coeff j = (Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial n P =>
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [Polynomial.coeff_monomial, hi, hj]

private theorem eval_swap5 (Q : Polynomial (Polynomial K1_13.Geom)) (c : K1_13.Geom) :
    (Bivariate.swap Q).map (Polynomial.evalRingHom c) = Q.eval (Polynomial.C c) := by
  simpa [Polynomial.aeval_def] using (Bivariate.aeval_eq_map_swap c Q).symm

private theorem coeff_contact5 (Q : Polynomial (Polynomial K1_13.Geom)) (x : K1_13.Geom) (r : ℕ)
    (h : ∀ c : K1_13.Geom, (Polynomial.X - Polynomial.C x) ^ r ∣ Q.eval (Polynomial.C c)) (j : ℕ) :
    (Polynomial.X - Polynomial.C x) ^ r ∣ Q.coeff j := by
  let f : Polynomial K1_13.Geom →+* Polynomial K1_13.Geom := (Polynomial.taylorAlgHom x).toRingHom
  let A := Q.map f
  have heval (c : K1_13.Geom) : A.eval (Polynomial.C c) = Polynomial.taylor x (Q.eval (Polynomial.C c)) := by
    change (Q.map f).eval (Polynomial.C c) = f (Q.eval (Polynomial.C c))
    have hC : f (Polynomial.C c) = Polynomial.C c := Polynomial.taylor_C _ _
    rw [← hC, Polynomial.eval_map, Polynomial.eval₂_at_apply, hC]
  have hzero (i : ℕ) (hi : i < r) : (Bivariate.swap A).coeff i = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hz (c : K1_13.Geom) : ((Bivariate.swap A).coeff i).eval c = 0 := by
      change Polynomial.evalRingHom c ((Bivariate.swap A).coeff i) = 0
      rw [← Polynomial.coeff_map, eval_swap5, heval]
      exact Polynomial.X_pow_dvd_iff.mp
        ((Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mpr (h c)) i hi
    simpa [Polynomial.IsRoot, hz] using (Set.infinite_univ : (Set.univ : Set K1_13.Geom).Infinite)
  apply (Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd _ _ _).mp
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  change (f (Q.coeff j)).coeff i = 0
  rw [← Polynomial.coeff_map, ← swapped_coeff5, hzero i hi, Polynomial.coeff_zero]

private theorem line_contacts_zero5 (Q : Polynomial (Polynomial K1_13.Geom)) (A : Finset K1.I)
    (x : K1.I → K1_13.Geom) (hx : Function.Injective x) (r : ℕ)
    (h : ∀ i ∈ A, ∀ c : K1_13.Geom, (Polynomial.X - Polynomial.C (x i)) ^ r ∣ Q.eval (Polynomial.C c))
    (j : ℕ) (hdeg : (Q.coeff j).natDegree < r * A.card) : Q.coeff j = 0 :=
  K1_11.eq_zero_of_many_contacts A x hx r (Q.coeff j)
    (fun i hi => coeff_contact5 Q (x i) r (h i hi) j) hdeg

private theorem exists_direction5 (L : Polynomial K1_13.Geom) (x : K1_13.Geom) (hx : L.eval x ≠ 0)
    (v : Fin 5 → K1_13.Geom) :
    ∃ V : Polynomial K1_13.Geom, V.natDegree ≤ 4 ∧ ∀ i : Fin 5, (K1_13.jet (L * V) i).eval x = v i := by
  classical
  let B := (Polynomial.X - Polynomial.C x) ^ 5
  have hB : B.Monic := (Polynomial.monic_X_sub_C x).pow _
  have hdeg : B.natDegree = 5 := by simp [B, Polynomial.natDegree_pow]
  have hcop : IsCoprime L B := by
    apply (Polynomial.irreducible_X_sub_C x).coprime_pow_of_not_dvd
    simpa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] using hx
  obtain ⟨a, b, hab⟩ := hcop
  let F := Polynomial.taylor (-x) (Polynomial.ofFn 5 v)
  let V := (a * F) %ₘ B
  have hdiv : B ∣ L * V - F := by
    refine ⟨-(b * F + L * ((a * F) /ₘ B)), ?_⟩
    dsimp only [V]
    rw [Polynomial.modByMonic_eq_sub_mul_div]
    linear_combination F * hab
  have hjet := (Polynomial.X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero (L * V - F) x 5).mp hdiv
  refine ⟨V, ?_, fun i => ?_⟩
  · have hne : B ≠ 1 := by
      intro h; rw [h, Polynomial.natDegree_one] at hdeg; omega
    have hsmall := Polynomial.natDegree_modByMonic_lt (a * F) hB hne
    rw [hdeg] at hsmall
    exact Nat.le_of_lt_succ hsmall
  · have h := hjet i.val i.isLt
    rw [map_sub, Polynomial.eval_sub, sub_eq_zero] at h
    change (Polynomial.hasseDeriv i.val (L * V)).eval x = v i
    rw [h, ← Polynomial.taylor_coeff, show F = Polynomial.taylor (-x) (Polynomial.ofFn 5 v) from rfl,
      Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero,
      Polynomial.ofFn_coeff_eq_val_of_lt v i.isLt]

private theorem coeff_line_through_zero5 (P : Symbol5) (v : Fin 5 → K1_13.Geom) (j : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) P).coeff j =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P) := by
  classical
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply]
  change _ = MvPolynomial.eval₂Hom (RingHom.id _) v _
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval₂Hom_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    ← map_pow (Polynomial.C (R := K1_13.Geom)),
    ← map_prod (Polynomial.C (R := K1_13.Geom)),
    ← map_mul (Polynomial.C (R := K1_13.Geom)), ← mul_assoc, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow, RingHom.id_apply, Finsupp.degree_apply]
  split_ifs <;> simp_all

private theorem line_at_abscissa5 (P : Row5) (S U : Polynomial K1_13.Geom) (x : K1_13.Geom) :
    (line5 P S U).map (Polynomial.evalRingHom x) =
      MvPolynomial.eval₂ Polynomial.C (fun i : Fin 5 => Polynomial.C ((K1_13.jet U i).eval x) *
        Polynomial.X) (symbolAt5 x (K1_13.shiftJet P S)) := by
  let f := Polynomial.evalRingHom x
  let g (i : Fin 5) : Polynomial K1_13.Geom := Polynomial.C (f (K1_13.jet U i)) * Polynomial.X
  change (Polynomial.mapRingHom f) (MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 5 => Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) P) =
    MvPolynomial.eval₂Hom Polynomial.C g
      (MvPolynomial.map f (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) P))
  rw [MvPolynomial.hom_eval₂, MvPolynomial.eval₂Hom_map_hom]
  change _ = MvPolynomial.eval₂Hom (Polynomial.C.comp f) g
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) P)
  rw [MvPolynomial.map_eval₂Hom]
  have hl : (Polynomial.mapRingHom f).comp Polynomial.C = Polynomial.C.comp f :=
    RingHom.ext fun p => by simp
  have hr : (MvPolynomial.eval₂Hom (Polynomial.C.comp f) g).comp MvPolynomial.C =
      Polynomial.C.comp f := RingHom.ext fun p => by simp
  rw [hl, hr]
  congr 1
  funext i
  simp [g, add_comm]

private theorem order_of_locator_lines5 (P : Row5) (S L : Polynomial K1_13.Geom) (hL : L ≠ 0) (d : ℕ)
    (h : ∀ V : Polynomial K1_13.Geom, V.natDegree ≤ 4 → ∀ j < d, (line5 P S (L * V)).coeff j = 0) :
    K1_13.OrderAt P S d := by
  intro m hm
  change d ≤ m.degree
  by_contra! hlt
  have hz (x : K1_13.Geom) (hx : L.eval x ≠ 0) : ((K1_13.shiftJet P S).coeff m).eval x = 0 := by
    let A := symbolAt5 x (K1_13.shiftJet P S)
    let Q := MvPolynomial.homogeneousComponent m.degree A
    have hQ : Q = 0 := by
      apply (MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
      intro v
      obtain ⟨V, hV, hv⟩ := exists_direction5 L x hx v
      have heval := congrArg (Polynomial.evalRingHom x) (h V hV m.degree hlt)
      rw [map_zero, ← Polynomial.coeff_map, line_at_abscissa5] at heval
      let along (u : Fin 5 → K1_13.Geom) :=
        (MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (u i) * Polynomial.X) A).coeff m.degree
      have hdir := congrArg along (funext hv)
      have hvanish : along v = 0 := hdir.symm.trans heval
      simpa only [along, coeff_line_through_zero5] using hvanish
    have hcoeff := congrArg (fun F : Symbol5 => F.coeff m) hQ
    simpa [Q, MvPolynomial.coeff_homogeneousComponent, A, symbolAt5, MvPolynomial.coeff_map]
      using hcoeff
  have hzero : (K1_13.shiftJet P S).coeff m = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Polynomial.finite_setOfPred_isRoot hL).infinite_compl.mono ?_
    intro x hx
    exact hz x hx
  exact MvPolynomial.mem_support_iff.mp hm hzero

private theorem coeff_natDegree_mul_le {W d₁ d₂ : ℕ} {p q : Polynomial (Polynomial K1_13.Geom)}
    (hp : ∀ j, (p.coeff j).natDegree ≤ d₁ + j * W)
    (hq : ∀ j, (q.coeff j).natDegree ≤ d₂ + j * W) :
    ∀ j, ((p * q).coeff j).natDegree ≤ (d₁ + d₂) + j * W := by
  intro j
  rw [Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab hab => ?_)
  rw [Finset.mem_antidiagonal] at hab
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := hp ab.1
  have h2 := hq ab.2
  have hsum : ab.1 * W + ab.2 * W = j * W := by rw [← Nat.add_mul, hab]
  omega

private theorem coeff_natDegree_linear_pow_le {W d : ℕ} {a b : Polynomial K1_13.Geom}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d + W) (k : ℕ) :
    ∀ j, (((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff j).natDegree ≤ k * d + j * W := by
  induction k with
  | zero =>
    intro j
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ]
    have hstep : ∀ j, ((Polynomial.C a + Polynomial.C b * Polynomial.X).coeff j).natDegree ≤ d + j * W := by
      intro j
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      cases j with
      | zero => simp [ha]
      | succ j =>
        cases j with
        | zero => simp [hb]
        | succ j => simp
    intro j
    have h := coeff_natDegree_mul_le ih hstep j
    calc
      _ ≤ (k * d + d) + j * W := h
      _ = (k + 1) * d + j * W := by ring

private theorem line_degree5 (P : Row5) (S U : Polynomial K1_13.Geom) (T : ℕ)
    (hw : TrueWeightLE5 133415 P T) (hS : S.natDegree ≤ 133415) (hU : U.natDegree ≤ 179643 + 4) (j : ℕ) :
    ((line5 P S U).coeff j).natDegree ≤ T + layerWidth4 * j := by
  classical
  rw [line5, MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  have hprod : ∀ (s : Finset (Fin 5)) (j : ℕ),
      ((∏ i ∈ s, (Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) ^ m i).coeff j).natDegree ≤
        (∑ i ∈ s, m i * (133415 - i.val)) + j * layerWidth4 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro j; simp [Polynomial.coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro j
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hSa : (K1_13.jet S a).natDegree ≤ 133415 - a.val :=
        (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
      have hUa : (K1_13.jet U a).natDegree ≤ (133415 - a.val) + layerWidth4 := by
        have h1 : (K1_13.jet U a).natDegree ≤ (179643 + 4) - a.val :=
          (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
        have ha4 : a.val < 5 := a.isLt
        dsimp only [layerWidth4]
        omega
      exact coeff_natDegree_mul_le (coeff_natDegree_linear_pow_le hSa hUa (m a)) ih j
  have h1 := hprod Finset.univ j
  have hprod_eq : ∏ i ∈ m.support,
      (Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) ^ m i =
      ∏ i : Fin 5,
        (Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) ^ m i :=
    Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi => by
      simp [Finsupp.notMem_support_iff.mp hi]
  have h2 : (Polynomial.C (P.coeff m) *
      ∏ i : Fin 5, (Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) ^ m i).coeff j =
      P.coeff m * (∏ i : Fin 5, (Polynomial.C (K1_13.jet S i) + Polynomial.C (K1_13.jet U i) * Polynomial.X) ^ m i).coeff j :=
    Polynomial.coeff_C_mul _
  dsimp only [Function.comp_apply]
  rw [hprod_eq, h2]
  refine Polynomial.natDegree_mul_le.trans ?_
  have hw' := hw m hm
  have hsum_eq : ∑ i : Fin 5, m i * (133415 - i.val) = m.sum (fun i a => (133415 - i.val) * a) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hsum_eq] at h1
  have hcomm : j * layerWidth4 = layerWidth4 * j := Nat.mul_comm _ _
  omega

private def Contact4 (w : K1.I → K1.K) (P : Row5) : Prop :=
  ∀ (i : K1.I) (S : Polynomial K1_13.Geom),
    S.eval (K1_13.embed (K1.node i)) = K1_13.embed (w i) →
    (Polynomial.X - Polynomial.C (K1_13.embed (K1.node i))) ^ 1000 ∣ K1_13.atJet P S

private theorem order_of_contact4 (w : K1.I → K1.K) (P : Row5) {T : ℕ} (hT : T ≤ primaryCutoff4)
    (hw : TrueWeightLE5 133415 P T) (hc : Contact4 w P) {S : Polynomial K1_13.Geom}
    (hS : S.natDegree ≤ 133415) {H : Finset K1.I} (hH : 179643 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (K1_13.embed (K1.node i)) = K1_13.embed (w i)) :
    K1_13.OrderAt P S (requiredOrder4 T) := by
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : K1.I) := K1_13.embed (K1.node i)
  apply order_of_locator_lines5 P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ 179643 + 4 :=
    Polynomial.natDegree_mul_le.trans
      (by rw [locator_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line5 P S U
  have hcontact (i : K1.I) (hi : i ∈ A) (c : K1_13.Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ 1000 ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = line5 P S U from rfl, eval_line5]
    apply hc
    have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective K1_13.embed).comp K1.node.injective
  have hj' : j ≤ (primaryCutoff4 - T) / layerWidth4 := by
    dsimp only [requiredOrder4] at hj
    omega
  have hq := Nat.div_mul_le_self (primaryCutoff4 - T) layerWidth4
  rw [Nat.mul_comm _ layerWidth4] at hq
  have hjle : T + layerWidth4 * j ≤ primaryCutoff4 := by
    calc
      T + layerWidth4 * j ≤ T + layerWidth4 * ((primaryCutoff4 - T) / layerWidth4) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth4 hj') T
      _ ≤ T + (primaryCutoff4 - T) := Nat.add_le_add_left hq T
      _ = primaryCutoff4 := Nat.add_sub_of_le hT
  have hb := (line_degree5 P S U T hw hS hU j).trans hjle
  have hdegree : (Q.coeff j).natDegree < 1000 * A.card := by
    rw [hA]
    exact hb.trans_lt (by decide)
  exact line_contacts_zero5 Q A x hx 1000 hcontact j hdegree

/-! ### Part 3: Cutoff Vanishing (`T ≤ 133453999 ⇒ P = 0` when `Γ.Nonempty`) -/

private def jetWeight4 (m : JetExp5) : ℕ :=
  m.sum (fun i a => (133415 - i.val) * a)

private theorem shiftJet_preserves_weight5 (P : Row5) (S : Polynomial K1_13.Geom) (T J : ℕ)
    (hw : TrueWeightLE5 133415 P T) (hJ : K1_13.indexDegree P ≤ J) (hS : S.natDegree ≤ 133415) :
    TrueWeightLE5 133415 (K1_13.shiftJet P S) T ∧ K1_13.indexDegree (K1_13.shiftJet P S) ≤ J := by
  classical
  let Ok (t j : ℕ) (Q : Row5) : Prop :=
    ∀ m ∈ Q.support, (Q.coeff m).natDegree + jetWeight4 m ≤ t ∧ m.sum (fun i a => i.val * a) ≤ j
  have hOk_zero (t j : ℕ) : Ok t j 0 := by intro m hm; simp at hm
  have hOk_add {t j : ℕ} {A B : Row5} (hA : Ok t j A) (hB : Ok t j B) : Ok t j (A + B) := by
    intro m hm
    have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
    have hidx : m.sum (fun i a => i.val * a) ≤ j := by
      rcases hor with h | h; exact (hA m h).2; exact (hB m h).2
    have hdeg (R : Row5) (hR : Ok t j R) : (R.coeff m).natDegree + jetWeight4 m ≤ t := by
      by_cases h : m ∈ R.support
      · exact (hR m h).1
      · have hz : R.coeff m = 0 := by
          by_contra hnz; exact h (MvPolynomial.mem_support_iff.mpr hnz)
        rw [hz, Polynomial.natDegree_zero, zero_add]
        rcases hor with ha | hb
        · have := (hA m ha).1; omega
        · have := (hB m hb).1; omega
    have hsum : ((A + B).coeff m).natDegree ≤ max (A.coeff m).natDegree (B.coeff m).natDegree := by
      change (A.coeff m + B.coeff m).natDegree ≤ _; exact Polynomial.natDegree_add_le _ _
    have h1 := hdeg A hA
    have h2 := hdeg B hB
    exact ⟨by omega, hidx⟩
  have hOk_sum {ι : Type} (s : Finset ι) (f : ι → Row5) {t j : ℕ}
      (hf : ∀ a ∈ s, Ok t j (f a)) : Ok t j (∑ a ∈ s, f a) := by
    induction s using Finset.induction_on with
    | empty => simpa using hOk_zero t j
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hOk_add (hf a (Finset.mem_insert_self a s))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hOk_mul {t₁ t₂ j₁ j₂ : ℕ} {A B : Row5} (hA : Ok t₁ j₁ A) (hB : Ok t₂ j₂ B) :
      Ok (t₁ + t₂) (j₁ + j₂) (A * B) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    have hex : ∃ ab ∈ Finset.antidiagonal m, A.coeff ab.1 * B.coeff ab.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finset.sum_eq_zero h)
    obtain ⟨⟨a, b⟩, hab, hnz⟩ := hex
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ∈ A.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hb : b ∈ B.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    have hidx_eq : m.sum (fun i c => i.val * c) =
        a.sum (fun i c => i.val * c) + b.sum (fun i c => i.val * c) := by
      rw [← hab, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    have hwt_eq : jetWeight4 m = jetWeight4 a + jetWeight4 b := by
      unfold jetWeight4
      rw [← hab, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
    have hcoeff_deg : ((A * B).coeff m).natDegree + jetWeight4 m ≤ t₁ + t₂ := by
      rw [MvPolynomial.coeff_mul]
      have hsup : (∑ ab ∈ Finset.antidiagonal m, A.coeff ab.1 * B.coeff ab.2).natDegree ≤
          (Finset.antidiagonal m).sup (fun ab => (A.coeff ab.1 * B.coeff ab.2).natDegree) :=
        Polynomial.natDegree_sum_le _ _
      have hle : ∀ ab ∈ Finset.antidiagonal m,
          (A.coeff ab.1 * B.coeff ab.2).natDegree + jetWeight4 m ≤ t₁ + t₂ := by
        intro ab hab'
        by_cases h0 : A.coeff ab.1 * B.coeff ab.2 = 0
        · rw [h0, Polynomial.natDegree_zero, zero_add, hwt_eq]
          have h1 := (hA a ha).1; have h2 := (hB b hb).1; omega
        · have ha' : ab.1 ∈ A.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0)
          have hb' : ab.2 ∈ B.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h0)
          have hwe : jetWeight4 m = jetWeight4 ab.1 + jetWeight4 ab.2 := by
            unfold jetWeight4
            rw [← Finset.mem_antidiagonal.mp hab',
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
          have hmdeg := Polynomial.natDegree_mul_le (p := A.coeff ab.1) (q := B.coeff ab.2)
          have h1 := (hA ab.1 ha').1; have h2 := (hB ab.2 hb').1
          omega
      by_cases hne : (Finset.antidiagonal m).Nonempty
      · have hsup_le : (Finset.antidiagonal m).sup
            (fun ab => (A.coeff ab.1 * B.coeff ab.2).natDegree) + jetWeight4 m ≤ t₁ + t₂ := by
          obtain ⟨ab₀, hab₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne
            (fun ab => (A.coeff ab.1 * B.coeff ab.2).natDegree)
          rw [hmax]
          exact hle ab₀ hab₀
        omega
      · exact (hne ⟨(a, b), Finset.mem_antidiagonal.mpr hab⟩).elim
    exact ⟨hcoeff_deg, by have := (hA a ha).2; have := (hB b hb).2; omega⟩
  have hOk_pow {t j : ℕ} {A : Row5} (hA : Ok t j A) (k : ℕ) : Ok (k * t) (k * j) (A ^ k) := by
    induction k with
    | zero =>
      intro m hm
      rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h0
      · subst h0; simp [jetWeight4]
      · exact (hm rfl).elim
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact hOk_mul ih hA
  have hOk_var (i : Fin 5) : Ok (133415 - i.val) i.val (MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) := by
    apply hOk_add
    · intro m hm
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
      subst hm
      simp [jetWeight4]
    · intro m hm
      have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hm)
      subst h0
      simp only [MvPolynomial.coeff_C, ↓reduceIte, jetWeight4, Finsupp.sum_zero_index, add_zero,
        Nat.zero_le, and_true]
      exact (Polynomial.natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS i.val)
  have hOk_shift : Ok T J (K1_13.shiftJet P S) := by
    rw [K1_13.shiftJet, MvPolynomial.eval₂_eq]
    refine hOk_sum P.support _ fun m hm => ?_
    have hprod : ∀ s : Finset (Fin 5),
        Ok (∑ i ∈ s, m i * (133415 - i.val)) (∑ i ∈ s, m i * i.val)
          (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) ^ m i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro u hu
        rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hu
        split_ifs at hu with h0
        · subst h0; simp [jetWeight4]
        · exact (hu rfl).elim
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
        exact hOk_mul (hOk_pow (hOk_var a) (m a)) ih
    have hC : Ok (P.coeff m).natDegree 0 (MvPolynomial.C (P.coeff m)) := by
      intro u hu
      have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hu)
      subst h0; simp [jetWeight4]
    have hterm := hOk_mul hC (hprod Finset.univ)
    have hprod_eq : ∏ i ∈ m.support, (MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) ^ m i =
        ∏ i : Fin 5, (MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) ^ m i :=
      Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hprod_eq]
    have hwt_m : ∑ i : Fin 5, m i * (133415 - i.val) = m.sum (fun i a => (133415 - i.val) * a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hidx_m : ∑ i : Fin 5, m i * i.val = m.sum (fun i a => i.val * a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw_m := hw m hm
    have hJ_m : m.sum (fun i a => i.val * a) ≤ J := (Finset.le_sup hm).trans hJ
    intro u hu
    obtain ⟨h1, h2⟩ := hterm u hu
    exact ⟨by omega, by omega⟩
  refine ⟨fun m hm => (hOk_shift m hm).1, ?_⟩
  rw [K1_13.indexDegree, Finset.sup_le_iff]
  intro m hm
  exact (hOk_shift m hm).2

private theorem shiftJet_eq_zero_iff (P : Row5) (S : Polynomial K1_13.Geom) :
    K1_13.shiftJet P S = 0 ↔ P = 0 := by
  constructor
  · intro h
    have hinv : K1_13.shiftJet (K1_13.shiftJet P S) (-S) = P := by
      simp only [K1_13.shiftJet]
      change MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet (-S) i))
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) P) = P
      rw [MvPolynomial.map_eval₂Hom]
      have hC : (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin 5 => MvPolynomial.X i + MvPolynomial.C (K1_13.jet (-S) i))).comp MvPolynomial.C =
          MvPolynomial.C := RingHom.ext fun p => by simp
      rw [hC]
      have hX : (fun i : Fin 5 => MvPolynomial.eval₂Hom MvPolynomial.C
          (fun j : Fin 5 => MvPolynomial.X j + MvPolynomial.C (K1_13.jet (-S) j))
          (MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))) = MvPolynomial.X := by
        funext i
        simp [K1_13.jet, map_neg]
      rw [hX]
      change MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X P = P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [← hinv, h]
    simp [K1_13.shiftJet]
  · intro h; subst h; simp [K1_13.shiftJet]

private theorem eq_zero_of_high_order5 (P : Row5) (S : Polynomial K1_13.Geom) {T : ℕ}
    (hT : T ≤ 133453999) (hw : TrueWeightLE5 133415 P T) (hJ : K1_13.indexDegree P ≤ 720)
    (hS : S.natDegree ≤ 133415) (hord : K1_13.OrderAt P S 1001) : P = 0 := by
  rw [← shiftJet_eq_zero_iff P S]
  obtain ⟨hw', hJ'⟩ := shiftJet_preserves_weight5 P S T 720 hw hJ hS
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have hdeg : 1001 ≤ m.degree := hord m hm
  have hwt := hw' m hm
  have hidx : m.sum (fun i a => i.val * a) ≤ 720 := (Finset.le_sup hm).trans hJ'
  have hrel : m.sum (fun i a => (133415 - i.val) * a) + m.sum (fun i a => i.val * a) =
      133415 * m.degree := by
    rw [Finsupp.degree_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => by simp), ← Finset.sum_add_distrib, Finset.mul_sum]
    have hsup : ∑ i ∈ m.support, 133415 * m i = ∑ i : Fin 5, 133415 * m i :=
      Finset.sum_subset (Finset.subset_univ m.support) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hsup]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val ≤ 133415 := by have := i.isLt; omega
    calc
      (133415 - i.val) * m i + i.val * m i = ((133415 - i.val) + i.val) * m i := (Nat.add_mul _ _ _).symm
      _ = 133415 * m i := by rw [Nat.sub_add_cancel hi]
  omega

/-! ### Part 4: `BankRow4`, `symbol_families4`, and `independent_fraction5` -/

private def BankRow4 (w : K1.I → K1.K) (T : ℕ) (P : Row5) : Prop :=
  (∀ m ∈ P.support, m ∈ Box5Support 1350 720 180) ∧ TrueWeightLE5 133415 P T ∧ Contact4 w P

private theorem bankRow4_iff {w : K1.I → K1.K} {T : ℕ} {P : Row5} :
    BankRow4 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 1350 ∧
        m.sum (fun i a => i.val * a) ≤ 720 ∧ m 4 ≤ 180 ∧
        (P.coeff m).natDegree + jetWeight4 m ≤ T) ∧
      Contact4 w P := by
  simp only [BankRow4, Box5Support, Set.mem_ofPred_eq, TrueWeightLE5, jetWeight4]
  constructor
  · rintro ⟨hB, hT, hc⟩
    exact ⟨fun m hm => ⟨(hB m hm).1, (hB m hm).2.1, (hB m hm).2.2, hT m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨fun m hm => ⟨(h m hm).1, (h m hm).2.1, (h m hm).2.2.1⟩, fun m hm => (h m hm).2.2.2, hc⟩

private def jetEval5 (S : Polynomial K1_13.Geom) : Row5 →ₗ[K1_13.Geom] Polynomial K1_13.Geom :=
  (MvPolynomial.aeval (K1_13.jet S)).toLinearMap.restrictScalars K1_13.Geom

private theorem jetEval5_apply (S : Polynomial K1_13.Geom) (P : Row5) :
    jetEval5 S P = K1_13.atJet P S := by
  rfl

private def bankSub4 (w : K1.I → K1.K) (T : ℕ) : Submodule K1_13.Geom Row5 where
  carrier := {P | BankRow4 w T P}
  zero_mem' := by
    apply bankRow4_iff.mpr
    simp [Contact4, K1_13.atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow4_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow4_iff.mp hQ
    apply bankRow4_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds : m.sum (fun _ a => a) ≤ 1350 ∧ m.sum (fun i a => i.val * a) ≤ 720 ∧
          m 4 ≤ 180 ∧ jetWeight4 m ≤ T := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw⟩ := hP m h; exact ⟨hb, hj, ht, by omega⟩
        · obtain ⟨hb, hj, ht, hw⟩ := hQ m h; exact ⟨hb, hj, ht, by omega⟩
      obtain ⟨hb, hj, ht, hw⟩ := bounds
      refine ⟨hb, hj, ht, ?_⟩
      have hsum : ((P + Q).coeff m).natDegree ≤ max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change (P.coeff m + Q.coeff m).natDegree ≤ _; exact Polynomial.natDegree_add_le _ _
      have hdegree (R : Row5) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight4 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight4 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz; exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, Polynomial.natDegree_zero]; exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval5_apply, map_add, jetEval5_apply, jetEval5_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow4_iff.mp hP
    apply bankRow4_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval5 S (c • P) = c • jetEval5 S P := (jetEval5 S).map_smul c P
      rw [jetEval5_apply, jetEval5_apply] at h
      rw [h, Polynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (hp i S hS) _

private def wideCoeffArray4 (T : ℕ) :
    Row5 →ₗ[K1_13.Geom] (((Fin 5 → Fin 1351) × Fin (T + 1)) → K1_13.Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff K1_13.Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial K1_13.Geom)
        (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row5 →ₗ[Polynomial K1_13.Geom] Polynomial K1_13.Geom).restrictScalars K1_13.Geom)

private instance finiteBank4 (w : K1.I → K1.K) (T : ℕ) : Module.Finite K1_13.Geom (bankSub4 w T) := by
  classical
  let f : bankSub4 w T →ₗ[K1_13.Geom] (((Fin 5 → Fin 1351) × Fin (T + 1)) → K1_13.Geom) :=
    (wideCoeffArray4 T).comp (bankSub4 w T).subtype
  have hzero (Q : bankSub4 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow4 w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    have hmi (i : Fin 5) : m i < 1351 := by
      have h1 : m i ≤ m.sum (fun _ a => a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := (hP.1 m hm).1
      omega
    let u : Fin 5 → Fin 1351 := fun i => ⟨m i, hmi i⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz

private def bankEval4 (w : K1.I → K1.K) (x : K1_13.Geom) (T : ℕ) :
    bankSub4 w T →ₗ[K1_13.Geom] Symbol5 :=
  (symbolLinear5 x).comp (bankSub4 w T).subtype

private theorem mul_cutoff_iff4 (w : K1.I → K1.K) (x : K1_13.Geom)
    (hx : ∀ i : K1.I, x ≠ K1_13.embed (K1.node i)) (T : ℕ) (P : Row5) :
    BankRow4 w (T + 1) (MvPolynomial.C (linearFactor5 x) * P) ↔ BankRow4 w T P := by
  rw [bankRow4_iff, bankRow4_iff, support_linear_mul5]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul,
      Polynomial.natDegree_mul (linearFactor5_ne x) (MvPolynomial.mem_support_iff.mp hm),
      linearFactor5_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw⟩ <;> exact ⟨hb, hj, ht, by omega⟩
  · simp only [Contact4, K1_13.atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro S
    apply forall_congr'
    intro _hS
    have hc : IsCoprime (linearFactor5 (K1_13.embed (K1.node i))) (linearFactor5 x) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor5 (K1_13.embed (K1.node i)) ^ 1000) (linearFactor5 x) :=
      hc.pow_left
    exact hd.dvd_mul_left_iff

private theorem zero_cutoff_kernel4 (w : K1.I → K1.K) (x : K1_13.Geom) :
    LinearMap.ker (bankEval4 w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt5 x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization5 P.val x hP
  have hp : TrueWeightLE5 133415 P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul5]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul (linearFactor5_ne x) hnz,
    linearFactor5_degree] at h
  omega

private theorem symbolLinear5_apply (x : K1_13.Geom) (P : Row5) :
    symbolLinear5 x P = symbolAt5 x P := rfl

private theorem kernel_finrank4 (w : K1.I → K1.K) (x : K1_13.Geom)
    (hx : ∀ i : K1.I, x ≠ K1_13.embed (K1.node i)) (T : ℕ) :
    Module.finrank K1_13.Geom (LinearMap.ker (bankEval4 w x (T + 1))) =
      Module.finrank K1_13.Geom (bankSub4 w T) := by
  have h0 : symbolAt5 x (MvPolynomial.C (linearFactor5 x)) = 0 := by
    simp only [symbolAt5, linearFactor5, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
  let mulR : Row5 →ₗ[K1_13.Geom] Row5 :=
    { toFun := fun P => MvPolynomial.C (linearFactor5 x) * P
      map_add' := fun P Q => mul_add _ _ _
      map_smul' := fun c P => by
        simp only [RingHom.id_apply]
        apply MvPolynomial.ext; intro m
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, Polynomial.smul_eq_C_mul]
        ring }
  have hker (P : bankSub4 w T) :
      (⟨mulR P.val, (mul_cutoff_iff4 w x hx T P.val).mpr P.property⟩ : bankSub4 w (T + 1)) ∈
        LinearMap.ker (bankEval4 w x (T + 1)) := by
    rw [LinearMap.mem_ker]
    dsimp only [bankEval4, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [symbolLinear5_apply]
    dsimp only [mulR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, h0, zero_mul]
  let L : bankSub4 w T →ₗ[K1_13.Geom] LinearMap.ker (bankEval4 w x (T + 1)) :=
    { toFun := fun P => ⟨⟨mulR P.val, (mul_cutoff_iff4 w x hx T P.val).mpr P.property⟩, hker P⟩
      map_add' := fun P Q => Subtype.ext (Subtype.ext (mulR.map_add P.val Q.val))
      map_smul' := fun c P => Subtype.ext (Subtype.ext (mulR.map_smul c P.val)) }
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor5 x) : Row5) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor5_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval4 w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor5 x) * P.val = MvPolynomial.C (linearFactor5 x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt5 x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization5 P.val.val x h
      have hmem : BankRow4 w (T + 1) (MvPolynomial.C (linearFactor5 x) * Q) := by
        rw [hQ]; exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff4 w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm

private abbrev primarySpace1000 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 1000 179643 133415 1350 720 180

private instance instFinitePrimarySpace1000 : Module.Finite K1_13.Geom primarySpace1000 :=
  eulerSpace5_finite 1000 179643 133415 1350 720 180 (by decide)

private def primaryRow1000 (w : K1.I → K1.K) (i : K1.I) :
    primarySpace1000 →ₗ[K1_13.Geom] Local5 :=
  (localConstraintAt 1000 (K1_13.embed (K1.node i)) (K1_13.embed (w i))).domRestrict primarySpace1000

private theorem primary_finrank_ge (w : K1.I → K1.K) :
    sourceRank4 ≤ Module.finrank K1_13.Geom (bankSub4 w primaryCutoff4) := by
  classical
  have hdim : 35463649908165144152 ≤ Module.finrank K1_13.Geom primarySpace1000 := by
    have h1 := finrank_eulerSpace5_ge 1000 179643 133415 1350 720 180 (by decide)
    have h2 := dim_total_ge.trans h1
    dsimp only [primarySpace1000]
    omega
  have hrk (i : K1.I) : Module.finrank K1_13.Geom (LinearMap.range (primaryRow1000 w i)) ≤
      132444875770063 := by
    have h1 := euler_node_rank_le_5 1000 179643 133415 1350 720 180 (by decide) aCut1000
      (K1_13.embed (K1.node i)) (K1_13.embed (w i))
    have h2 : 24 * (Module.finrank K1_13.Geom (LinearMap.range (primaryRow1000 w i)) : ℤ) ≤
        24 * 132444875770063 := h1.trans rk_total_le
    omega
  let piMap : primarySpace1000 →ₗ[K1_13.Geom] (K1.I → Local5) :=
    LinearMap.pi (primaryRow1000 w)
  have hsum_rk : Module.finrank K1_13.Geom (LinearMap.range piMap) ≤
      262144 * 132444875770063 := by
    have hrange : LinearMap.range piMap ≤
        Submodule.pi Set.univ (fun i => LinearMap.range (primaryRow1000 w i)) := by
      rintro v ⟨Q, rfl⟩ i _
      exact ⟨Q, rfl⟩
    let e : (∀ i : K1.I, LinearMap.range (primaryRow1000 w i)) ≃ₗ[K1_13.Geom]
        Submodule.pi Set.univ (fun i => LinearMap.range (primaryRow1000 w i)) :=
      { toFun := fun f => ⟨fun i => (f i).val, fun i _ => (f i).property⟩
        invFun := fun f i => ⟨f.val i, f.property i (Set.mem_univ i)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    haveI : Module.Finite K1_13.Geom
        (Submodule.pi Set.univ (fun i => LinearMap.range (primaryRow1000 w i))) :=
      Module.Finite.equiv e
    have hpi_rank : Module.finrank K1_13.Geom
        (Submodule.pi Set.univ (fun i => LinearMap.range (primaryRow1000 w i))) =
        ∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (primaryRow1000 w i)) := by
      rw [← e.finrank_eq, Module.finrank_pi_fintype]
    calc
      Module.finrank K1_13.Geom (LinearMap.range piMap)
        ≤ Module.finrank K1_13.Geom
            (Submodule.pi Set.univ (fun i => LinearMap.range (primaryRow1000 w i))) :=
          Submodule.finrank_mono hrange
      _ = ∑ i : K1.I, Module.finrank K1_13.Geom (LinearMap.range (primaryRow1000 w i)) := hpi_rank
      _ ≤ ∑ _ : K1.I, (132444875770063 : ℕ) := Finset.sum_le_sum fun i _ => hrk i
      _ = 262144 * 132444875770063 := by simp
  have hker_ge : sourceRank4 ≤ Module.finrank K1_13.Geom (LinearMap.ker piMap) := by
    have hrt := piMap.finrank_range_add_finrank_ker
    have hroom := primary_kernel_room
    omega
  -- Map `LinearMap.ker piMap` injectively into `bankSub4 w primaryCutoff4` via `optionEquivRight`:
  have hmem_bank (Q : LinearMap.ker piMap) :
      BankRow4 w primaryCutoff4 (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val.val) := by
    let P : Row5 := MvPolynomial.optionEquivRight K1_13.Geom (Fin 5) Q.val.val
    have hcf (m : JetExp5) (k : ℕ) :
        Q.val.val.coeff (m.optionElim k) = (P.coeff m).coeff k :=
      (MvPolynomial.optionEquivRight_coeff_coeff Q.val.val m k).symm
    have hbox : (∀ m ∈ P.support, m ∈ Box5Support 1350 720 180) ∧ TrueWeightLE5 133415 P primaryCutoff4 := by
      have hall (m : JetExp5) (hm : m ∈ P.support) :
          m ∈ Box5Support 1350 720 180 ∧
          (P.coeff m).natDegree + m.sum (fun i a => (133415 - i.val) * a) ≤ primaryCutoff4 := by
        have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        let d := (P.coeff m).natDegree
        have hdc : (P.coeff m).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
        let u : SourceExp5 := m.optionElim d
        have hu : u ∈ Q.val.val.support := by
          rw [MvPolynomial.mem_support_iff, hcf]; exact hdc
        have helig := Q.val.property hu
        have hdeg_eq : m.sum (fun _ a => a) = u.weight (jetDegreeWeight (d := 4)) := by
          rw [source_jetDegree5]; simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
        have hidx_eq : m.sum (fun i a => i.val * a) = u.weight (jetDerivativeWeight (d := 4)) := by
          rw [source_jetDerivative5]; simp [u, Finsupp.sum_fintype, Fin.sum_univ_five]
        have h4_eq : m 4 = u (some 4) := by simp [u]
        have hwt_eq : u.weight (differentialWeight (d := 4) 133415) =
            d + m.sum (fun i a => (133415 - i.val) * a) := by
          have hdw : differentialWeight (d := 4) 133415 = fun v => v.elim 1 (fun i => 133415 - i.val) := by
            ext v; cases v <;> simp [differentialWeight]
          rw [hdw]
          simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Option.elim_none, Option.elim_some,
            u, smul_eq_mul, mul_one]
          have hnone : m.optionElim d none = d := by simp
          have hsome (i : Fin 5) : m.optionElim d (some i) = m i := by simp
          simp only [hnone, hsome]
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
          congr 1; apply Finset.sum_congr rfl; intro i _; ring
        have hlt : u.weight (differentialWeight (d := 4) 133415) < 1000 * 179643 := helig.2
        refine ⟨⟨hdeg_eq ▸ helig.1.1, hidx_eq ▸ helig.1.2.1, h4_eq ▸ helig.1.2.2⟩, ?_⟩
        dsimp only [primaryCutoff4]; omega
      exact ⟨fun m hm => (hall m hm).1, fun m hm => (hall m hm).2⟩
    refine ⟨hbox.1, hbox.2, ?_⟩
    intro i S hS
    rw [atJet_unflatten5]
    have hloc : localConstraintAt 1000 (K1_13.embed (K1.node i)) (K1_13.embed (w i)) Q.val.val = 0 := by
      have := congrFun (LinearMap.mem_ker.mp Q.property) i
      exact this
    exact X_sub_C_pow_dvd_differentialSpecialization_of_contact
      Q.val.val S (K1_13.embed (K1.node i)) (K1_13.embed (w i)) hS hloc
  let emb : LinearMap.ker piMap →ₗ[K1_13.Geom] bankSub4 w primaryCutoff4 :=
    LinearMap.codRestrict (bankSub4 w primaryCutoff4)
      ((MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).toLinearMap.comp
        (primarySpace1000.subtype.comp (LinearMap.ker piMap).subtype))
      hmem_bank
  have hemb_inj : Function.Injective emb := by
    intro Q₁ Q₂ h
    have h1 := congrArg (fun x : bankSub4 w primaryCutoff4 => x.val) h
    have h2 := (MvPolynomial.optionEquivRight K1_13.Geom (Fin 5)).injective h1
    exact Subtype.ext (Subtype.ext h2)
  exact hker_ge.trans (LinearMap.finrank_le_finrank_of_injective hemb_inj)

private theorem symbol_families4 (w : K1.I → K1.K) (x : K1_13.Geom)
    (hx : ∀ i : K1.I, x ≠ K1_13.embed (K1.node i)) :
    ∃ r : ℕ → ℕ, sourceRank4 ≤ ∑ T ∈ Finset.range (primaryCutoff4 + 1), r T ∧
      ∀ T ≤ primaryCutoff4, ∃ e : Fin (r T) → Row5,
        (∀ i, BankRow4 w T (e i)) ∧
        LinearIndependent K1_13.Geom (fun i => symbolAt5 x (e i)) := by
  classical
  let r (T : ℕ) := Module.finrank K1_13.Geom (LinearMap.range (bankEval4 w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank K1_13.Geom (bankSub4 w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := K1_13.Geom) (V := bankSub4 w 0) (V₂ := Symbol5) (bankEval4 w x 0)
        rw [zero_cutoff_kernel4, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := K1_13.Geom) (V := bankSub4 w (T + 1)) (V₂ := Symbol5) (bankEval4 w x (T + 1))
        rw [kernel_finrank4 w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    rw [← heq primaryCutoff4]
    exact primary_finrank_ge w
  · let b := Module.finBasis K1_13.Geom (LinearMap.range (bankEval4 w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent K1_13.Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval4 w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt5 x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private theorem primitive_relation5 {ι : Type*} (s : Finset ι) (c : ι → Polynomial K1_13.Geom)
    (e : ι → Row5) (h : ∑ i ∈ s, c i • e i = 0)
    (hne : ∃ i ∈ s, c i ≠ 0) (x : K1_13.Geom) :
    ∃ b : ι → Polynomial K1_13.Geom, (∑ i ∈ s, b i • e i = 0) ∧ ∃ i ∈ s, (b i).eval x ≠ 0 := by
  classical
  let S := s.filter fun i => c i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hc⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => (c i).rootMultiplicity x) hS
  let k := (c i).rootMultiplicity x
  let D : Polynomial K1_13.Geom := (Polynomial.X - Polynomial.C x) ^ k
  have hd : D ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x)
  have hdiv (j : ι) : D ∣ c j ∨ j ∉ s := by
    by_cases hzero : c j = 0
    · exact Or.inl (hzero.symm ▸ dvd_zero D)
    · by_cases hs : j ∈ s
      · exact Or.inl ((pow_dvd_pow _ (hmin j (Finset.mem_filter.mpr ⟨hs, hzero⟩))).trans
          (Polynomial.pow_rootMultiplicity_dvd _ _))
      · exact Or.inr hs
  have hclear (j : ι) : ∃ b : Polynomial K1_13.Geom, j ∈ s → c j = D * b := by
    rcases hdiv j with ⟨b, hb⟩ | hno
    · exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun hyes => (hno hyes).elim⟩
  choose b hb using hclear
  have hii := Finset.mem_filter.mp hi
  have hsum : D • (∑ j ∈ s, b j • e j) = 0 := by
    rw [Finset.smul_sum]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans h
    rw [smul_smul, ← hb j hj]
  have hz : ∑ j ∈ s, b j • e j = 0 := (smul_eq_zero.mp hsum).resolve_left hd
  refine ⟨b, hz, i, hii.1, ?_⟩
  intro he
  obtain ⟨P, hP⟩ := Polynomial.dvd_iff_isRoot.mpr he
  have hnot : ¬ (Polynomial.X - Polynomial.C x) ^ (k + 1) ∣ c i :=
    Polynomial.pow_rootMultiplicity_not_dvd hii.2 x
  apply hnot
  refine ⟨P, ?_⟩
  calc
    c i = D * b i := hb i hii.1
    _ = _ := by rw [hP]; dsimp only [D]; rw [pow_succ, mul_assoc]

private theorem independent_fraction5 {ι : Type*} (x : K1_13.Geom) (e : ι → Row5)
    (he : LinearIndependent K1_13.Geom (fun i => symbolAt5 x (e i))) :
    LinearIndependent K1_13_6.GenericField (fun i => toGenericField5 (e i)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a ha i hi
  let R := Polynomial K1_13.Geom
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s a
  have hd0 : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hc (j : ι) : ∃ c : R, j ∈ s →
      polyToGeneric c = polyToGeneric d * a j := by
    by_cases hm : j ∈ s
    · obtain ⟨c, hc⟩ := hd j hm
      exact ⟨c, fun _ => hc.trans (Algebra.smul_def _ _)⟩
    · exact ⟨0, fun hj => (hm hj).elim⟩
  choose c hc using hc
  have hcleared : ∑ j ∈ s, c j • e j = 0 := by
    apply toGenericField5_injective
    simp only [map_sum, map_zero]
    calc
      ∑ j ∈ s, toGenericField5 (c j • e j)
        = ∑ j ∈ s, (polyToGeneric d * a j) • toGenericField5 (e j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have heq := hc j hj
          simp only [toGenericField5, ← MvPolynomial.C_mul', map_mul, MvPolynomial.map_C, heq]
      _ = polyToGeneric d • ∑ j ∈ s, a j • toGenericField5 (e j) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [smul_smul]
      _ = 0 := by rw [ha, smul_zero]
  by_contra ha0
  have hc0 : c i ≠ 0 := by
    intro hz
    have heC := hc i hi
    rw [hz, map_zero] at heC
    have hNZ : polyToGeneric d ≠ 0 := fun hz' =>
      hd0 (polyToGeneric_injective (hz'.trans (map_zero _).symm))
    exact (mul_ne_zero hNZ ha0) heC.symm
  obtain ⟨b, hb, j, hj, hjx⟩ := primitive_relation5 s c e hcleared ⟨i, hi, hc0⟩ x
  have hx : ∑ k ∈ s, (b k).eval x • symbolAt5 x (e k) = 0 := by
    have hs := congrArg (symbolAt5 x) hb
    simp only [map_sum, map_zero, ← MvPolynomial.C_mul', map_mul, symbolAt5,
      MvPolynomial.map_C, Polynomial.coe_evalRingHom] at hs
    simpa only [symbolAt5, MvPolynomial.C_mul'] using hs
  exact hjx (linearIndependent_iff'.mp he s (fun k => (b k).eval x) hx j hj)

private theorem sum_by_layer_cutoff (W E K : ℕ) (hE : 0 < E) (cost : ℕ → ℕ)
    (hhi : ∀ T ≤ W, K ≤ (W - T) / E → cost ((W - T) / E) = 0) :
    (∑ T ∈ Finset.range (W + 1), cost ((W - T) / E)) ≤
      E * ∑ k ∈ Finset.range K, cost k := by
  classical
  let S := (Finset.range (W + 1)).filter (fun T => (W - T) / E < K)
  let R := Finset.range K
  let U := Finset.range E
  let pair (T : ℕ) : ℕ × ℕ := ((W - T) / E, (W - T) % E)
  have hfilter : ∑ T ∈ Finset.range (W + 1), cost ((W - T) / E) =
      ∑ T ∈ S, cost ((W - T) / E) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (W + 1)) (fun T => (W - T) / E < K)]
    have hz : ∑ T ∈ (Finset.range (W + 1)).filter (fun T => ¬ (W - T) / E < K),
        cost ((W - T) / E) = 0 := by
      apply Finset.sum_eq_zero
      intro T hT
      rw [Finset.mem_filter, Finset.mem_range] at hT
      exact hhi T (Nat.le_of_lt_succ hT.1) (Nat.le_of_not_lt hT.2)
    rw [hz, add_zero]
  have hmem : ∀ T ∈ S, pair T ∈ R ×ˢ U := by
    intro T hT
    rw [Finset.mem_filter] at hT
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hT.2, Finset.mem_range.mpr (Nat.mod_lt _ hE)⟩
  have hinj : Set.InjOn pair (↑S : Set ℕ) := by
    intro T hT V hV h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hT hV
    have he : W - T = W - V := by
      have ht := Nat.mod_add_div (W - T) E
      have hv := Nat.mod_add_div (W - V) E
      have hfst : (W - T) / E = (W - V) / E := congrArg Prod.fst h
      have hsnd : (W - T) % E = (W - V) % E := congrArg Prod.snd h
      rw [hsnd, hfst, hv] at ht
      exact ht.symm
    omega
  rw [hfilter]
  calc
    ∑ T ∈ S, cost ((W - T) / E)
      ≤ ∑ p ∈ R ×ˢ U, cost p.1 := by
        refine Finset.sum_le_sum_of_injOn pair hinj ?_ (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
        intro p hp
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hp
        exact hmem T hT
    _ = E * ∑ k ∈ R, cost k := by
        rw [Finset.sum_product, Finset.mul_sum]
        simp [U]

/-! ### Part 5: Frozen Master Export `bank4_layer_sum` -/

/-- Frozen Module Group 1 export: `m_p = 1000` (`B_p = 1350, J_p = 720, T₄ = 180`) 0-pivot primary bank layer sum. -/
theorem bank4_layer_sum {w Γ s} (hm : Messages6978 w Γ s) :
    bank4LayerNeed ≤ ∑ l ∈ Finset.range 1000,
      Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) := by
  classical
  by_cases hemp : Γ = ∅
  · subst hemp
    have hall (l : ℕ) : bank4ContactSpace ∅ s (l + 1) = bank4AmbientSpace := by
      ext Q
      simp [mem_bank4ContactSpace_iff, bank4AmbientSpace, MvPolynomial.mem_restrictSupport_iff,
        Set.subset_def, MvPolynomial.mem_support_iff]
    have hfr (l : ℕ) :
        Module.finrank K1_13_6.GenericField (bank4ContactSpace ∅ s (l + 1)) = bank4SymCount := by
      rw [hall l, finrank_bank4AmbientSpace]
    have hsum : ∑ l ∈ Finset.range 1000,
        Module.finrank K1_13_6.GenericField (bank4ContactSpace ∅ s (l + 1)) = 1000 * bank4SymCount := by
      simp only [hfr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum]
    decide
  · obtain ⟨γ₀, hγ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨x, hx⟩ := exists_fresh5
    obtain ⟨r, hr, hbank⟩ := symbol_families4 w x hx
    let cost (l : ℕ) : ℕ :=
      if l < 1000 then
        Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1))
      else 0
    have hcost (T : ℕ) (hT : T ≤ primaryCutoff4) : r T ≤ cost ((primaryCutoff4 - T) / layerWidth4) := by
      obtain ⟨e, he, hli⟩ := hbank T hT
      by_cases hlt : (primaryCutoff4 - T) / layerWidth4 < 1000
      · dsimp only [cost]
        rw [if_pos hlt]
        let V := bank4ContactSpace Γ s ((primaryCutoff4 - T) / layerWidth4 + 1)
        have hfin_amb : Module.Finite K1_13_6.GenericField bank4AmbientSpace := by
          have hset : Box5Support 1350 720 180 =
              (box5SymFinset 1350 720 180 : Set JetExp5) := by
            ext u
            simp only [Box5Support, Set.mem_ofPred_eq, Finset.mem_coe, mem_box5SymFinset]
            have h1 : u.sum (fun _ a => a) = u.weight gradeWeight5 := by
              rw [weight_gradeWeight5]; simp [Finsupp.sum_fintype, Fin.sum_univ_five]
            have h2 : u.sum (fun i a => i.val * a) = u.weight oldWeight5 := by
              rw [weight_oldWeight5]; simp [Finsupp.sum_fintype, Fin.sum_univ_five]
            rw [h1, h2]
          unfold bank4AmbientSpace
          apply MvPolynomial.restrictSupport_finite
          rw [hset]; exact (box5SymFinset 1350 720 180).finite_toSet
        haveI : Module.Finite K1_13_6.GenericField bank4AmbientSpace := hfin_amb
        haveI : IsNoetherian K1_13_6.GenericField bank4AmbientSpace :=
          isNoetherian_of_isNoetherianRing_of_finite K1_13_6.GenericField bank4AmbientSpace
        have hV_le : V ≤ bank4AmbientSpace := fun Q hQ => (mem_bank4ContactSpace_iff.mp hQ).1
        haveI : Module.Finite K1_13_6.GenericField V :=
          Module.Finite.of_injective (Submodule.inclusion hV_le) (Submodule.inclusion_injective hV_le)
        let u (i : Fin (r T)) : V := ⟨toGenericField5 (e i), by
          rw [mem_bank4ContactSpace_iff]
          refine ⟨?_, ?_⟩
          · intro m hm
            have hm' : m ∈ (e i).support := by rwa [support_toGenericField5] at hm
            exact (he i).1 m hm'
          · intro γ hγ
            rw [← orderAt_iff_orderAtGeo5, Nat.add_comm]
            obtain ⟨H, hH, hhits⟩ := hm.hits γ hγ
            exact order_of_contact4 w (e i) hT (he i).2.1 (he i).2.2
              (Polynomial.natDegree_map_le.trans (hm.degree79 γ hγ)) hH
              (fun j hj => by rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hhits j hj])⟩
        have hu : LinearIndependent K1_13_6.GenericField u :=
          (independent_fraction5 x e hli).of_comp V.subtype
        have hcard := hu.fintype_card_le_finrank
        rw [Fintype.card_fin] at hcard
        exact hcard
      · dsimp only [cost]
        rw [if_neg hlt]
        have hTsmall : T ≤ 133453999 := by
          dsimp only [primaryCutoff4, layerWidth4] at hlt
          omega
        have hord_ge : 1001 ≤ requiredOrder4 T := by
          dsimp only [requiredOrder4]; omega
        by_contra hpos
        have hrpos : 0 < r T := Nat.pos_of_ne_zero (by omega)
        let i0 : Fin (r T) := ⟨0, hrpos⟩
        have he0 := he i0
        have hJ : K1_13.indexDegree (e i0) ≤ 720 := by
          rw [K1_13.indexDegree, Finset.sup_le_iff]
          intro m hm; exact (he0.1 m hm).2.1
        obtain ⟨H, hH, hhits⟩ := hm.hits γ₀ hγ₀
        have hord0 : K1_13.OrderAt (e i0) (K1_13.extend (s γ₀)) (requiredOrder4 T) :=
          order_of_contact4 w (e i0) hT he0.2.1 he0.2.2
            (Polynomial.natDegree_map_le.trans (hm.degree79 γ₀ hγ₀)) hH
            (fun j hj => by rw [K1_13.extend, Polynomial.eval_map, Polynomial.eval₂_hom, hhits j hj])
        have hord1001 : K1_13.OrderAt (e i0) (K1_13.extend (s γ₀)) 1001 := fun m hm =>
          hord_ge.trans (hord0 m hm)
        have hzero : e i0 = 0 := eq_zero_of_high_order5 (e i0) (K1_13.extend (s γ₀))
          hTsmall he0.2.1 hJ (Polynomial.natDegree_map_le.trans (hm.degree79 γ₀ hγ₀)) hord1001
        have hsym0 : symbolAt5 x (e i0) = 0 := by rw [hzero, map_zero]
        exact hli.ne_zero i0 hsym0
    have hsum : sourceRank4 ≤ layerWidth4 * ∑ l ∈ Finset.range 1000, cost l :=
      hr.trans ((Finset.sum_le_sum fun T hT =>
        hcost T (Nat.le_of_lt_succ (Finset.mem_range.mp hT))).trans
        (sum_by_layer_cutoff primaryCutoff4 layerWidth4 1000 (by decide) cost
          (fun T _ hge => if_neg (not_lt.mpr hge))))
    have hcost_eq : ∑ l ∈ Finset.range 1000, cost l =
        ∑ l ∈ Finset.range 1000,
          Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1)) := by
      apply Finset.sum_congr rfl
      intro l hl
      dsimp only [cost]
      rw [if_pos (Finset.mem_range.mp hl)]
    rw [hcost_eq] at hsum
    by_contra! hsmall
    have hcap : (∑ l ∈ Finset.range 1000,
        Module.finrank K1_13_6.GenericField (bank4ContactSpace Γ s (l + 1))) ≤ bank4LayerNeed - 1 := by
      omega
    exact (not_le_of_gt primary_ceil_gt) (hsum.trans (Nat.mul_le_mul_left layerWidth4 hcap))

end

end Koala6978.Jet4
