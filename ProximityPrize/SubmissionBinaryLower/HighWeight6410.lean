import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfileBudget6407
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
import ProximityPrize.SubmissionBinaryLower.HighFactor6410

set_option Elab.async false

/-!
# `64.19` Regular-Boosted High-Weight Native Shell (`WF ≥ 5544495`, `WF_CAP = 5544494`)

Self-contained `64.19` prototype (`A = 1481386`, `charge ≤ 75001`, `N3 ≤ 25000`,
`m = 20000`, `s = 1570`, `br = 190`, `b₃ = 7900`, `T₁ = 2000000000`):
- Regular-boosted branch (`n₀ + n₁ < 5000`, `J = 57240`): clears all `WF ≥ 5544495`,
  `p1 = 3.891e18 ≤ 3.95e18` via `B6410CapSound.allowance`.
- Unboosted fallback (`5000 ≤ n₀ + n₁`, `J = 56509`): clears all `WF ≥ 5544495`,
  `p1 = 3.891e18 ≤ 3.95e18` via `B6410CapSound.allowance`.
-/

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402PrimarySystem B6402SeedCoordinates B6407TotalDegree B6407MixedGradedShear
open B6407GateOrdinary (count)
open B6407MixedTotal (regular three regular_capture_cleared)
open B6407HybridP64 (BadOn6407 linePow)
open B6401FactorBound (G_val)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_proj_eq (w s n : ℕ) (m0 m1 m2 m3 : ℕ)
    (h0 : ((∑ d ∈ Finset.range n, gradeCount s d : ℕ) : ℤ) = m0)
    (h1 : ((∑ d ∈ Finset.range n, d * gradeCount s d : ℕ) : ℤ) = m1)
    (h2 : ((∑ d ∈ Finset.range n, gradeCharge w s d : ℕ) : ℤ) = m2)
    (h3 : ((∑ d ∈ Finset.range n, d * gradeCharge w s d : ℕ) : ℤ) = m3) :
    moments w s n = (m0, m1, m2, m3) := by
  have p1 : (moments w s n).1 = ∑ d ∈ Finset.range n, gradeCount s d :=
    map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : (moments w s n).2.1 = ∑ d ∈ Finset.range n, d * gradeCount s d :=
    map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : (moments w s n).2.2.1 = ∑ d ∈ Finset.range n, gradeCharge w s d :=
    map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : (moments w s n).2.2.2 = ∑ d ∈ Finset.range n, d * gradeCharge w s d :=
    map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  apply Prod.ext
  · rw [p1]; exact Int.ofNat.inj h0
  apply Prod.ext
  · rw [p2]; exact Int.ofNat.inj h1
  apply Prod.ext
  · rw [p3]; exact Int.ofNat.inj h2
  · rw [p4]; exact Int.ofNat.inj h3

private theorem diag_lt (s d : ℕ) (h : d < s) : diagonalTop s d = d := by
  unfold diagonalTop; rw [min_eq_right (Nat.le_of_lt h), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_even (s k : ℕ) : diagonalTop s (s + 2 * k) = s := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_odd (s k : ℕ) (_hs : 1 ≤ s) : diagonalTop s (s + 2 * k + 1) = s - 1 := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_left (by omega)]

private theorem two_mul_tri (a : ℕ) : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
  have h : 2 ∣ a * (a + 1) := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' h

private theorem charge_lt_int (w s d : ℕ) (hw : 1 ≤ w) (hd : d < s) :
    2 * (gradeCharge w s d : ℤ) = (2 * (w : ℤ) - 1) * (d : ℤ) * ((d : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_lt s d hd]
  have hle : d * (d + 1) / 2 ≤ w * d * (d + 1) := by
    have h1 : d * (d + 1) / 2 ≤ d * (d + 1) := Nat.div_le_self _ _
    have h2 : d * (d + 1) ≤ w * d * (d + 1) := Nat.mul_le_mul_right (d + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri d
  zify [hle] at *
  linarith

private theorem charge_even_int (w s k : ℕ) (hw : 1 ≤ w) :
    2 * (gradeCharge w s (s + 2 * k) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k) * ((s : ℤ) + 1) - (s : ℤ) * ((s : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_even s k]
  have hle : s * (s + 1) / 2 ≤ w * (s + 2 * k) * (s + 1) := by
    have h1 : s * (s + 1) / 2 ≤ s * (s + 1) := Nat.div_le_self _ _
    have h2 : s * (s + 1) ≤ w * (s + 2 * k) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri s
  zify [hle] at *
  linarith

private theorem charge_odd_int (w s k : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    2 * (gradeCharge w s (s + 2 * k + 1) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k + 1) * (s : ℤ) - ((s : ℤ) - 1) * (s : ℤ) := by
  unfold gradeCharge gradeCount
  rw [diag_odd s k hs, Nat.sub_add_cancel hs]
  have hle : (s - 1) * s / 2 ≤ w * (s + 2 * k + 1) * s := by
    have h1 : (s - 1) * s / 2 ≤ (s - 1) * s := Nat.div_le_self _ _
    have h2a : s - 1 ≤ w * (s + 2 * k + 1) := by
      calc s - 1 ≤ s + 2 * k + 1 := by omega
        _ = 1 * (s + 2 * k + 1) := by ring
        _ ≤ w * (s + 2 * k + 1) := Nat.mul_le_mul_right _ hw
    have h2 : (s - 1) * s ≤ w * (s + 2 * k + 1) * s := Nat.mul_le_mul_right s h2a
    exact h1.trans h2
  have ht : 2 * ((s - 1) * s / 2) = (s - 1) * s := by
    simpa [Nat.sub_add_cancel hs] using two_mul_tri (s - 1)
  zify [hle, hs] at *
  linarith

private theorem prefix_sums_int (w s L : ℕ) (hw : 1 ≤ w) (hL : L ≤ s) :
    2 * ((∑ d ∈ Finset.range L, gradeCount s d : ℕ) : ℤ) = (L : ℤ) * ((L : ℤ) + 1) ∧
    3 * ((∑ d ∈ Finset.range L, d * gradeCount s d : ℕ) : ℤ) = ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    6 * ((∑ d ∈ Finset.range L, gradeCharge w s d : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    24 * ((∑ d ∈ Finset.range L, d * gradeCharge w s d : ℕ) : ℤ) =
      (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) * (3 * (L : ℤ) - 2) := by
  induction L with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih (by omega)
    have hk : k < s := by omega
    have hgc : (gradeCount s k : ℤ) = (k : ℤ) + 1 := by
      unfold gradeCount; rw [diag_lt s k hk]; push_cast; ring
    have hch := charge_lt_int w s k hw hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h0, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h1, Nat.cast_mul, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h2]; push_cast; linarith
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h3, Nat.cast_mul]
      have hmul : 24 * ((k : ℤ) * (gradeCharge w s k : ℤ)) = 12 * (k : ℤ) * (2 * (gradeCharge w s k : ℤ)) := by ring
      rw [hmul, hch]; push_cast; ring

private theorem tail_pairs_sums_int (w s p : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    ((∑ d ∈ Finset.range (2 * p), gradeCount s (s + d) : ℕ) : ℤ) = (p : ℤ) * (2 * (s : ℤ) + 1) ∧
    ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCount s (s + d) : ℕ) : ℤ) =
      (p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1) ∧
    ((∑ d ∈ Finset.range (2 * p), gradeCharge w s (s + d) : ℕ) : ℤ) =
      (w : ℤ) * ((p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1)) - (p : ℤ) * s * s ∧
    6 * ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCharge w s (s + d) : ℕ) : ℤ) =
      3 * (2 * (w : ℤ) * ((2 * (s : ℤ) ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * ((p : ℤ) - 1)) -
        (2 * (s : ℤ) ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * ((p : ℤ) - 1)) +
      2 * (w : ℤ) * (4 * (s : ℤ) + 2) * ((p : ℤ) - 1) * p * (2 * p - 1) := by
  induction p with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have step : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have gce : (gradeCount s (s + 2 * k) : ℤ) = (s : ℤ) + 1 := by
      unfold gradeCount; rw [diag_even s k]; push_cast; ring
    have gco : (gradeCount s (s + 2 * k + 1) : ℤ) = (s : ℤ) := by
      unfold gradeCount; rw [diag_odd s k hs, Nat.sub_add_cancel hs]
    have che := charge_even_int w s k hw
    have cho := charge_odd_int w s k hw hs
    have ha : s + (2 * k + 1) = s + 2 * k + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h0, ha, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h1, ha,
          Nat.cast_mul, Nat.cast_mul, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h2, ha]
      have h2sum : 2 * ((gradeCharge w s (s + 2 * k) : ℤ) + (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          2 * ((w : ℤ) * (((s : ℤ) + 2 * k) * ((s : ℤ) + 1) + ((s : ℤ) + 2 * k + 1) * (s : ℤ)) - (s : ℤ) * s) := by
        linarith
      push_cast; linarith
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, mul_add, mul_add, h3, ha,
          Nat.cast_mul, Nat.cast_mul]
      have hm1 : 6 * (((s + 2 * k : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k) : ℤ)) =
          3 * ((s : ℤ) + 2 * k) * (2 * (gradeCharge w s (s + 2 * k) : ℤ)) := by push_cast; ring
      have hm2 : 6 * (((s + 2 * k + 1 : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          3 * ((s : ℤ) + 2 * k + 1) * (2 * (gradeCharge w s (s + 2 * k + 1) : ℤ)) := by push_cast; ring
      rw [hm1, hm2, che, cho]; push_cast; ring

private theorem moments_closed_even (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1))) :
    moments w s (s + 2 * p) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  apply moments_proj_eq
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith

private theorem moments_closed_odd (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)) + 2 * (s + 1))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) +
      3 * ((s : ℤ) + 2 * p) * (s + 1))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s) +
      3 * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1)))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1)) +
      12 * ((s : ℤ) + 2 * p) * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1))) :
    moments w s (s + 2 * p + 1) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  have gce : (gradeCount s (s + 2 * p) : ℤ) = (s : ℤ) + 1 := by
    unfold gradeCount; rw [diag_even s p]; push_cast; ring
  have che := charge_even_int w s p hw
  have hs2 : ((s + 2 * p : ℕ) : ℤ) = (s : ℤ) + 2 * (p : ℤ) := by push_cast; ring
  apply moments_proj_eq
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hs2, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hm : 24 * (((s + 2 * p : ℕ) : ℤ) * (gradeCharge w s (s + 2 * p) : ℤ)) =
        12 * ((s : ℤ) + 2 * p) * (2 * (gradeCharge w s (s + 2 * p) : ℤ)) := by rw [hs2]; ring
    rw [che] at hm
    linarith

private theorem sourceSum56510 : moments 1048575 1570 56510 = (87516505, 2506912969240, 2628686198365048095, 99055419607097372722015) :=
  moments_closed_even 1048575 1570 27470 87516505 2506912969240 2628686198365048095 99055419607097372722015 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem sourceSum57241 : moments 1048575 1570 57241 = (88664541, 2572207516740, 2697152427608938860, 102949490000686675637140) :=
  moments_closed_odd 1048575 1570 27835 88664541 2572207516740 2697152427608938860 102949490000686675637140 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem cofactorSum56505 : moments 1048575 1569 56505 = (87453717, 2504874099644, 2626548290770805912, 98966073531226785687944) :=
  moments_closed_even 1048575 1569 27468 87453717 2504874099644 2626548290770805912 98966073531226785687944 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem cofactorSum57236 : moments 1048575 1569 57236 = (88601022, 2570121334994, 2694964909678157732, 102856980219698283634844) :=
  moments_closed_odd 1048575 1569 27833 88601022 2570121334994 2694964909678157732 102856980219698283634844 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem local_20000_1570 : rankKerD 20000 1570=604211691905 ∧ localMoment 20000 1570=8376277476666760 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_20000_1569 : rankKerD 20000 1569=603841840240 ∧ localMoment 20000 1569=8370943468196520 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_19999_1569 : rankKerD 19999 1569=603780291905 ∧ localMoment 19999 1569=8369687929744855 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_19998_1569 : rankKerD 19998 1569=603718746709 ∧ localMoment 19998 1569=8368432516846912 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_20190_1570 : rankKerD 20190 1570=615970170700 ∧ localMoment 20190 1570=8617268694155480 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_20188_1569 : rankKerD 20188 1569=615468694694 ∧ localMoment 20188 1569=8609222348414632 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_27900_1570 : rankKerD 27900 1570=1188774447355 ∧ localMoment 27900 1570=22738655243951960 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_27897_1569 : rankKerD 27897 1569=1187779550902 ∧ localMoment 27897 1569=22716846627930113 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 1: Unboosted Fallback (`5000 ≤ n₀ + n₁`, `J = 56509`) -/

def fbWeight (n₃ : ℕ) : ℕ := 2*(20000*1481386+7900*n₃)-1
noncomputable def fbDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  20000+if i∈three f then 7900 else 0

private def fbLocalCost (q T H mm k : ℕ) : ℤ :=
  (rankKerD mm 1570 : ℤ)*(T+1) - q*(localMoment mm 1570) -
    ((rankKerD (mm-k) 1569 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (mm-k) 1569))

private def fbGroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := fbLocalCost q T H 20000 2
  2097152*c+n₀*(fbLocalCost q T H 20000 0-c)+n₁*(fbLocalCost q T H 20000 1-c)+
    n₃*(fbLocalCost q T H 27900 3-c)

private theorem fb_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,fbLocalCost q T H (fbDepth f i) (f.k i)) =
      fbGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  classical
  let c := fbLocalCost q T H 20000 2
  have term (i : I) :
      fbLocalCost q T H (fbDepth f i) (f.k i) =
      c+(if f.k i=0 then fbLocalCost q T H 20000 0-c else 0)+
        (if f.k i=1 then fbLocalCost q T H 20000 1-c else 0)+
        (if f.k i=3 then fbLocalCost q T H 27900 3-c else 0) := by
    have h := kcap i; interval_cases k : f.k i <;> simp [fbDepth,three,k,c]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,fbGroupedCost,c]
  rfl

def FbSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F; let T := 2000000000*q; let W := fbWeight (three f).card
  (∑ i,Fintype.card (Seeds (fbDepth f i) 1570 q T))+
    Fintype.card (TotalSlots wY (W-f.WF) 1569 q (T-H) 56504) <
    Fintype.card (TotalSlots wY W 1570 q T 56509)+
    ∑ i,Fintype.card (Seeds (fbDepth f i-f.k i) 1569 q (T-H))

private def sourcePartFb (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((2000000000*(q:ℤ)+1)*87516505-q*2506912969240)-
    ((2000000000*(q:ℤ)+1)*2628686198365048095-q*99055419607097372722015)

private def cofactorPartFb (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((2000000000*(q:ℤ)-H+1)*87453717-q*2504874099644)-
    ((2000000000*(q:ℤ)-H+1)*2626548290770805912-q*98966073531226785687944)

def marginFb (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 59255439999+15800*n₃
  sourcePartFb q W-cofactorPartFb q H W WF-2*fbGroupedCost q (2000000000*q) H n₀ n₁ n₃

private theorem margin_affine_fb (q H : ℕ) (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q)
    (WF n₀ n₁ n₃ : ℤ) (a : 0<marginFb q (5*q) WF n₀ n₁ n₃) (b : 0<marginFb q (106*q) WF n₀ n₁ n₃) :
    0<marginFb q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*marginFb q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*marginFb q (5*q) WF n₀ n₁ n₃+((H:ℤ)-5*q)*marginFb q (106*q) WF n₀ n₁ n₃ := by
    unfold marginFb sourcePartFb cofactorPartFb fbGroupedCost fbLocalCost; push_cast; ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a; have b' := mul_nonneg z1 b.le; omega
  · have a' := mul_nonneg z0 a.le; have b' := mul_pos h b; omega

private theorem encoded_fb (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    marginFb q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -969876692153015082788632+174904928776085488*WF+492369101112552536*n₀+246178272681842546*n₁-23707446603463846*n₃
        else -969874330749220433979463+174904919943260071*WF+492369076247659274*n₀+246178260249712954*n₁-23685868244322232*n₃
      else
        if upper=false then -1939753383821091043237780+349809857464717259*WF+984738201978918010*n₀+492356545240594700*n₁-47414893195075578*n₃
        else -1939748661013501745619442+349809839799066425*WF+984738152249131486*n₀+492356520376335516*n₁-47371736476792350*n₃ := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [marginFb,sourcePartFb,cofactorPartFb,fbGroupedCost,fbLocalCost,local_20000_1570.1, local_20000_1570.2, local_20000_1569.1, local_20000_1569.2, local_19999_1569.1, local_19999_1569.2, local_19998_1569.1, local_19998_1569.2, local_20190_1570.1, local_20190_1570.2, local_20188_1569.1, local_20188_1569.2, local_27900_1570.1, local_27900_1570.2, local_27897_1569.1, local_27897_1569.2] <;> ring

private theorem hw_arith_fb (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5872020) :
    let W := fbWeight c3; let T := 2000000000 * q
    H ≤ T ∧ q * (1570 + 2 * (20000 + 7900)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 56509 ≤ W ∧ wY * (56509 - 5) ≤ W - wf ∧
      q * 56509 ≤ T + 1 ∧ q * (56509 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 59255439999 + 15800 * (c3 : ℤ) := by
  dsimp only [fbWeight, wY]
  have hpos : 1 ≤ 2 * (20000 * 1481386 + 7900 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem fb_local_a (d : ℕ) (hd : d ≤ 27900) : 1570 + 2 * d ≤ 1570 + 2 * 27900 := by omega
private theorem fb_local_b (d k : ℕ) (hd : d ≤ 27900) : 1569 + 2 * (d - k) ≤ 1570 + 2 * 27900 := by omega

private theorem surplus_of_margin_fb {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<marginFb q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    FbSurplus f := by
  classical
  let W := fbWeight (three f).card; let H := mixed q f.F; let T := 2000000000*q
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := hw_arith_fb q H f.WF (three f).card hq hH wcap
  have wc : (W:ℤ)=59255439999+15800*(count f.k 3:ℤ) := by rw [← h3]; exact wc0
  have depthLe (i : I) : fbDepth f i ≤ 27900 := by unfold fbDepth; split_ifs <;> decide
  have eq (i : I) : fbLocalCost q T H (fbDepth f i) (f.k i) =
      (Fintype.card (Seeds (fbDepth f i) 1570 q T):ℤ) - Fintype.card (Seeds (fbDepth f i - f.k i) 1569 q (T-H)) := by
    have a := Nat.mul_le_mul_left q (fb_local_a (fbDepth f i) (depthLe i))
    have b₀ := Nat.mul_le_mul_left q (fb_local_b (fbDepth f i) (f.k i) (depthLe i))
    have r := seeds_exact (fbDepth f i) 1570 q T (a.trans (loc.trans (by omega)))
    have r' := seeds_exact (fbDepth f i - f.k i) 1569 q (T-H) (b₀.trans loc)
    have hT : H ≤ T := ht; unfold fbLocalCost; zify [hT] at r r'; omega
  have se := dimension_eq_moments 1048575 W 1570 q T 56509 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 1569 q (T-H) 56504 2 (by decide) (by decide) cw ct
  dsimp only at se ce; rw [sourceSum56510] at se; rw [cofactorSum56505] at ce; dsimp only at se ce
  zify [hw,ht] at se ce
  have sl : (linearDimension wY W 1570 q T 56509 1:ℤ)=sourcePartFb q W := by
    unfold sourcePartFb; change (linearDimension 1048575 W 1570 q (2000000000*q) 56509 1:ℤ) = _
    dsimp only [T] at se; push_cast at se; linear_combination se
  have cl : (linearDimension wY (W-f.WF) 1569 q (T-H) 56504 2:ℤ)=cofactorPartFb q H W f.WF := by
    unfold cofactorPartFb; change (linearDimension 1048575 (W-f.WF) 1569 q (2000000000*q - H) 56504 2:ℤ) = _
    dsimp only [T] at ce; rw [Nat.cast_sub (by exact hw : f.WF ≤ W), Nat.cast_sub ht] at ce; push_cast at ce; linear_combination ce
  have budget : (linearDimension wY (W-f.WF) 1569 q (T-H) 56504 2:ℤ) +
      2*fbGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) < (linearDimension wY W 1570 q T 56509 1:ℤ) := by
    rw [sl,cl,wc]; unfold marginFb at positive; linarith only [positive]
  have lower := (linearDimension_bounds wY W 1570 q T 56509 (by decide) sw).1
  have upper := (linearDimension_bounds wY (W-f.WF) 1569 q (T-H) 56504 (by decide) cw).2
  rw [← fb_cost_grouped f T H kcap] at budget
  simp only [eq,Finset.sum_sub_distrib,←Nat.cast_sum] at budget
  unfold FbSurplus; dsimp only [W, H, T] at lower upper budget ⊢; omega

def witnessFb6419 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,173,7170470271,600,712,432099,1944854397,7170726707,0,0⟩ else ⟨true,173,7170470271,600,712,432099,1944854397,14341453414,0,0⟩

theorem price_fb6419 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 20000 62789 67223250219 32924470 q (2000166420*q) (3950000000000000000*q) (witnessFb6419 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem fb_surplus_ready {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤25000) (hpair : 5000≤count f.k 0+count f.k 1)
    (low : 5544495≤f.WF) (high : f.WF≤5872020) : FbSurplus f := by
  have fp (upper : Bool) : 0<marginFb q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded_fb q hq upper]
    have wl : (5544495:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3u : (count f.k 3:ℤ)≤25000 := by exact_mod_cast (h3 ▸ ncap)
    have n3l : (0:ℤ)≤(count f.k 3:ℤ) := by positivity
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    have hp : (5000:ℤ)≤(count f.k 0:ℤ)+(count f.k 1:ℤ) := by exact_mod_cast hpair
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3u,n3l,n0,n1,hp]
  exact surplus_of_margin_fb hq f kcap hhi high (margin_affine_fb q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true))

/-! ### Part 2: Regular-Boosted `RegBoost` Main Branch (`n₀ + n₁ < 5000`, `J = 57240`, `b_reg = 190`) -/

noncomputable def regWeight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(20000*1481386+190*(regular f).card+7900*(three f).card)-1

noncomputable def regDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  20000+(if i∈regular f then 190 else 0)+(if i∈three f then 7900 else 0)

noncomputable def regMiss {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 190 else 0

def RegSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F; let T := 2000000000*q
  (∑ i,Fintype.card (Seeds (regDepth f i) 1570 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 20190 1570 190 57240 (T+1570*H))+
    Fintype.card (TotalSlots wY (regWeight f-f.WF) 1569 q (T-H) 57235) <
    Fintype.card (TotalSlots wY (regWeight f) 1570 q T 57240)+
    ∑ i,Fintype.card (Seeds (regDepth f i-f.k i) 1569 q (T-H))

private def regGroupedCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let c := fbLocalCost q T H 20000 2
  2097152*c+(n₀:ℤ)*(fbLocalCost q T H 20000 0-c)+
    n₁*(fbLocalCost q T H 20000 1-c)+n₃*(fbLocalCost q T H 27900 3-c)+
    nᵣ*(fbLocalCost q T H 20190 2-c)

private theorem sum_ite_card_hw {J : Type} [Fintype J] [DecidableEq J]
    (p : J → Prop) [DecidablePred p] (c : ℤ) :
    (∑ i : J, if p i then c else 0) = ((Finset.univ.filter p).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_ite_mem_card_hw {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset J) (c : ℤ) :
    (∑ i : J, if i ∈ S then c else 0) = (S.card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private theorem reg_local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,fbLocalCost q T H (regDepth f i) (f.k i)) =
      regGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := fbLocalCost q T H 20000 2
  have p (i : I) : fbLocalCost q T H (regDepth f i) (f.k i) =
      c+(if f.k i=0 then fbLocalCost q T H 20000 0-c else 0)+
      (if f.k i=1 then fbLocalCost q T H 20000 1-c else 0)+
      (if f.k i=3 then fbLocalCost q T H 27900 3-c else 0)+
      (if i∈regular f then fbLocalCost q T H 20190 2-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;> simp [regDepth,regular,three,k,c] <;> split_ifs <;> simp [c]
  simp only [p,Finset.sum_add_distrib]
  rw [sum_ite_mem_card_hw (regular f),sum_ite_card_hw,sum_ite_card_hw,sum_ite_card_hw,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card]
  rfl

private def feeRows (m s b J : ℕ) : ℕ := b*(J+s-2*m+1)+b*(b-1)

def regExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 2000000000*q
  ((W+1)*(((T:ℤ)+1)*88664541-q*2572207516740) -
    (((T:ℤ)+1)*2697152427608938860-q*102949490000686675637140)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*88601022-q*2570121334994) -
    (((T:ℤ)-H+1)*2694964909678157732-q*102856980219698283634844)) -
  2*(regGroupedCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 20190 1570 190 57240)*(T+1570*H+1))

def regEncodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper=false then -982466383911891266432442+177199473524260918*WF+492369495790772066*n₀+246178667360062076*n₁-608108808569516*n₃+394678219530*nₑ
    else -982464265342175378662008+177199464575557696*WF+492369565886039414*n₀+246178749888093094*n₁-584604619948292*n₃+489638380140*nₑ
  else
    if upper=false then -1964932767332548799479150+354398946959920814*WF+984738991335357070*n₀+492357334597033760*n₁-1216217616836718*n₃+789356439060*nₑ
    else -1964928530193117023938282+354398929062514370*WF+984739131525891766*n₀+492357499653095796*n₁-1169209239594270*n₃+979276760280*nₑ

private theorem reg_exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (hW : W=2*(20000*1481386+190*(nᵣ:ℤ)+7900*(n₃:ℤ))-1) :
    regExactMargin q W WF ((if upper then 106 else 5)*q) n₀ n₁ n₃ nᵣ =
      regEncodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [regExactMargin,regEncodedMargin,regGroupedCost,fbLocalCost,feeRows,local_20000_1570.1, local_20000_1570.2, local_20000_1569.1, local_20000_1569.2, local_19999_1569.1, local_19999_1569.2, local_19998_1569.1, local_19998_1569.2, local_20190_1570.1, local_20190_1570.2, local_20188_1569.1, local_20188_1569.2, local_27900_1570.1, local_27900_1570.2, local_27897_1569.1, local_27897_1569.2,part] <;>
    ring

private theorem reg_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤106*q)
    (p : 0<regExactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<regExactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ) :
    0<regExactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (101*(q:ℤ))*regExactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((106*(q:ℤ))-H)*regExactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*regExactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ := by
    unfold regExactMargin regGroupedCost fbLocalCost; push_cast; ring
  by_contra! n
  have left : 101*(q:ℤ)*regExactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤106*(q:ℤ)-H := by omega
  rcases (show 0<(H:ℤ)-5*q ∨ 0<106*(q:ℤ)-H by omega) with a|a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem cardinal_surplus_hw (a b c d e l u : ℕ)
    (low : l≤2*d) (high : 2*b≤u)
    (budget : (u:ℤ)+2*((a:ℤ)-(e:ℤ)+(c:ℤ))<(l:ℤ)) : a+c+b<d+e := by omega

private theorem sum_int_sub_hw {J : Type} [Fintype J] (a b : J → ℕ) :
    (∑ i : J, ((a i : ℤ) - (b i : ℤ))) = ((∑ i : J, a i : ℕ) : ℤ) - ((∑ i : J, b i : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

private theorem reg_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2) (hi : H≤106*q) : q*57235≤2000000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

private theorem reg_surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*57240≤regWeight f) (cofactorRoom : wY*57235≤regWeight f-f.WF)
    (pos : 0<regExactMargin q (regWeight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : RegSurplus f := by
  classical
  let T := 2000000000*q; let H := mixed q f.F; let W := regWeight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by have c : 1≤W-f.WF := (by decide : 1≤wY*57235).trans cofactorRoom; omega
  have depth (i : I) : regDepth f i≤28090 := by unfold regDepth; split_ifs <;> decide
  have room1 (i : I) : q*(1570+2*regDepth f i)≤T+1 := by
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (depth i)) 1570)
    dsimp only [T] at *; rcases hq with rfl|rfl <;> omega
  have room2 (i : I) : q*(1569+2*(regDepth f i-f.k i))≤T-H+1 := by
    have h := (Nat.sub_le (regDepth f i) (f.k i)).trans (depth i)
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 1569)
    dsimp only [T, H] at *; rcases hq with rfl|rfl <;> omega
  have local_eq (i : I) : fbLocalCost q T H (regDepth f i) (f.k i) =
      (Fintype.card (Seeds (regDepth f i) 1570 q T) : ℤ) -
        Fintype.card (Seeds (regDepth f i-f.k i) 1569 q (T-H)) := by
    have a := seeds_exact (regDepth f i) 1570 q T (room1 i)
    have b := seeds_exact (regDepth f i-f.k i) 1569 q (T-H) (room2 i)
    unfold fbLocalCost; zify [hT] at a b; omega
  have rt : q*57240≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*57235≤T-H+1 := reg_cofactor_room q H hq height
  have se := dimension_eq_moments 1048575 W 1570 q T 57240 1 (by decide) (by decide) sourceRoom rt
  have ce := dimension_eq_moments 1048575 (W-f.WF) 1569 q (T-H) 57235 2 (by decide) (by decide) cofactorRoom rc
  dsimp only at se ce; rw [sourceSum57241] at se; rw [cofactorSum57236] at ce; dsimp only at se ce
  zify [hW,hT] at se ce
  have budget : (linearDimension wY (W-f.WF) 1569 q (T-H) 57235 2 : ℤ)+
      2*((∑ i,fbLocalCost q T H (regDepth f i) (f.k i))+
        (regular f).card*(feeRows 20190 1570 190 57240)*(T+1570*H+1)) <
      (linearDimension wY W 1570 q T 57240 1 : ℤ) := by
    rw [reg_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1569 q (T-H) 57235 2 : ℤ) + _ <
      (linearDimension 1048575 W 1570 q T 57240 1 : ℤ)
    unfold regExactMargin at pos; dsimp only [T,H,W] at se ce pos ⊢; push_cast at se ce pos ⊢
    linarith only [se, ce, pos]
  have low := (linearDimension_bounds wY W 1570 q T 57240 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W-f.WF) 1569 q (T-H) 57235 (by decide) cofactorRoom).2
  simp only [local_eq] at budget; rw [sum_int_sub_hw] at budget
  unfold RegSurplus; dsimp only
  rw [B6402RegularSystem.card_tests 20190 1570 190 57240 _ (by decide) (by decide)]
  apply cardinal_surplus_hw _ _ _ _ _ _ _ low high
  change _+2*(_- _+(((regular f).card*(feeRows 20190 1570 190 57240*(T+1570*H+1)):ℕ):ℤ)) < _
  push_cast; rw [←mul_assoc ((regular f).card:ℤ)]; push_cast at budget; exact budget

private theorem reg_enum_hw (S : Finset I) :
    ∃ r : Fin S.card→I,(∀ a,r a∈S) ∧ ∀ i∈S,∃ a,r a=i := by
  classical
  let e := S.equivFin
  refine ⟨fun a => (e.symm a).1,fun a => (e.symm a).2,?_⟩
  intro i hi; refine ⟨e ⟨i,hi⟩,?_⟩; simp

private theorem reg_site_hw {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ regDepth f i=20190 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => (by decide : (2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp hd).2)
  exact ⟨fibre.1,fibre.2,by (simp only [regDepth,ite_eq_left h,ite_eq_right nt] <;> rfl)⟩

private theorem reg_counts_partition {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 ∧
    (regular f).card + (B6407LabelAlphabet.exceptions f).card = count f.k 2 := by
  classical
  constructor
  · have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,BinaryLargeGap.index_card,nsmul_eq_mul,mul_one] at h
    have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j=count f.k j := by
      unfold BinaryLargeGap.fittedCount count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,min_eq_left (kcap i)]
    rw [fc 0,fc 1,fc 2,fc 3] at h; exact_mod_cast h.symm
  · have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]; unfold count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hx : B6407LabelFibre.exceptional f i
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl ⟨h, hx⟩

private theorem reg_partition_rooms (wf n0 n1 n2 n3 nr ne : ℕ)
    (hi : wf ≤ 5872020) (hpair : n0 + n1 < 5000)
    (hN : n0 + n1 + n2 + n3 = 2097152) (hcard : nr + ne = n2) (hch : ne + 3 * n3 ≤ 75001) :
    n0 + n1 + n3 + nr + ne = 2097152 ∧
    1048575 * 57240 ≤ 2 * (20000 * 1481386 + 190 * nr + 7900 * n3) - 1 ∧
    1048575 * 57235 ≤ 2 * (20000 * 1481386 + 190 * nr + 7900 * n3) - 1 - wf := by
  omega

private theorem reg_weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regWeight f:ℤ)=2*(20000*1481386+190*((regular f).card:ℤ)+7900*((three f).card:ℤ))-1 := by
  unfold regWeight
  have hpos : 1≤2*(20000*1481386+190*(regular f).card+7900*(three f).card) := by omega
  rw [Nat.cast_sub hpos]; push_cast; ring

def witnessReg6419 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,173,7170470271,600,712,432099,1944854397,7170726707,0,0⟩ else ⟨true,173,7170470271,600,712,432099,1944854397,14341453414,0,0⟩

theorem price_reg6419 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 20000 63520 67223250219 32924470 q (2000166420*q) (3950000000000000000*q) (witnessReg6419 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem reg_surplus_ready {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (lowCharge : B6407LabelAlphabet.charge f≤75001)
    (hpair : count f.k 0+count f.k 1<5000)
    (low : 5544495≤f.WF) (high : f.WF≤5872020) : RegSurplus f := by
  obtain ⟨hN, hcard⟩ := reg_counts_partition f kcap
  have h3c : (three f).card = count f.k 3 := by unfold three count; congr 1
  have h3f : (three f).card = (B6407LabelAlphabet.forced f).card := by unfold three B6407LabelAlphabet.forced; congr 1
  have hch : (B6407LabelAlphabet.exceptions f).card + 3 * count f.k 3 ≤ 75001 := by
    rw [← h3c, h3f]; exact lowCharge
  obtain ⟨part, srcRoom, cofRoom⟩ := reg_partition_rooms f.WF (count f.k 0) (count f.k 1) (count f.k 2)
    (count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card high hpair hN hcard hch
  have pass (upper : Bool) : 0 < regEncodedMargin q upper f.WF (count f.k 0) (count f.k 1)
      (count f.k 3) (B6407LabelAlphabet.exceptions f).card := by
    have wl : (5544495 : ℤ) ≤ f.WF := by exact_mod_cast low
    have n0 : (0 : ℤ) ≤ count f.k 0 := by positivity
    have n1 : (0 : ℤ) ≤ count f.k 1 := by positivity
    have n3 : (0 : ℤ) ≤ count f.k 3 := by positivity
    have ne0 : (0 : ℤ) ≤ (B6407LabelAlphabet.exceptions f).card := by positivity
    have hp : (count f.k 0 : ℤ) + (count f.k 1 : ℤ) ≤ 4999 := by exact_mod_cast (show count f.k 0 + count f.k 1 ≤ 4999 by omega)
    have hchZ : ((B6407LabelAlphabet.exceptions f).card : ℤ) + 3 * (count f.k 3 : ℤ) ≤ 75001 := by exact_mod_cast hch
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [regEncodedMargin, ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n0, n1, n3, ne0, hp, hchZ]
  refine reg_surplus_of_margin hq f hhi kcap (by simpa [regWeight, wY, h3c] using srcRoom)
    (by simpa [regWeight, wY, h3c] using cofRoom) ?_
  have w := reg_weight_int f; rw [h3c] at w
  have p₀ := pass false; have p₁ := pass true
  rw [← reg_exact_endpoint q hq false _ _ _ _ _ _ _ part w] at p₀
  rw [← reg_exact_endpoint q hq true _ _ _ _ _ _ _ part w] at p₁
  exact reg_endpoint_positive q _ _ _ _ _ _ _ (by omega) hlo hhi p₀ p₁

theorem reg_capturing_equation {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (surplus : RegSurplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤63520 ∧
      E.card≤2097152*(106*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤2000166420*q) ∧
      weightedSupportDegree Q wY+2*190*(regular f).card≤regWeight f+1570*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (regDepth f i) (f.k i) 1570≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*190 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        1481386≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let H := mixed q f.F; let T := 2000000000*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := reg_enum_hw (regular f)
  have facts (r : R) := reg_site_hw f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (regDepth f i) 1570 q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regDepth f (reg r)) 1570 190 57240 (T+1570*H)))+
        Fintype.card (TotalSlots wY (regWeight f-wdeg wY f.F) 1569 q (T-mixed q f.F) 57235) <
      Fintype.card (TotalSlots wY (regWeight f) 1570 q T 57240)+
        (∑ i,Fintype.card (Seeds (regDepth f i-f.k i) 1569 q (T-H))) := by
    have tc : (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regDepth f (reg r)) 1570 190 57240 (T+1570*H))) =
        Fintype.card R*Fintype.card (B6402RegularSystem.Tests 20190 1570 190 57240 (T+1570*H)) := by
      simp only [fun r => (facts r).2.2,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]
    rw [tc,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 190=190 := by
    obtain ⟨r,hr⟩ := onto i hi; exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : regMiss f i≠0) : ∃ r : R,reg r=i ∧ 190=regMiss f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh; exact ⟨r,hr,by simp only [regMiss,ite_eq_left hh]⟩
    · exact (hi (by simp only [regMiss,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := regular_capture_cleared
    (w:=wY) (W:=regWeight f) (WF:=f.WF) (s:=1570) (q:=q) (T:=T) (H:=H) (J:=57240)
    (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (regDepth f) (regMiss f)
    reg (fun _ => 190) marks (regular f) (three f) 20000 190 7900 1481386
    (by decide) (by decide) cover (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*(106*q) := (ec.trans (Nat.mul_le_mul_right H r)).trans (Nat.mul_le_mul_left _ height)
  refine ⟨Q,E,proper,qcap.trans (by decide),exc,?_,wt,ordQ,fun z P Az safe => cap z safe P Az⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1570 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

private theorem reg_order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (20000+r+t) k 1570≤l+2*r) :
    (2*20000:ℤ)+2*t+1570*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem fb_order_at (k t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (20000+t) k 1570≤l) :
    (2*20000:ℤ)+2*t+1570*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem reg_cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF≤5872020) (n3 : (three f).card≤25000)
    (wt : weightedSupportDegree Q wY+2*190*(regular f).card≤regWeight f+1570*(f.WF-(wY-1))) :
    weightedSupportDegree Q wY≤67223250219 := by
  have hwY : wY = 1048575 := rfl
  have h1 : f.WF - (wY - 1) ≤ 4823446 := by rw [hwY]; omega
  have h2 : regWeight f ≤ 59650439999 + 2 * 190 * (regular f).card := by
    unfold regWeight
    have hstep : 2 * (20000 * 1481386 + 190 * (regular f).card + 7900 * (three f).card) ≤
        2 * (20000 * 1481386 + 190 * (regular f).card + 7900 * 25000) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left 7900 n3) _)
    have hsub := Nat.sub_le_sub_right hstep 1
    have heq : 2 * (20000 * 1481386 + 190 * (regular f).card + 7900 * 25000) - 1 =
        59650439999 + 2 * 190 * (regular f).card := by
      have : 2 * (20000 * 1481386 + 190 * (regular f).card + 7900 * 25000) =
          (59650439999 + 2 * 190 * (regular f).card) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    exact hsub.trans_eq heq
  have h4 : 1570 * (f.WF - (wY - 1)) ≤ 7572810220 :=
    (Nat.mul_le_mul_left 1570 h1).trans (by norm_num)
  have h5 : weightedSupportDegree Q wY + 2 * 190 * (regular f).card ≤
      67223250219 + 2 * 190 * (regular f).card := by
    calc weightedSupportDegree Q wY + 2 * 190 * (regular f).card
        ≤ regWeight f + 1570 * (f.WF - (wY - 1)) := wt
      _ ≤ (59650439999 + 2 * 190 * (regular f).card) + 7572810220 := Nat.add_le_add h2 h4
      _ = 67223250219 + 2 * 190 * (regular f).card := by ring
  exact Nat.le_of_add_le_add_right h5

private theorem charge_gap_hw (WF : ℕ) (k : I → ℕ) (Az : Finset I) :
    G_val WF k Az = (WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (k i) := by
  have hsum : (∑ i ∈ Az, B6402ResidualGap.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : B6402ResidualGap.charge (k i) = (if k i = 1 then (1:ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold B6402ResidualGap.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val; omega

private theorem reg_cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY+2*190*(regular f).card≤regWeight f+1570*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (regDepth f i) (f.k i) 1570≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*190 else 0))
    (gap : G_val f.WF f.k Az≤20971) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(20000:ℤ)*((Az.card:ℤ)-1481386)≤32924470 := by
  classical
  have site (i : I) :
      (2*20000:ℤ)+(if i∈three f then (2*7900:ℤ) else 0)+1570*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := reg_order_at (f.k i) (if i∈regular f then 190 else 0)
      (if i∈three f then 7900 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [regDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg := charge_gap_hw f.WF f.k Az
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) :=
    Finset.sum_congr rfl fun i _ => by unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+2*190*(regular f).card≤
      2*(20000*1481386+190*(regular f).card+7900*(three f).card)-1+1570*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold regWeight at h
    have hpos : 1≤2*(20000*1481386+190*(regular f).card+7900*(three f).card) := by omega
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤20971 := cg ▸ gap
  push_cast at sumL hG ⊢
  nlinarith only [wI,sumL,hG]

private theorem fb_cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY≤fbWeight (three f).card+1570*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (fbDepth f i) (f.k i) 1570≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    (gap : G_val f.WF f.k Az≤20971) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(20000:ℤ)*((Az.card:ℤ)-1481386)≤32924470 := by
  classical
  have site (i : I) :
      (2*20000:ℤ)+(if i∈three f then (2*7900:ℤ) else 0)+1570*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := fb_order_at (f.k i) (if i∈three f then 7900 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [fbDepth] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg := charge_gap_hw f.WF f.k Az
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) :=
    Finset.sum_congr rfl fun i _ => by unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)≤
      2*(20000*1481386+7900*(three f).card)-1+1570*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold fbWeight at h
    have hpos : 1≤2*(20000*1481386+7900*(three f).card) := by omega
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤20971 := cg ▸ gap
  push_cast at sumL hG ⊢
  nlinarith only [wI,sumL,hG]

private theorem labels_reg {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (lowCharge : B6407LabelAlphabet.charge f≤75001) (hpair : count f.k 0+count f.k 1<5000)
    (low : 5544495≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481386≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤4000000000000000000*q := by
  have n3Le : (three f).card ≤ 25000 := by
    have h3f : (three f).card = (B6407LabelAlphabet.forced f).card := by unfold three B6407LabelAlphabet.forced; congr 1
    unfold B6407LabelAlphabet.charge at lowCharge; omega
  have surp := reg_surplus_ready hq f kcap hlo hhi lowCharge hpair low high
  obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := reg_capturing_equation hq f hhi surp
  have qw : weightedSupportDegree Q wY≤67223250219 := reg_cleaned_weight high n3Le wt
  let G := S\E
  have memS {z : K} (hz : z∈G) : z∈S := (Finset.mem_sdiff.mp hz).1
  have notE {z : K} (hz : z∈G) : z∉E := (Finset.mem_sdiff.mp hz).2
  have roots (z : K) (hz : z∈G) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow]; exact agree z (memS hz) i
    exact cap z (P z) (Az z) (notE hz) (deg z (memS hz)) (van z (memS hz)) fit (many z (memS hz)) (forced z (memS hz))
  have deficit (z : K) (hz : z∈G) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(20000:ℤ)*((Az z).card-1481386)≤32924470 :=
    reg_cleaned_deficit kcap (forced z (memS hz)) wt ordQ (gap z (memS hz))
  have gcard : G.card≤3950000000000000000*q := by
    have hqcard := B6410CapSound.priced_labels u₀ u₁ 20000 63520 (2000166420*q) 67223250219 32924470 q
      (3950000000000000000*q) (witnessReg6419 q) hq (price_reg6419 q hq) Q proper qw qcap upper
      G P Az (fun z hz => deg z (memS hz)) roots (fun z hz => many z (memS hz))
      (fun z hz => agree z (memS hz)) (fun z hz => bad z (memS hz)) deficit
    exact_mod_cast hqcard
  have sub : S⊆G∪E := by
    intro z hz
    by_cases hE : z∈E
    · exact Finset.mem_union_right _ hE
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hE⟩)
  have tot := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add gcard exc))
  rcases hq with rfl|rfl <;> omega

private theorem labels_fb {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤25000) (hpair : 5000≤count f.k 0+count f.k 1)
    (low : 5544495≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481386≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤4000000000000000000*q := by
  classical
  have surp := fb_surplus_ready hq f kcap hlo hhi ncap hpair low high
  let H := mixed q f.F; let T := 2000000000*q; let W := fbWeight (three f).card
  have hT : H ≤ T := hhi.trans (Nat.mul_le_mul_right q (by decide))
  have budget := surp; unfold FbSurplus at budget; rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, wt, ordQ, roots⟩ := regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1570) (q := q) (T := T) (H := H) (J := 56509)
    (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (fbDepth f) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 20000 0 7900 1481386 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [fbDepth]) (fun i => by simp) (by simp [W, fbWeight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have wt' : weightedSupportDegree Q wY ≤ fbWeight (three f).card + 1570 * (f.WF - (wY - 1)) := by
    simpa only [Finset.card_empty, mul_zero, add_zero] using wt
  have qw : weightedSupportDegree Q wY ≤ 67223250219 := by
    unfold fbWeight at wt'; norm_num [wY] at wt' ⊢; omega
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 2000166420 * q := by
    have h1 := (zcap j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1570 hhi) T)
    exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)
  have ordQ' (i : I) : resultantOrder (fbDepth f i) (f.k i) 1570 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    simpa only [Finset.notMem_empty, ite_false, add_zero] using ordQ i
  have hroots (z : K) (hz : z ∈ S) : BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow]; exact agree z hz i
    exact roots z (by simp [emp]) (P z) (Az z) (deg z hz) (van z hz) fit (many z hz) (forced z hz)
  have hdef (z : K) (hz : z ∈ S) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (20000 : ℤ) * ((Az z).card - 1481386) ≤ 32924470 :=
    fb_cleaned_deficit kcap (forced z hz) wt' ordQ' (gap z hz)
  have hcard : S.card ≤ 3950000000000000000 * q := by
    have hqcard := B6410CapSound.priced_labels u₀ u₁ 20000 62789 (2000166420 * q) 67223250219 32924470 q
      (3950000000000000000 * q) (witnessFb6419 q) hq (price_fb6419 q hq) Q qn qw (qd.trans (by decide)) upper
      S P Az deg hroots many agree bad hdef
    exact_mod_cast hqcard
  rcases hq with rfl|rfl <;> omega

/-- The regular-boosted high-weight ticket removes `5544495 ≤ f.WF ≤ 5872020` at `64.19`,
locking `WF_CAP = 5,544,494` via `RegBoost` + unboosted fallback. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (lowCharge : B6407LabelAlphabet.charge f≤75001) (low : 5544495≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481386≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤4000000000000000000*q := by
  by_cases hpair : count f.k 0 + count f.k 1 < 5000
  · exact labels_reg hq f kcap hlo hhi lowCharge hpair low high S P Az deg van many agree bad forced gap
  · have ncap : (three f).card ≤ 25000 := by
      have h3f : (three f).card = (B6407LabelAlphabet.forced f).card := by unfold three B6407LabelAlphabet.forced; congr 1
      unfold B6407LabelAlphabet.charge at lowCharge; omega
    exact labels_fb hq f kcap hlo hhi ncap (by omega) low high S P Az deg van many agree bad forced gap

/-- Full scalar list bound for the `64.19` high-weight shell (`5544495 ≤ f.WF ≤ 5872020`). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (lowCharge : B6407LabelAlphabet.charge f ≤ 75001) (low : 5544495 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481386 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 65000 := by
  by_cases hpair : count f.k 0 + count f.k 1 < 5000
  · have surp := reg_surplus_ready (Or.inl rfl) f kcap hlo hhi lowCharge hpair low high
    obtain ⟨Q, E, proper, qcap, exc, upper, _, _, cap⟩ := reg_capturing_equation (Or.inl rfl) f hhi surp
    have hroom : E.card + 2000166420 * 1 < Fintype.card K := by rw [BF64.card_ext3]; omega
    exact ((B6402ScalarEquation.count Q proper (2000166420 * 1) upper E hroom S fun z hz P hP => by
      have hvan : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
      have hfit (i : I) : i ∈ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) ↔
          P.eval (BinaryIRSProfile.domain i) = (linePow u (fun _ => 0) 1 i).eval z := by
        rw [B6407HybridP64.eval_linePow]; simp
      exact cap z P _ hz (deg P hP) hvan hfit (many P hP) (forced P hP)).trans qcap).trans (by decide)
  · have ncap : (three f).card ≤ 25000 := by
      have h3f : (three f).card = (B6407LabelAlphabet.forced f).card := by unfold three B6407LabelAlphabet.forced; congr 1
      unfold B6407LabelAlphabet.charge at lowCharge; omega
    have surp := fb_surplus_ready (Or.inl rfl) f kcap hlo hhi ncap (by omega) low high
    let H := mixed 1 f.F; let W := fbWeight (three f).card
    have hT : H ≤ 2000000000 * 1 := hhi.trans (by decide)
    have budget := surp; unfold FbSurplus at budget; rw [← f.fw] at budget
    obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1570) (q := 1) (T := 2000000000 * 1) (H := H) (J := 56509)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u (fun _ => 0) 1)
      (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (fbDepth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 20000 0 7900 1481386 (by decide) (by decide)
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [fbDepth]) (fun i => by simp) (by simp [W, fbWeight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
    simp only [Fintype.card_fin, zero_mul] at exc
    have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have ht : 2000000000 * 1 + 1570 * H ≤ 2000166420 := by omega
    have hroom : (∅ : Finset K).card + 2000166420 < Fintype.card K := by
      rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
    exact ((B6402ScalarEquation.count Q qn 2000166420 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
      have hvan : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
      exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
        (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
