import ProximityPrize.SubmissionLower.Seal10Escape
import ProximityPrize.SubmissionLower.Solve09Rank
set_option Elab.async false
open Koala6971.Order2.Seal83
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Order2SmallSeal83

open Koala6971.Order2

section ComputableMoments6974

private def sumPow2Mid (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2Mid f a d + sumPow2Mid f (a + 2 ^ d) d

private theorem sumPow2Mid_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2Mid f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2Mid]
  | succ d ih =>
    intro a
    rw [sumPow2Mid, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]

private def sumRangeMid (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeMid f n + f n

private theorem sumRangeMid_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeMid f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeMid, ih, Finset.sum_range_succ]

-- 90 = 64 + 16 + 8 + 2
private def sum90Mid (f : ℕ → ℕ) : ℕ :=
  sumPow2Mid f 0 6 + sumPow2Mid f 64 4 + sumPow2Mid f 80 3 + sumPow2Mid f 88 1

private theorem sum90Mid_eq (f : ℕ → ℕ) :
    sum90Mid f = ∑ q ∈ Finset.range 90, f q := by
  unfold sum90Mid
  rw [sumPow2Mid_eq, sumPow2Mid_eq, sumPow2Mid_eq, sumPow2Mid_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 16, f (64 + j)) +
      (∑ j ∈ Finset.range 8, f (80 + j)) + (∑ j ∈ Finset.range 2, f (88 + j)) =
    ∑ q ∈ Finset.range (64 + (16 + (8 + 2))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

/-! #### Exact Moments for `(m = 65, B = 89, J = 25)` -/

theorem sumSlots2_89_25 : sumSlots2 89 25 = 14105 := by
  have h1 : sumSlots2 89 25 =
      sum90Mid (fun q => sumRangeMid (fun r => slotCount2 q r) (min 25 (2 * q) + 1)) := by
    rw [sum90Mid_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeMid_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_89_25 : sumOrd2 89 25 = 227227 := by
  have h1 : sumOrd2 89 25 =
      sum90Mid (fun q => sumRangeMid (fun r => slotCount2 q r * r) (min 25 (2 * q) + 1)) := by
    rw [sum90Mid_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeMid_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_89_25 : sumDeg2 89 25 = 713076 := by
  have h1 : sumDeg2 89 25 =
      sum90Mid (fun q => sumRangeMid (fun r => slotCount2 q r * q) (min 25 (2 * q) + 1)) := by
    rw [sum90Mid_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeMid_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_89_25 : poleMoment2 89 25 = 41675816 := by
  have h1 : poleMoment2 89 25 =
      sum90Mid (fun q => (89 + 25 - q) * (89 - q) *
        sumRangeMid (fun r => slotCount2 q r) (min 25 (2 * q) + 1)) := by
    rw [sum90Mid_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeMid_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_89_25 : sumJetBC2 89 25 = 170807 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 89 25 =
      sum90Mid (fun q => sumRangeMid (fun e2 =>
        sumRangeMid (fun e1 => e1 + e2) (min (q - e2) (25 - 2 * e2) + 1)) (min q 12 + 1)) := by
    rw [sum90Mid_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeMid_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeMid_eq]
  rw [h1]; decide +kernel

end ComputableMoments6974
end Koala6978.Order2SmallSeal83

namespace Koala6979.Solve09
set_option maxHeartbeats 16000000 in
theorem rankCap_65_89_25 : rankCap 65 89 25 = 272090 := by
  decide +kernel
end Koala6979.Solve09
