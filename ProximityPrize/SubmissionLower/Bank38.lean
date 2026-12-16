import ProximityPrize.SubmissionLower.SoundAll
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Numbers38

open Koala6971.Order2
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB

section ComputableMoments6974

private def sumPow2S (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2S f a d + sumPow2S f (a + 2 ^ d) d

private theorem sumPow2S_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2S f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2S]
  | succ d ih =>
    intro a
    rw [sumPow2S, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]

private def sumRangeS (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeS f n + f n

private theorem sumRangeS_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeS f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeS, ih, Finset.sum_range_succ]

theorem sumSlots2_52_14 : sumSlots2 52 14 = 2944 := by
  have h1 : sumSlots2 52 14 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r) (min 14 (2 * q) + 1)) 53 := by
    rw [sumRangeS_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_52_14 : sumOrd2 52 14 = 26376 := by
  have h1 : sumOrd2 52 14 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 14 (2 * q) + 1)) 53 := by
    rw [sumRangeS_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_52_14 : sumDeg2 52 14 = 86512 := by
  have h1 : sumDeg2 52 14 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 14 (2 * q) + 1)) 53 := by
    rw [sumRangeS_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem peel_38 : peelLB 2 38 52 14 = 33760 := by
  rw [peelLB_2_eq_fast]
  decide +kernel
end ComputableMoments6974
end Koala6980.Numbers38

namespace Koala6980.Filtration
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
def src38 : Source := ⟨38, 52, 14, 2944, 26376, 86512, 1146064, 33760⟩
theorem ok38 : Sound src38 :=
  ⟨Koala6980.Numbers38.sumSlots2_52_14, Koala6980.Numbers38.sumOrd2_52_14,
    Koala6980.Numbers38.sumDeg2_52_14, by decide +kernel, Koala6980.Numbers38.peel_38, by decide, by decide⟩

def srcPlus (m : ℕ) : Source := if m = 38 then src38 else srcAny m
theorem okPlus (m : ℕ) : Sound (srcPlus m) := by
  unfold srcPlus
  split
  · exact ok38
  · exact okAny m
#print axioms okPlus
end Koala6980.Filtration
