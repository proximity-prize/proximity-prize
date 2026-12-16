import ProximityPrize.SubmissionLower.PriceO2
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Numbers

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

theorem sumSlots2_59_16 : sumSlots2 59 16 = 4212 := by
  have h1 : sumSlots2 59 16 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r) (min 16 (2 * q) + 1)) 60 := by
    rw [sumRangeS_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_59_16 : sumOrd2 59 16 = 43224 := by
  have h1 : sumOrd2 59 16 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 16 (2 * q) + 1)) 60 := by
    rw [sumRangeS_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_59_16 : sumDeg2 59 16 = 140562 := by
  have h1 : sumDeg2 59 16 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 16 (2 * q) + 1)) 60 := by
    rw [sumRangeS_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem peel_43 : peelLB 2 43 59 16 = 54270 := by
  rw [peelLB_2_eq_fast]
  decide +kernel
end ComputableMoments6974
end Koala6980.Numbers

namespace Koala6980.Filtration
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
def src43 : Source := ⟨43, 59, 16, 4212, 43224, 140562, 4391196, 54270⟩
theorem ok43 : Sound src43 :=
  ⟨Koala6980.Numbers.sumSlots2_59_16, Koala6980.Numbers.sumOrd2_59_16,
    Koala6980.Numbers.sumDeg2_59_16, by decide +kernel, Koala6980.Numbers.peel_43, by decide, by decide⟩
def src56 : Source := ⟨56, 77, 21, 8910, 120362, 388366, 15756235, 148302⟩
theorem ok56 : Sound src56 :=
  ⟨Koala6978.Order2Small.sumSlots2_77_21, Koala6978.Order2Small.sumOrd2_77_21,
    Koala6978.Order2Small.sumDeg2_77_21, by decide +kernel, peelLB_56_77_21, by decide, by decide⟩
def src68 : Source := ⟨68, 93, 25, 14833, 239239, 779688, 38234469, 301847⟩
theorem ok68 : Sound src68 :=
  ⟨Koala6978.Order2Small.sumSlots2_93_25, Koala6978.Order2Small.sumOrd2_93_25,
    Koala6978.Order2Small.sumDeg2_93_25, by decide +kernel, peelLB_68_93_25, by decide, by decide⟩
def src78 : Source := ⟨78, 107, 29, 22440, 420520, 1358440, 76391044, 520200⟩
theorem ok78 : Sound src78 :=
  ⟨Koala6978.Order2Small.sumSlots2_107_29, Koala6978.Order2Small.sumOrd2_107_29,
    Koala6978.Order2Small.sumDeg2_107_29, by decide +kernel, peelLB_78_107_29, by decide, by decide⟩

def srcAny : ℕ → Source
  | 41 => src41
  | 43 => src43
  | 44 => src44
  | 49 => src49
  | 53 => src53
  | 56 => src56
  | 68 => src68
  | 78 => src78
  | _ => src60

theorem okAny (m : ℕ) : Sound (srcAny m) := by
  unfold srcAny
  split
  · exact ok41
  · exact ok43
  · exact ok44
  · exact ok49
  · exact ok53
  · exact ok56
  · exact ok68
  · exact ok78
  · exact ok60

theorem widthAny (m : ℕ) : (srcAny m).b * (131071-2407) < (srcAny m).m * 179526 := by
  unfold srcAny
  split <;> decide

#print axioms okAny
#print axioms widthAny
end Koala6980.Filtration
