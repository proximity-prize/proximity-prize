import ProximityPrize.SubmissionLower.Test963SixExcess
import ProximityPrize.SubmissionLower.Test963SixBoost
import ProximityPrize.SubmissionLower.Test963Bentdouble6_9_3
import ProximityPrize.SubmissionLower.Test963Bentmix6_12
import ProximityPrize.SubmissionLower.Test963Bentmix6_13
import ProximityPrize.SubmissionLower.Test963Bentmix6_14
import ProximityPrize.SubmissionLower.Test963Bentmix6_15
import ProximityPrize.SubmissionLower.Test963Bentmix6_16
import ProximityPrize.SubmissionLower.Test963Bentmix6_5
import ProximityPrize.SubmissionLower.Test963Bentmix6_6
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

def schedule (b u : ℕ) :=
  Bill b u (middle b u) (primary.price u) ∧
  (middle b u = income b u ∨ Bill b u (income b u) (middle b u)) ∧
  (u=5 → graphI b u (income b u) (decide (b≤14))) ∧
  Below b u (220+b) (95+u) (income b u)
theorem priced5 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 19) : schedule b 5 := by
  interval_cases b
  · exact ⟨bill_first5x2,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x3,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x4,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x5,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x6,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x8,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x9,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x10,Or.inr bill_first5x10more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x11,Or.inr bill_first5x11more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x12,Or.inr bill_first5x12more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x13,Or.inr bill_first5x13more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x14,Or.inr bill_first5x14more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x16,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first5x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
theorem priced6 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 21) : schedule b 6 := by
  interval_cases b
  · exact ⟨bill_first6x2,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x3,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x4,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x5,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x6,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x8,Or.inr bill_first6x8more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x9,Or.inr bill_first6x9more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x10,Or.inr bill_first6x10more,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x11,Or.inr bill_step11,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x12,Or.inr bill_step12,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x13,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x14,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x16,Or.inr bill_step16,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x20,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first6x21,Or.inl rfl,by decide +kernel,by decide +kernel⟩
theorem priced7 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 24) : schedule b 7 := by
  interval_cases b
  · exact ⟨bill_first7x3,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x4,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x5,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x6,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x8,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x9,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x10,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x11,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x12,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x13,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x14,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x16,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x20,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x21,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x22,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x23,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first7x24,Or.inl rfl,by decide +kernel,by decide +kernel⟩
theorem priced8 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 26) : schedule b 8 := by
  interval_cases b
  · exact ⟨bill_first8x3,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x4,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x5,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x6,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x8,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x9,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x10,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x11,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x12,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x13,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x14,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x16,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x20,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x21,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x22,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x23,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x24,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x25,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first8x26,Or.inl rfl,by decide +kernel,by decide +kernel⟩
theorem priced9 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 28) : schedule b 9 := by
  interval_cases b
  · exact ⟨bill_first9x3,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x4,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x5,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x6,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x8,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x9,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x10,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x11,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x12,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x13,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x14,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x16,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x20,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x21,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x22,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x23,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x24,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x25,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x26,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x27,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first9x28,Or.inl rfl,by decide +kernel,by decide +kernel⟩
theorem priced10 {b : ℕ} (hl : 4 ≤ b) (hu : b ≤ 26) : schedule b 10 := by
  interval_cases b
  · exact ⟨bill_first10x4,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x5,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x6,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x8,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x9,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x10,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x11,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x12,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x13,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x14,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x16,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x20,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x21,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x22,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x23,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x24,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x25,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first10x26,Or.inl rfl,by decide +kernel,by decide +kernel⟩
theorem priced11 {b : ℕ} (hl : 7 ≤ b) (hu : b ≤ 21) : schedule b 11 := by
  interval_cases b
  · exact ⟨bill_first11x7,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x8,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x9,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x10,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x11,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x12,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x13,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x14,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x15,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x16,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x17,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x18,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x19,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x20,Or.inl rfl,by decide +kernel,by decide +kernel⟩
  · exact ⟨bill_first11x21,Or.inl rfl,by decide +kernel,by decide +kernel⟩

def insured (b u : ℕ) :=
  (u=5 ∧ 2≤b ∧ b≤19) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤24) ∨
  (u=8 ∧ 3≤b ∧ b≤26) ∨
  (u=9 ∧ 3≤b ∧ b≤28) ∨
  (u=10 ∧ 4≤b ∧ b≤26) ∨
  (u=11 ∧ 7≤b ∧ b≤21)
theorem priced {b u : ℕ} (hg : insured b u) : schedule b u := by
  rcases hg with ⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩
  · exact priced5 hl hh
  · exact priced6 hl hh
  · exact priced7 hl hh
  · exact priced8 hl hh
  · exact priced9 hl hh
  · exact priced10 hl hh
  · exact priced11 hl hh
theorem priced_base {b u : ℕ} (hg : narrow b u) : schedule b u := by
  apply priced
  unfold insured
  unfold narrow at hg
  omega
end Aster71.Tests
end
