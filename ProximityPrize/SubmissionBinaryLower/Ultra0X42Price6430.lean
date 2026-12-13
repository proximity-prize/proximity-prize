import ProximityPrize.SubmissionBinaryLower.Native6407Caps

/-! The direct Large price from the Astra 4 round-three analysis, checked
against the pinned native verifier at agreement 1,479,542. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open B6407IntFarkas (CapWitness)

def priceWitness : CapWitness := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 1086 3916 4378300425 1626868084 q
      (5004826 * q) (200000000000000000 * q) priceWitness = true := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.BUltra0X42
