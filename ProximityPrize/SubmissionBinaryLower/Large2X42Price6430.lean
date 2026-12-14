import ProximityPrize.SubmissionBinaryLower.Native6407Caps

/-! The direct Large price from the Astra 4 round-three analysis, checked
against the pinned native verifier at agreement 1,479,542. -/
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42

open B6407IntFarkas (CapWitness)

def priceWitness : CapWitness := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 960 3918 4333562723 2104581804 q
      (5001956 * q) (200000000000000000 * q) priceWitness = true := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.BLarge2X42
