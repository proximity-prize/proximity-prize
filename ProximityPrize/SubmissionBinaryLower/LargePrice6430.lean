import ProximityPrize.SubmissionBinaryLower.Native6407Caps

/-! The direct Large price from the Astra 4 round-three analysis, checked
against the pinned native verifier at agreement 1,479,943. -/
namespace ProximityPrize.SubmissionBinaryLower.B6430Large

open B6407IntFarkas (CapWitness)

def priceWitness : CapWitness := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 1851 6030 6612176895 1550412990 q
      (3218696 * q) (200000000000000000 * q) priceWitness = true := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6430Large
