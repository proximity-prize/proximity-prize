import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows

/-! The direct Large price from the Astra 4 round-three analysis, checked
against the pinned native verifier at agreement 1,478,981. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42

open B6407IntFarkas (CapWitness)

def priceWitness : CapWitness := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 1632 5296 5870319675 1406753196 q
      (9147052 * q) (495000000000000000 * q) priceWitness = true := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.BUltra1X42
