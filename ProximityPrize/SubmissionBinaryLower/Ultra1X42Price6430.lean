import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42
open B6407IntFarkas (CapWitness)
def priceWitness:CapWitness:=⟨false,0,0,0,0,0,0,0,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 1632 5324 6000000000 1600000000 q
      (9096306*q) (495000000000000000*q) priceWitness=true:=by
  rcases hq with rfl | rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.BUltra1X42
