import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,643,10202320920,350,216,432836,6554414643,10202533757*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13606 52888 55794079855 112262598 q (805360612*q)
      (5299500000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
