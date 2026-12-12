import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,762,10533934578,350,189,432702,7762294749,10534154333*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13606 54600 57607593791 132996200 q (682402800*q)
      (5299500000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
