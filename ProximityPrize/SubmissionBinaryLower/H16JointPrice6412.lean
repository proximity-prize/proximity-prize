import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,604,10200547328,350,227,432905,6157841808,10200760128*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13606 52923 55784398015 105458598 q (860360612*q)
      (5299500000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
