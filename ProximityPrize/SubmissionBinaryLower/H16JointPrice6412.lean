import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,397,10598421548,330,320,433053,4991538576,10598630014*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13606 51940 54648251479 85424836 q (1061479088*q)
      (5299500000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
#print axioms priced
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
