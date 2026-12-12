import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := if q=1 then ⟨true,597,10270952596,341,228,432824,6061159422,10271161355,0,0⟩ else ⟨true,597,10270952596,341,228,432824,6061159422,20542322710,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13606 51940 54725120747 103776036 q (874160110*q)
      (5299500000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
