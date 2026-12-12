import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := if q=1 then ⟨true,631,11905727639,300,213,432839,6455470871,11905940530,0,0⟩ else ⟨true,631,11905727639,300,213,432839,6455470871,23811881060,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13608 52923 55808292483 110561598 q (860360612*q)
      (5559000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
