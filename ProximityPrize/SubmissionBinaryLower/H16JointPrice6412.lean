import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := if q=1 then ⟨true,645,11912158905,300,209,432762,6654446300,11912371911,0,0⟩ else ⟨true,645,11912158905,300,209,432762,6654446300,23824743822,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 13612 52923 55838442155 113963598 q (860360612*q)
      (5739000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.H16JointPrice6412
