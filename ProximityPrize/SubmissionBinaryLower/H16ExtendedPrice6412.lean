import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16ExtendedPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,443,9621020345,400,300,432832,4497237925,9621249728*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 14664 56994 60131518463 76879686 q (1100388596*q)
      (4950000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
theorem budget (q : ℕ) :
    2097152*(106*q)+4950000000000000000*q ≤ 5000000000000000000*q-500000000*q-20000000000*q-2000000000*q := by omega
end ProximityPrize.SubmissionBinaryLower.H16ExtendedPrice6412
