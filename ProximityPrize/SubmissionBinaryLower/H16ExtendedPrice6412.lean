import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16ExtendedPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,333,8982481501,420,385,432988,4183603792,8982706368*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 14664 55980 58947672523 71511110 q (1170984230*q)
      (4900000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
theorem budget (q : ℕ) :
    2097152*(106*q)+4900000000000000000*q ≤ 5000000000000000000*q-500000000*q-20000000000*q-2000000000*q := by omega
#print axioms priced
end ProximityPrize.SubmissionBinaryLower.H16ExtendedPrice6412
