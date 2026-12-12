import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16ExtendedPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := if q=1 then ⟨true,412,9705770408,389,317,432735,4186029857,9705995448,0,0⟩ else ⟨true,412,9705770408,389,317,432735,4186029857,19411990896,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 14664 55980 58992920851 71511110 q (1170984230*q)
      (4950000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
theorem budget (q : ℕ) :
    2097152*(106*q)+4950000000000000000*q ≤ 5000000000000000000*q-500000000*q-20000000000*q-2000000000*q := by omega
end ProximityPrize.SubmissionBinaryLower.H16ExtendedPrice6412
