import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16FlatPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,176,11097409361,420,680,432693,2223969086,11097687173*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 21751 69401 72826927381 37768771 q (2202508447*q)
      (4900000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
theorem budget (q : ℕ) :
    2097152*(106*q)+4900000000000000000*q ≤ 5000000000000000000*q-500000000*q-20000000000*q-2000000000*q := by omega
#print axioms priced
end ProximityPrize.SubmissionBinaryLower.H16FlatPrice6412
