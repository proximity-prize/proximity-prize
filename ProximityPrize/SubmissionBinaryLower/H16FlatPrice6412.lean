import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16FlatPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := ⟨true,219,10376894510,450,560,432251,2226208350,10377172840*q,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 21751 69279 72962605691 37768771 q (2202490906*q)
      (4950000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
theorem budget (q : ℕ) :
    2097152*(106*q)+4950000000000000000*q ≤ 5000000000000000000*q-500000000*q-20000000000*q-2000000000*q := by omega
end ProximityPrize.SubmissionBinaryLower.H16FlatPrice6412
