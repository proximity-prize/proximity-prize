import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.H16FlatPrice6412
def price (q : ℕ) : B6407IntFarkas.CapWitness := if q=1 then ⟨true,219,9334742320,500,567,432404,2225430692,9335020517,0,0⟩ else ⟨true,219,9334742320,500,567,432404,2225430692,18670041034,0,0⟩
theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 21751 69354 72927857441 37768771 q (2202508447*q)
      (4960000000000000000*q) (price q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel
theorem budget (q : ℕ) :
    2097152*(106*q)+4960000000000000000*q ≤ 5000000000000000000*q-500000000*q-20000000000*q-2000000000*q := by omega
end ProximityPrize.SubmissionBinaryLower.H16FlatPrice6412
