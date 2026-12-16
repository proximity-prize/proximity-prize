import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- The numerical functions for both residue charts in the first window. -/
set_option autoImplicit false
set_option Elab.async false
namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

def poleFee (C : ℕ) : ℕ :=
  if C = 10297 then 421632364775178606 else 574081136563112854

def fullSum (C : ℕ) : ℕ :=
  ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k) + 1),
    ∑ i ∈ range (6790-k), ∑ n ∈ Icc (k+i) (6789+C-i),
      (9047-(k+i) + 2*(c+(n-(6789+C-(k+i)))-min k 1129))

def trimSum (C : ℕ) : ℕ :=
  ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k) + 1),
    ∑ q ∈ Icc (min 6789 (10480-2*k)+1) 6789,
      ((C+1)*(k+c+6789-q)+(q-k)*(q-k+1)/2)

end Koala6971.TrimBank.Window2421.Fees
