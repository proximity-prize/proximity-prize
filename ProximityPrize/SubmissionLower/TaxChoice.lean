import ProximityPrize.SubmissionLower.TaxPack0
import ProximityPrize.SubmissionLower.TaxPack1
import ProximityPrize.SubmissionLower.TaxPack2
import ProximityPrize.SubmissionLower.TaxPack3
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

def taxAt : ℕ → Third
  | 0 => pickfinalTax0
  | 1 => pickfinalTax1
  | 2 => pickfinalTax2
  | 3 => pickfinalTax3
  | 4 => pickfinalTax4
  | 5 => pickfinalTax5
  | 6 => pickfinalTax6
  | 7 => pickfinalTax7
  | 8 => pickfinalTax8
  | 9 => pickfinalTax9
  | 10 => pickfinalTax10
  | 11 => pickfinalTax11
  | _ => pickfinalTax12

def finalPath (xs : List ℕ) (e v : ℕ) : Third :=
  taxAt (((xs[v-3]?.getD 0)/16^(e-1))%16)

def Funded (b u : ℕ) : Prop :=
  ∃ n, CompactBill b u n (primary.price u) ∧
    ((u=5 ∧ b≤14 ∨ n=income b u) ∧ (u=5 → graphI b u n (decide (b≤14))) ∧
      Below b u (229+b) (98+u) (income b u))

end Aster71.Tests
end
