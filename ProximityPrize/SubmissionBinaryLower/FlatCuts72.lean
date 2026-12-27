import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60

/-- Finite place restrictions for the differentiated quotient.
The three orders come from the two summands and their sum. -/
def FlatCuts72 (i r e w g a z u D χ : ℤ) : Prop :=
 ∃ xx y₀:ℤ, 0≤xx ∧ 2*xx≤r+i ∧ 0≤y₀ ∧ y₀≤1 ∧
  χ%2=0 ∧ -xx-1≤χ ∧ (0<xx → xx<g → xx%2=1 → χ= -xx-1) ∧
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds ∧ D+u≤χ+g) ∨ (χ+g=D+u ∧ D+u≤ds) ∨ (χ+g=ds ∧ ds≤D+u))

end ProximityPrize.SubmissionBinaryLower.T60
