import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def due (u : ℕ) := if u=3 then 10590000000000000 else if u=4 then 50810000000000000 else millionBillion 47
def firstDue (b u : ℕ) :=
  if u = 4 ∧ b ≤ 6 then 13560000000000000 else
  if u = 4 ∧ b = 7 then 16950000000000000 else due u
end Aster71.Tests
end
