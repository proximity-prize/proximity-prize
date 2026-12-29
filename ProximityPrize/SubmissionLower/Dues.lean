import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def due (u : ℕ) := if u=3 then 10613732879063892 else if u=4 then 50949282854128128 else millionBillion 47
def firstDue (b u : ℕ) :=
  if u = 4 ∧ b ≤ 6 then 13586596988952512 else
  if u = 4 ∧ b = 7 then 16983204794877568 else due u
end Aster71.Tests
end
