import ProximityPrize.SubmissionLower.Arc037
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def due (u : ℕ) := if u=3 then millionBillion 10 else if u=4 then 47700000000000000 else millionBillion 47
end Aster71.Tests
end
