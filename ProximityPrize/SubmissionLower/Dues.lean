import ProximityPrize.SubmissionLower.CoupledSeed
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def due(u:ℕ):=if u=3 then 10641859809929808 else if u=4 then 51084297392412672 else millionBillion 47
def firstDue(b u:ℕ):=
 if u=4∧b≤6 then 13622601056210688 else
 if u=4∧b=7 then 17028209814047232 else due u
end Aster71.Tests
end
