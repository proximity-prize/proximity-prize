import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.Beta9bTwo69

set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay9b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:A+4*R≤W-4):
 Rate.paid marked70 4298900 W n0 n1 v den E i m:=by
 rcases (show l=1∨l=2 by omega) with h₁|h₂
 ·exact pay9b1 b invoice level h₁ infty
 exact pay9b2 b invoice level h₂ infty
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
