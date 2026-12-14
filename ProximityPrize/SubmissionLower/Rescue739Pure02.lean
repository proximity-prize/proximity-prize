import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Rescue739Pure00
import ProximityPrize.SubmissionLower.Rescue739Pure01

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Low48BentSupport
open K1_13
open Low48BentLattice

def graph (p : Shape) : Cap := (⟨max p.b (p.j + 1), p.j + 1, p.t + 1⟩, 1)

def lifted (p : Shape) (k : ℕ) : Cap :=
  (⟨1 + k * (p.b - 1), 4 + k * (p.j - 2), 2 + k * p.t⟩, min (1 + k) ((2 + k * p.t) / 2))

end Low48BentSupport
