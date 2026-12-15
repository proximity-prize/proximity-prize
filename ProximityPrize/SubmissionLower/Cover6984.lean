import ProximityPrize.SubmissionLower.AnchorStep6984
import ProximityPrize.SubmissionLower.Finish2398
import ProximityPrize.SubmissionLower.Far6978Geometry

set_option autoImplicit false
set_option Elab.async false

namespace Koala6984.Closing

theorem low_bound : WindowBound 1 2399 274782774821945686 :=
  WindowBound.mono (c := 274782774821945686) Koala6979.Finish14.through2399 (by decide)

/-- The CRT count only needs a large denominator. -/
theorem far_bound : FarBound 274785297578362358 := by
  intro u D M Γ F _ he
  have hi : M.E.natDegree ≤ 34027 :=
    (Nat.le_add_right _ _).trans M.height_bound
  exact (Research6978.Far6978TerminalCount.count M F he hi).trans (by decide)

theorem protocol_of_mid (mid : MidBound 274817969830805980) :
    ProximityPrize.Benchmark.ProtocolClaim 6984 319 1013 :=
  protocol anchor_step low_bound mid far_bound

theorem protocol_of_window (mid : WindowBound 2400 2863 274817969830805980) :
    ProximityPrize.Benchmark.ProtocolClaim 6984 319 1013 :=
  protocol_of_mid (MidBound.of_window mid)

#print axioms protocol_of_mid
end Koala6984.Closing
