import ProximityPrize.SubmissionLower.Closing6973LowMid
import ProximityPrize.SubmissionLower.Band73L_Bridge

/-!
# `Closing6973Middle` — 69.73 from the middle window only (C22)

Low `[1, 2270]`, low band `[2271, 2291]` (`band73L_window`, C21), upper band `[2292, 2371]`
(`band73_window`, C14) and far `[2623, 33813]` are proved; the only hypothesis left is the middle
window `[2372, 2622]` (C9).
-/

namespace Koala6973.Closing

open ProximityPrize.Benchmark

/-- **69.73 from the middle window `[2372, 2622]` alone.** -/
theorem protocol_of_middle (hMid : MiddleWindow2372_2622) : ProtocolClaim 6973 423 1345 :=
  protocol_of_lowband_middle band73L_window hMid

end Koala6973.Closing

#print axioms Koala6973.Closing.protocol_of_middle
