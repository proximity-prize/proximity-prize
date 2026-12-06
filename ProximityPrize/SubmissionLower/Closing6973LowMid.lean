import ProximityPrize.SubmissionLower.Band73_Bridge

/-!
# `Closing6973LowMid` — 69.73 from the low band and the middle window only (C22)

Tiling at `A = 179701`, `H = 33813`:

| window | heights | status |
|---|---|---|
| low    | `[1, 2270]`     | proved (`low_window_2270`, `MasterBridge6973C2270`) |
| low band | `[2271, 2291]` | **hypothesis** `WindowBound 2271 2291 (windowBudget 2271)` (C21) |
| upper band | `[2292, 2371]` | proved (`band73_window`, `Band73_Bridge`) |
| middle | `[2372, 2622]`  | **hypothesis** `MiddleWindow2372_2622` (C9) |
| far    | `[2623, 33813]` | proved (`MasterBridge6973`) |
-/

namespace Koala6973.Closing

open ProximityPrize.Benchmark

/-- **69.73 from exactly two open windows**: the low band `[2271, 2291]` and the middle window
`[2372, 2622]`. -/
theorem protocol_of_lowband_middle
    (hLow : WindowBound 2271 2291 (windowBudget 2271))
    (hMid : MiddleWindow2372_2622) :
    ProtocolClaim 6973 423 1345 := by
  refine protocol_of_bands_middle_2270 (bandCover2271_of_two_windows 2292 ?_ ?_) hMid
  · have e : ((2292 : ℕ) : ℤ) - 1 = 2291 := by norm_num
    rw [e]; exact hLow
  · have e : ((2292 : ℕ) : ℤ) = 2292 := by norm_num
    rw [e]; exact band73_window

end Koala6973.Closing

#print axioms Koala6973.Closing.protocol_of_lowband_middle
