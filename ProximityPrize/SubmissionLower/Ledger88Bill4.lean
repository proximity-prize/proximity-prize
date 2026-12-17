import ProximityPrize.SubmissionLower.Ledger88Base
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
theorem bill4 {b:ℕ} (h₁:4 ≤ 3*b) (h₂:b ≤ lastB 4):Settled b 4:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 45:=h₂
  interval_cases b
  · exact wideP 2 4 (by unfold Budget88; decide)
  · exact wideP 3 4 (by unfold Budget88; decide)
  · exact wideP 4 4 (by unfold Budget88; decide)
  · exact wideP 5 4 (by unfold Budget88; decide)
  · exact wideP 6 4 (by unfold Budget88; decide)
  · exact wideP 7 4 (by unfold Budget88; decide)
  · exact wideP 8 4 (by unfold Budget88; decide)
  · exact wideP 9 4 (by unfold Budget88; decide)
  · exact wideP 10 4 (by unfold Budget88; decide)
  · exact wideP 11 4 (by unfold Budget88; decide)
  · exact wideP 12 4 (by unfold Budget88; decide)
  · exact wideP 13 4 (by unfold Budget88; decide)
  · exact wideP 14 4 (by unfold Budget88; decide)
  · exact wideP 15 4 (by unfold Budget88; decide)
  · exact wideP 16 4 (by unfold Budget88; decide)
  · exact wideP 17 4 (by unfold Budget88; decide)
  · exact wideP 18 4 (by unfold Budget88; decide)
  · exact wideP 19 4 (by unfold Budget88; decide)
  · exact wideP 20 4 (by unfold Budget88; decide)
  · exact wideP 21 4 (by unfold Budget88; decide)
  · exact wideP 22 4 (by unfold Budget88; decide)
  · exact wideP 23 4 (by unfold Budget88; decide)
  · exact wideP 24 4 (by unfold Budget88; decide)
  · exact wideP 25 4 (by unfold Budget88; decide)
  · exact wideP 26 4 (by unfold Budget88; decide)
  · exact wideP 27 4 (by unfold Budget88; decide)
  · exact wideP 28 4 (by unfold Budget88; decide)
  · exact wideP 29 4 (by unfold Budget88; decide)
  · exact wideP 30 4 (by unfold Budget88; decide)
  · exact wideP 31 4 (by unfold Budget88; decide)
  · exact wideP 32 4 (by unfold Budget88; decide)
  · exact wideP 33 4 (by unfold Budget88; decide)
  · exact wideP 34 4 (by unfold Budget88; decide)
  · exact wideP 35 4 (by unfold Budget88; decide)
  · exact wideP 36 4 (by unfold Budget88; decide)
  · exact wideP 37 4 (by unfold Budget88; decide)
  · exact wideP 38 4 (by unfold Budget88; decide)
  · exact wideP 39 4 (by unfold Budget88; decide)
  · exact wideP 40 4 (by unfold Budget88; decide)
  · exact wideP 41 4 (by unfold Budget88; decide)
  · exact wideP 42 4 (by unfold Budget88; decide)
  · exact wideP 43 4 (by unfold Budget88; decide)
  · exact wideP 44 4 (by unfold Budget88; decide)
  · exact wideP 45 4 (by unfold Budget88; decide)

end
end Koala6979.Solve12
