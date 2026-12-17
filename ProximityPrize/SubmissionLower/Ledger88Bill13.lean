import ProximityPrize.SubmissionLower.Ledger88Base
import ProximityPrize.SubmissionLower.State88_13
import ProximityPrize.SubmissionLower.Fit95_13
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
private theorem line13_6:Settled 6 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_7:Settled 7 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_8:Settled 8 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_9:Settled 9 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_10:Settled 10 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_11:Settled 11 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_12:Settled 12 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

private theorem line13_13:Settled 13 13:=
  ⟨by decide,Route.direct95 (by decide) 6 30039795564168111 ⟨40,23,6⟩
      Proof08.ack95_13_6__cert 1070 fit95_6_13 (by decide)⟩

theorem bill13 {b:ℕ} (h₁:13 ≤ 3*b) (h₂:b ≤ lastB 13):Settled b 13:=by
  have lo : 5 ≤ b:=by omega
  have hi : b ≤ 13:=h₂
  interval_cases b
  · exact wideP 5 13 (by unfold Budget88; decide)
  · exact line13_6
  · exact line13_7
  · exact line13_8
  · exact line13_9
  · exact line13_10
  · exact line13_11
  · exact line13_12
  · exact line13_13

end
end Koala6979.Solve12
