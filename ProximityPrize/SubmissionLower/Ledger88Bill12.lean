import ProximityPrize.SubmissionLower.Ledger88Base
import ProximityPrize.SubmissionLower.State88_12
import ProximityPrize.SubmissionLower.Fit95_12
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
private theorem line12_5:Settled 5 12:=
  ⟨by decide,Route.direct95 (by decide) 5 200898562982014602 ⟨52,34,10⟩
      Proof08.ack95_12_5__cert 1160 fit95_5_12 (by decide)⟩

private theorem line12_6:Settled 6 12:=
  ⟨by decide,Route.direct95 (by decide) 6 74290879685708264 ⟨50,34,10⟩
      Proof08.ack95_12_6__cert 1160 fit95_6_12 (by decide)⟩

private theorem line12_7:Settled 7 12:=
  ⟨by decide,Route.direct95 (by decide) 6 74290879685708264 ⟨50,34,10⟩
      Proof08.ack95_12_6__cert 1160 fit95_6_12 (by decide)⟩

private theorem line12_8:Settled 8 12:=
  ⟨by decide,Route.direct95 (by decide) 6 74290879685708264 ⟨50,34,10⟩
      Proof08.ack95_12_6__cert 1160 fit95_6_12 (by decide)⟩

private theorem line12_9:Settled 9 12:=
  ⟨by decide,Route.direct95 (by decide) 6 74290879685708264 ⟨50,34,10⟩
      Proof08.ack95_12_6__cert 1160 fit95_6_12 (by decide)⟩

private theorem line12_10:Settled 10 12:=
  ⟨by decide,Route.direct95 (by decide) 6 74290879685708264 ⟨50,34,10⟩
      Proof08.ack95_12_6__cert 1160 fit95_6_12 (by decide)⟩

private theorem line12_11:Settled 11 12:=
  ⟨by decide,Route.direct95 (by decide) 6 74290879685708264 ⟨50,34,10⟩
      Proof08.ack95_12_6__cert 1160 fit95_6_12 (by decide)⟩

private theorem line12_12:Settled 12 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_13:Settled 13 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_14:Settled 14 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_15:Settled 15 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_16:Settled 16 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_17:Settled 17 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_18:Settled 18 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_19:Settled 19 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

private theorem line12_20:Settled 20 12:=
  ⟨by decide,Route.direct95 (by decide) 12 14729053927798705 ⟨60,15,2⟩
      Proof08.ack95_12_12__cert 1160 fit95_12_12 (by decide)⟩

theorem bill12 {b:ℕ} (h₁:12 ≤ 3*b) (h₂:b ≤ lastB 12):Settled b 12:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 20:=h₂
  interval_cases b
  · exact wideP 4 12 (by unfold Budget88; decide)
  · exact line12_5
  · exact line12_6
  · exact line12_7
  · exact line12_8
  · exact line12_9
  · exact line12_10
  · exact line12_11
  · exact line12_12
  · exact line12_13
  · exact line12_14
  · exact line12_15
  · exact line12_16
  · exact line12_17
  · exact line12_18
  · exact line12_19
  · exact line12_20

end
end Koala6979.Solve12
