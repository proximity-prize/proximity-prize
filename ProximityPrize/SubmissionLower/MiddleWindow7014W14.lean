import ProximityPrize.SubmissionLower.MiddleWindow7014W14P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W14P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W14P2

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win14 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w14 : AllBranches20 win14 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win14] at hd hw
  by_cases hw37 : w ≤ 37
  · refine ⟨⟨0,171,0,37,0,false⟩, ?_, cell14_0⟩
    simp [contains20] <;> omega
  by_cases hw45 : w ≤ 45
  · by_cases hd157 : d ≤ 157
    · refine ⟨⟨19,157,38,45,0,false⟩, ?_, cell14_1⟩
      simp [contains20] <;> omega
    refine ⟨⟨158,171,38,45,0,true⟩, ?_, cell14_2⟩
    simp [contains20] <;> omega
  by_cases hd118 : d ≤ 118
  · refine ⟨⟨23,118,46,55,0,false⟩, ?_, cell14_3⟩
    simp [contains20] <;> omega
  by_cases hd144 : d ≤ 144
  · refine ⟨⟨119,144,46,55,0,true⟩, ?_, cell14_4⟩
    simp [contains20] <;> omega
  refine ⟨⟨145,171,46,55,0,true⟩, ?_, cell14_5⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
