import ProximityPrize.SubmissionLower.MiddleWindow7014W13P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W13P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W13P2

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win13 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w13 : AllBranches20 win13 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win13] at hd hw
  by_cases hw35 : w ≤ 35
  · refine ⟨⟨0,170,0,35,0,false⟩, ?_, cell13_0⟩
    simp [contains20] <;> omega
  by_cases hw41 : w ≤ 41
  · refine ⟨⟨18,170,36,41,0,false⟩, ?_, cell13_1⟩
    simp [contains20] <;> omega
  by_cases hw48 : w ≤ 48
  · by_cases hd134 : d ≤ 134
    · refine ⟨⟨21,134,42,48,0,false⟩, ?_, cell13_2⟩
      simp [contains20] <;> omega
    refine ⟨⟨135,170,42,48,0,true⟩, ?_, cell13_3⟩
    simp [contains20] <;> omega
  by_cases hd113 : d ≤ 113
  · refine ⟨⟨25,113,49,55,0,false⟩, ?_, cell13_4⟩
    simp [contains20] <;> omega
  refine ⟨⟨114,170,49,55,0,true⟩, ?_, cell13_5⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
