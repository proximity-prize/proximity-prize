import ProximityPrize.SubmissionLower.MiddleWindow7014W16P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W16P1

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win16 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w16 : AllBranches20 win16 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win16] at hd hw
  by_cases hw42 : w ≤ 42
  · refine ⟨⟨0,148,0,42,0,false⟩, ?_, cell16_0⟩
    simp [contains20] <;> omega
  by_cases hd138 : d ≤ 138
  · refine ⟨⟨22,138,43,48,0,false⟩, ?_, cell16_1⟩
    simp [contains20] <;> omega
  refine ⟨⟨139,148,43,48,0,true⟩, ?_, cell16_2⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
