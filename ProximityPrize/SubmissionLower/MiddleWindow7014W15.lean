import ProximityPrize.SubmissionLower.MiddleWindow7014W15P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W15P1

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win15 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w15 : AllBranches20 win15 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win15] at hd hw
  by_cases hw36 : w ≤ 36
  · refine ⟨⟨0,148,0,36,0,false⟩, ?_, cell15_0⟩
    simp [contains20] <;> omega
  by_cases hd121 : d ≤ 121
  · refine ⟨⟨19,121,37,48,0,false⟩, ?_, cell15_1⟩
    simp [contains20] <;> omega
  refine ⟨⟨122,148,37,48,0,true⟩, ?_, cell15_2⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
