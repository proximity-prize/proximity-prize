import ProximityPrize.SubmissionLower.MiddleWindow7014W17P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W17P1

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win17 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w17 : AllBranches20 win17 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win17] at hd hw
  by_cases hw36 : w ≤ 36
  · refine ⟨⟨0,148,0,36,0,false⟩, ?_, cell17_0⟩
    simp [contains20] <;> omega
  by_cases hd118 : d ≤ 118
  · refine ⟨⟨19,118,37,48,0,false⟩, ?_, cell17_1⟩
    simp [contains20] <;> omega
  refine ⟨⟨119,148,37,48,0,true⟩, ?_, cell17_2⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
