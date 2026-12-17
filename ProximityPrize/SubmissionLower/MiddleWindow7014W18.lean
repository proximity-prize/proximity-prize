import ProximityPrize.SubmissionLower.MiddleWindow7014W18P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W18P1

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win18 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w18 : AllBranches20 win18 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win18] at hd hw
  by_cases hw34 : w ≤ 34
  · refine ⟨⟨0,147,0,34,0,false⟩, ?_, cell18_0⟩
    simp [contains20] <;> omega
  by_cases hd110 : d ≤ 110
  · refine ⟨⟨18,110,35,48,0,false⟩, ?_, cell18_1⟩
    simp [contains20] <;> omega
  by_cases hd127 : d ≤ 127
  · refine ⟨⟨111,127,35,48,0,true⟩, ?_, cell18_2⟩
    simp [contains20] <;> omega
  refine ⟨⟨128,147,35,48,0,true⟩, ?_, cell18_3⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
