import ProximityPrize.SubmissionLower.MiddleWindow7014W22P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P2
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P3
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P4
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P5
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P6
import ProximityPrize.SubmissionLower.MiddleWindow7014W22P7

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win22 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w22 : AllBranches20 win22 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win22] at hd hw
  by_cases hw20 : w ≤ 20
  · refine ⟨⟨0,149,0,20,0,false⟩, ?_, cell22_0⟩
    simp [contains20] <;> omega
  by_cases hw33 : w ≤ 33
  · by_cases hd132 : d ≤ 132
    · refine ⟨⟨11,132,21,33,0,false⟩, ?_, cell22_1⟩
      simp [contains20] <;> omega
    refine ⟨⟨133,149,21,33,0,false⟩, ?_, cell22_2⟩
    simp [contains20] <;> omega
  by_cases hw37 : w ≤ 37
  · by_cases hd113 : d ≤ 113
    · refine ⟨⟨17,113,34,37,0,false⟩, ?_, cell22_3⟩
      simp [contains20] <;> omega
    by_cases hd128 : d ≤ 128
    · refine ⟨⟨114,128,34,37,0,false⟩, ?_, cell22_4⟩
      simp [contains20] <;> omega
    refine ⟨⟨129,149,34,37,0,true⟩, ?_, cell22_5⟩
    simp [contains20] <;> omega
  by_cases hw42 : w ≤ 42
  · by_cases hd95 : d ≤ 95
    · refine ⟨⟨19,95,38,42,0,false⟩, ?_, cell22_6⟩
      simp [contains20] <;> omega
    by_cases hd106 : d ≤ 106
    · refine ⟨⟨96,106,38,42,0,false⟩, ?_, cell22_7⟩
      simp [contains20] <;> omega
    by_cases hd111 : d ≤ 111
    · refine ⟨⟨107,111,38,42,0,true⟩, ?_, cell22_8⟩
      simp [contains20] <;> omega
    by_cases hd130 : d ≤ 130
    · refine ⟨⟨112,130,38,42,0,true⟩, ?_, cell22_9⟩
      simp [contains20] <;> omega
    refine ⟨⟨131,149,38,42,0,true⟩, ?_, cell22_10⟩
    simp [contains20] <;> omega
  by_cases hd83 : d ≤ 83
  · refine ⟨⟨22,83,43,48,0,false⟩, ?_, cell22_11⟩
    simp [contains20] <;> omega
  by_cases hd96 : d ≤ 96
  · refine ⟨⟨84,96,43,48,0,true⟩, ?_, cell22_12⟩
    simp [contains20] <;> omega
  by_cases hd135 : d ≤ 135
  · refine ⟨⟨97,135,43,48,0,true⟩, ?_, cell22_13⟩
    simp [contains20] <;> omega
  refine ⟨⟨136,149,43,48,0,true⟩, ?_, cell22_14⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
