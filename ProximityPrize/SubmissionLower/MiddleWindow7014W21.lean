import ProximityPrize.SubmissionLower.MiddleWindow7014W21P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P2
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P3
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P4
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P5
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P6
import ProximityPrize.SubmissionLower.MiddleWindow7014W21P7

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win21 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w21 : AllBranches20 win21 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win21] at hd hw
  by_cases hw19 : w ≤ 19
  · refine ⟨⟨0,147,0,19,0,false⟩, ?_, cell21_0⟩
    simp [contains20] <;> omega
  by_cases hw34 : w ≤ 34
  · by_cases hd121 : d ≤ 121
    · refine ⟨⟨10,121,20,34,0,false⟩, ?_, cell21_1⟩
      simp [contains20] <;> omega
    by_cases hd140 : d ≤ 140
    · refine ⟨⟨122,140,20,34,0,false⟩, ?_, cell21_2⟩
      simp [contains20] <;> omega
    refine ⟨⟨141,147,20,34,0,true⟩, ?_, cell21_3⟩
    simp [contains20] <;> omega
  by_cases hw38 : w ≤ 38
  · by_cases hd106 : d ≤ 106
    · refine ⟨⟨18,106,35,38,0,false⟩, ?_, cell21_4⟩
      simp [contains20] <;> omega
    by_cases hd118 : d ≤ 118
    · refine ⟨⟨107,118,35,38,0,false⟩, ?_, cell21_5⟩
      simp [contains20] <;> omega
    by_cases hd133 : d ≤ 133
    · refine ⟨⟨119,133,35,38,0,true⟩, ?_, cell21_6⟩
      simp [contains20] <;> omega
    refine ⟨⟨134,147,35,38,0,true⟩, ?_, cell21_7⟩
    simp [contains20] <;> omega
  by_cases hw43 : w ≤ 43
  · by_cases hd90 : d ≤ 90
    · refine ⟨⟨20,90,39,43,0,false⟩, ?_, cell21_8⟩
      simp [contains20] <;> omega
    by_cases hd99 : d ≤ 99
    · refine ⟨⟨91,99,39,43,0,false⟩, ?_, cell21_9⟩
      simp [contains20] <;> omega
    by_cases hd110 : d ≤ 110
    · refine ⟨⟨100,110,39,43,0,true⟩, ?_, cell21_10⟩
      simp [contains20] <;> omega
    refine ⟨⟨111,147,39,43,0,true⟩, ?_, cell21_11⟩
    simp [contains20] <;> omega
  by_cases hd80 : d ≤ 80
  · refine ⟨⟨22,80,44,48,0,false⟩, ?_, cell21_12⟩
    simp [contains20] <;> omega
  by_cases hd106 : d ≤ 106
  · refine ⟨⟨81,106,44,48,0,true⟩, ?_, cell21_13⟩
    simp [contains20] <;> omega
  refine ⟨⟨107,147,44,48,0,true⟩, ?_, cell21_14⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
