import ProximityPrize.SubmissionLower.MiddleWindow7014W20P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P2
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P3
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P4
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P5
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P6
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P7
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P8
import ProximityPrize.SubmissionLower.MiddleWindow7014W20P9

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win20 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w20 : AllBranches20 win20 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win20] at hd hw
  by_cases hw17 : w ≤ 17
  · refine ⟨⟨0,147,0,17,0,false⟩, ?_, cell20_0⟩
    simp [contains20] <;> omega
  by_cases hw32 : w ≤ 32
  · by_cases hd118 : d ≤ 118
    · refine ⟨⟨9,118,18,32,0,false⟩, ?_, cell20_1⟩
      simp [contains20] <;> omega
    by_cases hd141 : d ≤ 141
    · refine ⟨⟨119,141,18,32,0,false⟩, ?_, cell20_2⟩
      simp [contains20] <;> omega
    refine ⟨⟨142,147,18,32,0,true⟩, ?_, cell20_3⟩
    simp [contains20] <;> omega
  by_cases hw35 : w ≤ 35
  · by_cases hd111 : d ≤ 111
    · refine ⟨⟨17,111,33,35,0,false⟩, ?_, cell20_4⟩
      simp [contains20] <;> omega
    by_cases hd127 : d ≤ 127
    · refine ⟨⟨112,127,33,35,0,false⟩, ?_, cell20_5⟩
      simp [contains20] <;> omega
    refine ⟨⟨128,147,33,35,0,true⟩, ?_, cell20_6⟩
    simp [contains20] <;> omega
  by_cases hw38 : w ≤ 38
  · by_cases hd98 : d ≤ 98
    · refine ⟨⟨18,98,36,38,0,false⟩, ?_, cell20_7⟩
      simp [contains20] <;> omega
    by_cases hd112 : d ≤ 112
    · refine ⟨⟨99,112,36,38,0,false⟩, ?_, cell20_8⟩
      simp [contains20] <;> omega
    by_cases hd124 : d ≤ 124
    · refine ⟨⟨113,124,36,38,0,true⟩, ?_, cell20_9⟩
      simp [contains20] <;> omega
    refine ⟨⟨125,147,36,38,0,true⟩, ?_, cell20_10⟩
    simp [contains20] <;> omega
  by_cases hw42 : w ≤ 42
  · by_cases hd87 : d ≤ 87
    · refine ⟨⟨20,87,39,42,0,false⟩, ?_, cell20_11⟩
      simp [contains20] <;> omega
    by_cases hd97 : d ≤ 97
    · refine ⟨⟨88,97,39,42,0,false⟩, ?_, cell20_12⟩
      simp [contains20] <;> omega
    by_cases hd105 : d ≤ 105
    · refine ⟨⟨98,105,39,42,0,true⟩, ?_, cell20_13⟩
      simp [contains20] <;> omega
    by_cases hd136 : d ≤ 136
    · refine ⟨⟨106,136,39,42,0,true⟩, ?_, cell20_14⟩
      simp [contains20] <;> omega
    refine ⟨⟨137,147,39,42,0,true⟩, ?_, cell20_15⟩
    simp [contains20] <;> omega
  by_cases hd75 : d ≤ 75
  · refine ⟨⟨22,75,43,48,0,false⟩, ?_, cell20_16⟩
    simp [contains20] <;> omega
  by_cases hd82 : d ≤ 82
  · refine ⟨⟨76,82,43,48,0,false⟩, ?_, cell20_17⟩
    simp [contains20] <;> omega
  by_cases hd99 : d ≤ 99
  · refine ⟨⟨83,99,43,48,0,true⟩, ?_, cell20_18⟩
    simp [contains20] <;> omega
  refine ⟨⟨100,147,43,48,0,true⟩, ?_, cell20_19⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
