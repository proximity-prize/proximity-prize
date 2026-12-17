import ProximityPrize.SubmissionLower.MiddleWindow7014W24P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P2
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P3
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P4
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P5
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P6
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P7
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P8
import ProximityPrize.SubmissionLower.MiddleWindow7014W24P9

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win24 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w24 : AllBranches20 win24 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win24] at hd hw
  by_cases hw21 : w ≤ 21
  · refine ⟨⟨0,146,0,21,0,false⟩, ?_, cell24_0⟩
    simp [contains20] <;> omega
  by_cases hw32 : w ≤ 32
  · by_cases hd130 : d ≤ 130
    · refine ⟨⟨11,130,22,32,0,false⟩, ?_, cell24_1⟩
      simp [contains20] <;> omega
    refine ⟨⟨131,146,22,32,0,false⟩, ?_, cell24_2⟩
    simp [contains20] <;> omega
  by_cases hw35 : w ≤ 35
  · by_cases hd115 : d ≤ 115
    · refine ⟨⟨17,115,33,35,0,false⟩, ?_, cell24_3⟩
      simp [contains20] <;> omega
    by_cases hd129 : d ≤ 129
    · refine ⟨⟨116,129,33,35,0,false⟩, ?_, cell24_4⟩
      simp [contains20] <;> omega
    refine ⟨⟨130,146,33,35,0,true⟩, ?_, cell24_5⟩
    simp [contains20] <;> omega
  by_cases hw37 : w ≤ 37
  · by_cases hd106 : d ≤ 106
    · refine ⟨⟨18,106,36,37,0,false⟩, ?_, cell24_6⟩
      simp [contains20] <;> omega
    by_cases hd118 : d ≤ 118
    · refine ⟨⟨107,118,36,37,0,false⟩, ?_, cell24_7⟩
      simp [contains20] <;> omega
    refine ⟨⟨119,146,36,37,0,true⟩, ?_, cell24_8⟩
    simp [contains20] <;> omega
  by_cases hw40 : w ≤ 40
  · by_cases hd95 : d ≤ 95
    · refine ⟨⟨19,95,38,40,0,false⟩, ?_, cell24_9⟩
      simp [contains20] <;> omega
    by_cases hd105 : d ≤ 105
    · refine ⟨⟨96,105,38,40,0,false⟩, ?_, cell24_10⟩
      simp [contains20] <;> omega
    by_cases hd115 : d ≤ 115
    · refine ⟨⟨106,115,38,40,0,true⟩, ?_, cell24_11⟩
      simp [contains20] <;> omega
    refine ⟨⟨116,146,38,40,0,true⟩, ?_, cell24_12⟩
    simp [contains20] <;> omega
  by_cases hw44 : w ≤ 44
  · by_cases hd85 : d ≤ 85
    · refine ⟨⟨21,85,41,44,0,false⟩, ?_, cell24_13⟩
      simp [contains20] <;> omega
    by_cases hd92 : d ≤ 92
    · refine ⟨⟨86,92,41,44,0,false⟩, ?_, cell24_14⟩
      simp [contains20] <;> omega
    by_cases hd106 : d ≤ 106
    · refine ⟨⟨93,106,41,44,0,true⟩, ?_, cell24_15⟩
      simp [contains20] <;> omega
    refine ⟨⟨107,146,41,44,0,true⟩, ?_, cell24_16⟩
    simp [contains20] <;> omega
  by_cases hd77 : d ≤ 77
  · refine ⟨⟨23,77,45,48,0,false⟩, ?_, cell24_17⟩
    simp [contains20] <;> omega
  by_cases hd105 : d ≤ 105
  · refine ⟨⟨78,105,45,48,0,true⟩, ?_, cell24_18⟩
    simp [contains20] <;> omega
  refine ⟨⟨106,146,45,48,0,true⟩, ?_, cell24_19⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
