import ProximityPrize.SubmissionLower.MiddleWindow7014W23P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P2
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P3
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P4
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P5
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P6
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P7
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P8
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P9
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P10
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P11
import ProximityPrize.SubmissionLower.MiddleWindow7014W23P12

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win23 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w23 : AllBranches20 win23 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win23] at hd hw
  by_cases hw20 : w ≤ 20
  · refine ⟨⟨0,147,0,20,0,false⟩, ?_, cell23_0⟩
    simp [contains20] <;> omega
  by_cases hw33 : w ≤ 33
  · by_cases hd120 : d ≤ 120
    · refine ⟨⟨11,120,21,33,0,false⟩, ?_, cell23_1⟩
      simp [contains20] <;> omega
    by_cases hd138 : d ≤ 138
    · refine ⟨⟨121,138,21,33,0,false⟩, ?_, cell23_2⟩
      simp [contains20] <;> omega
    by_cases hd139 : d ≤ 139
    · refine ⟨⟨139,139,21,33,0,false⟩, ?_, cell23_3⟩
      simp [contains20] <;> omega
    refine ⟨⟨140,147,21,33,0,true⟩, ?_, cell23_4⟩
    simp [contains20] <;> omega
  by_cases hw35 : w ≤ 35
  · by_cases hd112 : d ≤ 112
    · refine ⟨⟨17,112,34,35,0,false⟩, ?_, cell23_5⟩
      simp [contains20] <;> omega
    by_cases hd126 : d ≤ 126
    · refine ⟨⟨113,126,34,35,0,false⟩, ?_, cell23_6⟩
      simp [contains20] <;> omega
    refine ⟨⟨127,147,34,35,0,true⟩, ?_, cell23_7⟩
    simp [contains20] <;> omega
  by_cases hw37 : w ≤ 37
  · by_cases hd104 : d ≤ 104
    · refine ⟨⟨18,104,36,37,0,false⟩, ?_, cell23_8⟩
      simp [contains20] <;> omega
    by_cases hd116 : d ≤ 116
    · refine ⟨⟨105,116,36,37,0,false⟩, ?_, cell23_9⟩
      simp [contains20] <;> omega
    by_cases hd134 : d ≤ 134
    · refine ⟨⟨117,134,36,37,0,true⟩, ?_, cell23_10⟩
      simp [contains20] <;> omega
    refine ⟨⟨135,147,36,37,0,true⟩, ?_, cell23_11⟩
    simp [contains20] <;> omega
  by_cases hw39 : w ≤ 39
  · by_cases hd97 : d ≤ 97
    · refine ⟨⟨19,97,38,39,0,false⟩, ?_, cell23_12⟩
      simp [contains20] <;> omega
    by_cases hd107 : d ≤ 107
    · refine ⟨⟨98,107,38,39,0,false⟩, ?_, cell23_13⟩
      simp [contains20] <;> omega
    by_cases hd125 : d ≤ 125
    · refine ⟨⟨108,125,38,39,0,true⟩, ?_, cell23_14⟩
      simp [contains20] <;> omega
    refine ⟨⟨126,147,38,39,0,true⟩, ?_, cell23_15⟩
    simp [contains20] <;> omega
  by_cases hw42 : w ≤ 42
  · by_cases hd88 : d ≤ 88
    · refine ⟨⟨20,88,40,42,0,false⟩, ?_, cell23_16⟩
      simp [contains20] <;> omega
    by_cases hd96 : d ≤ 96
    · refine ⟨⟨89,96,40,42,0,false⟩, ?_, cell23_17⟩
      simp [contains20] <;> omega
    by_cases hd103 : d ≤ 103
    · refine ⟨⟨97,103,40,42,0,true⟩, ?_, cell23_18⟩
      simp [contains20] <;> omega
    by_cases hd137 : d ≤ 137
    · refine ⟨⟨104,137,40,42,0,true⟩, ?_, cell23_19⟩
      simp [contains20] <;> omega
    refine ⟨⟨138,147,40,42,0,true⟩, ?_, cell23_20⟩
    simp [contains20] <;> omega
  by_cases hd75 : d ≤ 75
  · refine ⟨⟨22,75,43,48,0,false⟩, ?_, cell23_21⟩
    simp [contains20] <;> omega
  by_cases hd82 : d ≤ 82
  · refine ⟨⟨76,82,43,48,0,false⟩, ?_, cell23_22⟩
    simp [contains20] <;> omega
  by_cases hd88 : d ≤ 88
  · refine ⟨⟨83,88,43,48,0,true⟩, ?_, cell23_23⟩
    simp [contains20] <;> omega
  by_cases hd111 : d ≤ 111
  · refine ⟨⟨89,111,43,48,0,true⟩, ?_, cell23_24⟩
    simp [contains20] <;> omega
  refine ⟨⟨112,147,43,48,0,true⟩, ?_, cell23_25⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
