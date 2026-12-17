import ProximityPrize.SubmissionLower.MiddleWindow7014W19P0
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P1
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P2
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P3
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P4
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P5
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P6
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P7
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P8
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P9
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P10
import ProximityPrize.SubmissionLower.MiddleWindow7014W19P11

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

namespace Koala7014.MiddleWindowCerts
open Koala7000.MiddleBanks (win19 WindowCert)
open Koala7014.ReverseCheck

theorem prices_w19 : AllBranches20 win19 274389749316025145 := by
  intro d w v hd hw hwd
  dsimp [win19] at hd hw
  by_cases hw16 : w ≤ 16
  · refine ⟨⟨0,147,0,16,0,false⟩, ?_, cell19_0⟩
    simp [contains20] <;> omega
  by_cases hw32 : w ≤ 32
  · by_cases hd113 : d ≤ 113
    · refine ⟨⟨9,113,17,32,0,false⟩, ?_, cell19_1⟩
      simp [contains20] <;> omega
    by_cases hd136 : d ≤ 136
    · refine ⟨⟨114,136,17,32,0,false⟩, ?_, cell19_2⟩
      simp [contains20] <;> omega
    by_cases hd144 : d ≤ 144
    · refine ⟨⟨137,144,17,32,0,false⟩, ?_, cell19_3⟩
      simp [contains20] <;> omega
    refine ⟨⟨145,147,17,32,0,true⟩, ?_, cell19_4⟩
    simp [contains20] <;> omega
  by_cases hw35 : w ≤ 35
  · by_cases hd109 : d ≤ 109
    · refine ⟨⟨17,109,33,35,0,false⟩, ?_, cell19_5⟩
      simp [contains20] <;> omega
    by_cases hd124 : d ≤ 124
    · refine ⟨⟨110,124,33,35,0,false⟩, ?_, cell19_6⟩
      simp [contains20] <;> omega
    by_cases hd132 : d ≤ 132
    · refine ⟨⟨125,132,33,35,0,true⟩, ?_, cell19_7⟩
      simp [contains20] <;> omega
    refine ⟨⟨133,147,33,35,0,true⟩, ?_, cell19_8⟩
    simp [contains20] <;> omega
  by_cases hw38 : w ≤ 38
  · by_cases hd97 : d ≤ 97
    · refine ⟨⟨18,97,36,38,0,false⟩, ?_, cell19_9⟩
      simp [contains20] <;> omega
    by_cases hd109 : d ≤ 109
    · refine ⟨⟨98,109,36,38,0,false⟩, ?_, cell19_10⟩
      simp [contains20] <;> omega
    by_cases hd115 : d ≤ 115
    · refine ⟨⟨110,115,36,38,0,true⟩, ?_, cell19_11⟩
      simp [contains20] <;> omega
    by_cases hd144 : d ≤ 144
    · refine ⟨⟨116,144,36,38,0,true⟩, ?_, cell19_12⟩
      simp [contains20] <;> omega
    refine ⟨⟨145,147,36,38,0,true⟩, ?_, cell19_13⟩
    simp [contains20] <;> omega
  by_cases hw42 : w ≤ 42
  · by_cases hd86 : d ≤ 86
    · refine ⟨⟨20,86,39,42,0,false⟩, ?_, cell19_14⟩
      simp [contains20] <;> omega
    by_cases hd95 : d ≤ 95
    · refine ⟨⟨87,95,39,42,0,false⟩, ?_, cell19_15⟩
      simp [contains20] <;> omega
    by_cases hd101 : d ≤ 101
    · refine ⟨⟨96,101,39,42,0,true⟩, ?_, cell19_16⟩
      simp [contains20] <;> omega
    by_cases hd124 : d ≤ 124
    · refine ⟨⟨102,124,39,42,0,true⟩, ?_, cell19_17⟩
      simp [contains20] <;> omega
    refine ⟨⟨125,147,39,42,0,true⟩, ?_, cell19_18⟩
    simp [contains20] <;> omega
  by_cases hd74 : d ≤ 74
  · refine ⟨⟨22,74,43,48,0,false⟩, ?_, cell19_19⟩
    simp [contains20] <;> omega
  by_cases hd81 : d ≤ 81
  · refine ⟨⟨75,81,43,48,0,false⟩, ?_, cell19_20⟩
    simp [contains20] <;> omega
  by_cases hd98 : d ≤ 98
  · refine ⟨⟨82,98,43,48,0,true⟩, ?_, cell19_21⟩
    simp [contains20] <;> omega
  refine ⟨⟨99,147,43,48,0,true⟩, ?_, cell19_22⟩
  simp [contains20] <;> omega

end Koala7014.MiddleWindowCerts
