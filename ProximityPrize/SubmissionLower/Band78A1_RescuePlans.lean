import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Mid80_PlanN2
import ProximityPrize.SubmissionLower.Mid80_PlanN1
import ProximityPrize.SubmissionLower.Mid80_PlanN0
import ProximityPrize.SubmissionLower.Mid80_PlanE1
import ProximityPrize.SubmissionLower.Mid80_PlanE0

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.RescuePlans

abbrev numEarly : ℕ := 3744
def earlyBatch (b : ℕ) : List EarlyEntry :=
  match b with
  | 0 => RescuePlansE0.eBatch_0
  | 1 => RescuePlansE0.eBatch_1
  | 2 => RescuePlansE0.eBatch_2
  | 3 => RescuePlansE0.eBatch_3
  | 4 => RescuePlansE0.eBatch_4
  | 5 => RescuePlansE0.eBatch_5
  | 6 => RescuePlansE0.eBatch_6
  | 7 => RescuePlansE0.eBatch_7
  | 8 => RescuePlansE0.eBatch_8
  | 9 => RescuePlansE0.eBatch_9
  | 10 => RescuePlansE0.eBatch_10
  | 11 => RescuePlansE0.eBatch_11
  | 12 => RescuePlansE0.eBatch_12
  | 13 => RescuePlansE0.eBatch_13
  | 14 => RescuePlansE0.eBatch_14
  | 15 => RescuePlansE0.eBatch_15
  | 16 => RescuePlansE1.eBatch_16
  | 17 => RescuePlansE1.eBatch_17
  | 18 => RescuePlansE1.eBatch_18
  | 19 => RescuePlansE1.eBatch_19
  | 20 => RescuePlansE1.eBatch_20
  | 21 => RescuePlansE1.eBatch_21
  | 22 => RescuePlansE1.eBatch_22
  | 23 => RescuePlansE1.eBatch_23
  | 24 => RescuePlansE1.eBatch_24
  | 25 => RescuePlansE1.eBatch_25
  | 26 => RescuePlansE1.eBatch_26
  | 27 => RescuePlansE1.eBatch_27
  | 28 => RescuePlansE1.eBatch_28
  | 29 => RescuePlansE1.eBatch_29
  | 30 => RescuePlansE1.eBatch_30
  | 31 => RescuePlansE1.eBatch_31
  | 32 => RescuePlansE2.eBatch_32
  | 33 => RescuePlansE2.eBatch_33
  | 34 => RescuePlansE2.eBatch_34
  | 35 => RescuePlansE2.eBatch_35
  | 36 => RescuePlansE2.eBatch_36
  | 37 => RescuePlansE2.eBatch_37
  | 38 => RescuePlansE2.eBatch_38
  | 39 => RescuePlansE2.eBatch_39
  | 40 => RescuePlansE2.eBatch_40
  | 41 => RescuePlansE2.eBatch_41
  | 42 => RescuePlansE2.eBatch_42
  | 43 => RescuePlansE2.eBatch_43
  | 44 => RescuePlansE2.eBatch_44
  | 45 => RescuePlansE2.eBatch_45
  | 46 => RescuePlansE2.eBatch_46
  | 47 => RescuePlansE2.eBatch_47
  | 48 => RescuePlansE3.eBatch_48
  | 49 => RescuePlansE3.eBatch_49
  | 50 => RescuePlansE3.eBatch_50
  | 51 => RescuePlansE3.eBatch_51
  | 52 => RescuePlansE3.eBatch_52
  | 53 => RescuePlansE3.eBatch_53
  | 54 => RescuePlansE3.eBatch_54
  | 55 => RescuePlansE3.eBatch_55
  | 56 => RescuePlansE3.eBatch_56
  | 57 => RescuePlansE3.eBatch_57
  | 58 => RescuePlansE3.eBatch_58
  | 59 => RescuePlansE3.eBatch_59
  | 60 => RescuePlansE3.eBatch_60
  | 61 => RescuePlansE3.eBatch_61
  | 62 => RescuePlansE3.eBatch_62
  | 63 => RescuePlansE3.eBatch_63
  | 64 => RescuePlansE4.eBatch_64
  | 65 => RescuePlansE4.eBatch_65
  | 66 => RescuePlansE4.eBatch_66
  | 67 => RescuePlansE4.eBatch_67
  | 68 => RescuePlansE4.eBatch_68
  | 69 => RescuePlansE4.eBatch_69
  | 70 => RescuePlansE4.eBatch_70
  | 71 => RescuePlansE4.eBatch_71
  | 72 => RescuePlansE4.eBatch_72
  | 73 => RescuePlansE4.eBatch_73
  | 74 => RescuePlansE4.eBatch_74
  | 75 => RescuePlansE4.eBatch_75
  | 76 => RescuePlansE4.eBatch_76
  | 77 => RescuePlansE4.eBatch_77
  | 78 => RescuePlansE4.eBatch_78
  | 79 => RescuePlansE4.eBatch_79
  | 80 => RescuePlansE5.eBatch_80
  | 81 => RescuePlansE5.eBatch_81
  | 82 => RescuePlansE5.eBatch_82
  | 83 => RescuePlansE5.eBatch_83
  | 84 => RescuePlansE5.eBatch_84
  | 85 => RescuePlansE5.eBatch_85
  | 86 => RescuePlansE5.eBatch_86
  | 87 => RescuePlansE5.eBatch_87
  | 88 => RescuePlansE5.eBatch_88
  | 89 => RescuePlansE5.eBatch_89
  | 90 => RescuePlansE5.eBatch_90
  | 91 => RescuePlansE5.eBatch_91
  | 92 => RescuePlansE5.eBatch_92
  | 93 => RescuePlansE5.eBatch_93
  | 94 => RescuePlansE5.eBatch_94
  | 95 => RescuePlansE5.eBatch_95
  | 96 => RescuePlansE6.eBatch_96
  | 97 => RescuePlansE6.eBatch_97
  | 98 => RescuePlansE6.eBatch_98
  | 99 => RescuePlansE6.eBatch_99
  | 100 => RescuePlansE6.eBatch_100
  | 101 => RescuePlansE6.eBatch_101
  | 102 => RescuePlansE6.eBatch_102
  | 103 => RescuePlansE6.eBatch_103
  | 104 => RescuePlansE6.eBatch_104
  | 105 => RescuePlansE6.eBatch_105
  | 106 => RescuePlansE6.eBatch_106
  | 107 => RescuePlansE6.eBatch_107
  | 108 => RescuePlansE6.eBatch_108
  | 109 => RescuePlansE6.eBatch_109
  | 110 => RescuePlansE6.eBatch_110
  | 111 => RescuePlansE6.eBatch_111
  | 112 => RescuePlansE7.eBatch_112
  | 113 => RescuePlansE7.eBatch_113
  | 114 => RescuePlansE7.eBatch_114
  | 115 => RescuePlansE7.eBatch_115
  | 116 => RescuePlansE7.eBatch_116
  | _ => []

def earlyAt (i : ℕ) : EarlyEntry := (earlyBatch (i / 32)).getD (i % 32) ⟨[], 2, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem earlyBatch_ok (b : ℕ) : (earlyBatch b).all EarlyEntry.ok = true := by
  by_cases h : b < 117
  · interval_cases b
    · exact RescuePlansE0.eBatch_0_ok
    · exact RescuePlansE0.eBatch_1_ok
    · exact RescuePlansE0.eBatch_2_ok
    · exact RescuePlansE0.eBatch_3_ok
    · exact RescuePlansE0.eBatch_4_ok
    · exact RescuePlansE0.eBatch_5_ok
    · exact RescuePlansE0.eBatch_6_ok
    · exact RescuePlansE0.eBatch_7_ok
    · exact RescuePlansE0.eBatch_8_ok
    · exact RescuePlansE0.eBatch_9_ok
    · exact RescuePlansE0.eBatch_10_ok
    · exact RescuePlansE0.eBatch_11_ok
    · exact RescuePlansE0.eBatch_12_ok
    · exact RescuePlansE0.eBatch_13_ok
    · exact RescuePlansE0.eBatch_14_ok
    · exact RescuePlansE0.eBatch_15_ok
    · exact RescuePlansE1.eBatch_16_ok
    · exact RescuePlansE1.eBatch_17_ok
    · exact RescuePlansE1.eBatch_18_ok
    · exact RescuePlansE1.eBatch_19_ok
    · exact RescuePlansE1.eBatch_20_ok
    · exact RescuePlansE1.eBatch_21_ok
    · exact RescuePlansE1.eBatch_22_ok
    · exact RescuePlansE1.eBatch_23_ok
    · exact RescuePlansE1.eBatch_24_ok
    · exact RescuePlansE1.eBatch_25_ok
    · exact RescuePlansE1.eBatch_26_ok
    · exact RescuePlansE1.eBatch_27_ok
    · exact RescuePlansE1.eBatch_28_ok
    · exact RescuePlansE1.eBatch_29_ok
    · exact RescuePlansE1.eBatch_30_ok
    · exact RescuePlansE1.eBatch_31_ok
    · exact RescuePlansE2.eBatch_32_ok
    · exact RescuePlansE2.eBatch_33_ok
    · exact RescuePlansE2.eBatch_34_ok
    · exact RescuePlansE2.eBatch_35_ok
    · exact RescuePlansE2.eBatch_36_ok
    · exact RescuePlansE2.eBatch_37_ok
    · exact RescuePlansE2.eBatch_38_ok
    · exact RescuePlansE2.eBatch_39_ok
    · exact RescuePlansE2.eBatch_40_ok
    · exact RescuePlansE2.eBatch_41_ok
    · exact RescuePlansE2.eBatch_42_ok
    · exact RescuePlansE2.eBatch_43_ok
    · exact RescuePlansE2.eBatch_44_ok
    · exact RescuePlansE2.eBatch_45_ok
    · exact RescuePlansE2.eBatch_46_ok
    · exact RescuePlansE2.eBatch_47_ok
    · exact RescuePlansE3.eBatch_48_ok
    · exact RescuePlansE3.eBatch_49_ok
    · exact RescuePlansE3.eBatch_50_ok
    · exact RescuePlansE3.eBatch_51_ok
    · exact RescuePlansE3.eBatch_52_ok
    · exact RescuePlansE3.eBatch_53_ok
    · exact RescuePlansE3.eBatch_54_ok
    · exact RescuePlansE3.eBatch_55_ok
    · exact RescuePlansE3.eBatch_56_ok
    · exact RescuePlansE3.eBatch_57_ok
    · exact RescuePlansE3.eBatch_58_ok
    · exact RescuePlansE3.eBatch_59_ok
    · exact RescuePlansE3.eBatch_60_ok
    · exact RescuePlansE3.eBatch_61_ok
    · exact RescuePlansE3.eBatch_62_ok
    · exact RescuePlansE3.eBatch_63_ok
    · exact RescuePlansE4.eBatch_64_ok
    · exact RescuePlansE4.eBatch_65_ok
    · exact RescuePlansE4.eBatch_66_ok
    · exact RescuePlansE4.eBatch_67_ok
    · exact RescuePlansE4.eBatch_68_ok
    · exact RescuePlansE4.eBatch_69_ok
    · exact RescuePlansE4.eBatch_70_ok
    · exact RescuePlansE4.eBatch_71_ok
    · exact RescuePlansE4.eBatch_72_ok
    · exact RescuePlansE4.eBatch_73_ok
    · exact RescuePlansE4.eBatch_74_ok
    · exact RescuePlansE4.eBatch_75_ok
    · exact RescuePlansE4.eBatch_76_ok
    · exact RescuePlansE4.eBatch_77_ok
    · exact RescuePlansE4.eBatch_78_ok
    · exact RescuePlansE4.eBatch_79_ok
    · exact RescuePlansE5.eBatch_80_ok
    · exact RescuePlansE5.eBatch_81_ok
    · exact RescuePlansE5.eBatch_82_ok
    · exact RescuePlansE5.eBatch_83_ok
    · exact RescuePlansE5.eBatch_84_ok
    · exact RescuePlansE5.eBatch_85_ok
    · exact RescuePlansE5.eBatch_86_ok
    · exact RescuePlansE5.eBatch_87_ok
    · exact RescuePlansE5.eBatch_88_ok
    · exact RescuePlansE5.eBatch_89_ok
    · exact RescuePlansE5.eBatch_90_ok
    · exact RescuePlansE5.eBatch_91_ok
    · exact RescuePlansE5.eBatch_92_ok
    · exact RescuePlansE5.eBatch_93_ok
    · exact RescuePlansE5.eBatch_94_ok
    · exact RescuePlansE5.eBatch_95_ok
    · exact RescuePlansE6.eBatch_96_ok
    · exact RescuePlansE6.eBatch_97_ok
    · exact RescuePlansE6.eBatch_98_ok
    · exact RescuePlansE6.eBatch_99_ok
    · exact RescuePlansE6.eBatch_100_ok
    · exact RescuePlansE6.eBatch_101_ok
    · exact RescuePlansE6.eBatch_102_ok
    · exact RescuePlansE6.eBatch_103_ok
    · exact RescuePlansE6.eBatch_104_ok
    · exact RescuePlansE6.eBatch_105_ok
    · exact RescuePlansE6.eBatch_106_ok
    · exact RescuePlansE6.eBatch_107_ok
    · exact RescuePlansE6.eBatch_108_ok
    · exact RescuePlansE6.eBatch_109_ok
    · exact RescuePlansE6.eBatch_110_ok
    · exact RescuePlansE6.eBatch_111_ok
    · exact RescuePlansE7.eBatch_112_ok
    · exact RescuePlansE7.eBatch_113_ok
    · exact RescuePlansE7.eBatch_114_ok
    · exact RescuePlansE7.eBatch_115_ok
    · exact RescuePlansE7.eBatch_116_ok
  · unfold earlyBatch; split <;> first | omega | rfl

theorem earlyAt_ok {i : ℕ} (hi : i < numEarly) : (earlyAt i).ok = true := by
  dsimp only [numEarly] at hi
  have hlen : i % 32 < (earlyBatch (i / 32)).length := by
    have hb : i / 32 < 117 := by omega
    interval_cases hdv : i / 32
    · have : (earlyBatch 0).length = 32 := rfl; omega
    · have : (earlyBatch 1).length = 32 := rfl; omega
    · have : (earlyBatch 2).length = 32 := rfl; omega
    · have : (earlyBatch 3).length = 32 := rfl; omega
    · have : (earlyBatch 4).length = 32 := rfl; omega
    · have : (earlyBatch 5).length = 32 := rfl; omega
    · have : (earlyBatch 6).length = 32 := rfl; omega
    · have : (earlyBatch 7).length = 32 := rfl; omega
    · have : (earlyBatch 8).length = 32 := rfl; omega
    · have : (earlyBatch 9).length = 32 := rfl; omega
    · have : (earlyBatch 10).length = 32 := rfl; omega
    · have : (earlyBatch 11).length = 32 := rfl; omega
    · have : (earlyBatch 12).length = 32 := rfl; omega
    · have : (earlyBatch 13).length = 32 := rfl; omega
    · have : (earlyBatch 14).length = 32 := rfl; omega
    · have : (earlyBatch 15).length = 32 := rfl; omega
    · have : (earlyBatch 16).length = 32 := rfl; omega
    · have : (earlyBatch 17).length = 32 := rfl; omega
    · have : (earlyBatch 18).length = 32 := rfl; omega
    · have : (earlyBatch 19).length = 32 := rfl; omega
    · have : (earlyBatch 20).length = 32 := rfl; omega
    · have : (earlyBatch 21).length = 32 := rfl; omega
    · have : (earlyBatch 22).length = 32 := rfl; omega
    · have : (earlyBatch 23).length = 32 := rfl; omega
    · have : (earlyBatch 24).length = 32 := rfl; omega
    · have : (earlyBatch 25).length = 32 := rfl; omega
    · have : (earlyBatch 26).length = 32 := rfl; omega
    · have : (earlyBatch 27).length = 32 := rfl; omega
    · have : (earlyBatch 28).length = 32 := rfl; omega
    · have : (earlyBatch 29).length = 32 := rfl; omega
    · have : (earlyBatch 30).length = 32 := rfl; omega
    · have : (earlyBatch 31).length = 32 := rfl; omega
    · have : (earlyBatch 32).length = 32 := rfl; omega
    · have : (earlyBatch 33).length = 32 := rfl; omega
    · have : (earlyBatch 34).length = 32 := rfl; omega
    · have : (earlyBatch 35).length = 32 := rfl; omega
    · have : (earlyBatch 36).length = 32 := rfl; omega
    · have : (earlyBatch 37).length = 32 := rfl; omega
    · have : (earlyBatch 38).length = 32 := rfl; omega
    · have : (earlyBatch 39).length = 32 := rfl; omega
    · have : (earlyBatch 40).length = 32 := rfl; omega
    · have : (earlyBatch 41).length = 32 := rfl; omega
    · have : (earlyBatch 42).length = 32 := rfl; omega
    · have : (earlyBatch 43).length = 32 := rfl; omega
    · have : (earlyBatch 44).length = 32 := rfl; omega
    · have : (earlyBatch 45).length = 32 := rfl; omega
    · have : (earlyBatch 46).length = 32 := rfl; omega
    · have : (earlyBatch 47).length = 32 := rfl; omega
    · have : (earlyBatch 48).length = 32 := rfl; omega
    · have : (earlyBatch 49).length = 32 := rfl; omega
    · have : (earlyBatch 50).length = 32 := rfl; omega
    · have : (earlyBatch 51).length = 32 := rfl; omega
    · have : (earlyBatch 52).length = 32 := rfl; omega
    · have : (earlyBatch 53).length = 32 := rfl; omega
    · have : (earlyBatch 54).length = 32 := rfl; omega
    · have : (earlyBatch 55).length = 32 := rfl; omega
    · have : (earlyBatch 56).length = 32 := rfl; omega
    · have : (earlyBatch 57).length = 32 := rfl; omega
    · have : (earlyBatch 58).length = 32 := rfl; omega
    · have : (earlyBatch 59).length = 32 := rfl; omega
    · have : (earlyBatch 60).length = 32 := rfl; omega
    · have : (earlyBatch 61).length = 32 := rfl; omega
    · have : (earlyBatch 62).length = 32 := rfl; omega
    · have : (earlyBatch 63).length = 32 := rfl; omega
    · have : (earlyBatch 64).length = 32 := rfl; omega
    · have : (earlyBatch 65).length = 32 := rfl; omega
    · have : (earlyBatch 66).length = 32 := rfl; omega
    · have : (earlyBatch 67).length = 32 := rfl; omega
    · have : (earlyBatch 68).length = 32 := rfl; omega
    · have : (earlyBatch 69).length = 32 := rfl; omega
    · have : (earlyBatch 70).length = 32 := rfl; omega
    · have : (earlyBatch 71).length = 32 := rfl; omega
    · have : (earlyBatch 72).length = 32 := rfl; omega
    · have : (earlyBatch 73).length = 32 := rfl; omega
    · have : (earlyBatch 74).length = 32 := rfl; omega
    · have : (earlyBatch 75).length = 32 := rfl; omega
    · have : (earlyBatch 76).length = 32 := rfl; omega
    · have : (earlyBatch 77).length = 32 := rfl; omega
    · have : (earlyBatch 78).length = 32 := rfl; omega
    · have : (earlyBatch 79).length = 32 := rfl; omega
    · have : (earlyBatch 80).length = 32 := rfl; omega
    · have : (earlyBatch 81).length = 32 := rfl; omega
    · have : (earlyBatch 82).length = 32 := rfl; omega
    · have : (earlyBatch 83).length = 32 := rfl; omega
    · have : (earlyBatch 84).length = 32 := rfl; omega
    · have : (earlyBatch 85).length = 32 := rfl; omega
    · have : (earlyBatch 86).length = 32 := rfl; omega
    · have : (earlyBatch 87).length = 32 := rfl; omega
    · have : (earlyBatch 88).length = 32 := rfl; omega
    · have : (earlyBatch 89).length = 32 := rfl; omega
    · have : (earlyBatch 90).length = 32 := rfl; omega
    · have : (earlyBatch 91).length = 32 := rfl; omega
    · have : (earlyBatch 92).length = 32 := rfl; omega
    · have : (earlyBatch 93).length = 32 := rfl; omega
    · have : (earlyBatch 94).length = 32 := rfl; omega
    · have : (earlyBatch 95).length = 32 := rfl; omega
    · have : (earlyBatch 96).length = 32 := rfl; omega
    · have : (earlyBatch 97).length = 32 := rfl; omega
    · have : (earlyBatch 98).length = 32 := rfl; omega
    · have : (earlyBatch 99).length = 32 := rfl; omega
    · have : (earlyBatch 100).length = 32 := rfl; omega
    · have : (earlyBatch 101).length = 32 := rfl; omega
    · have : (earlyBatch 102).length = 32 := rfl; omega
    · have : (earlyBatch 103).length = 32 := rfl; omega
    · have : (earlyBatch 104).length = 32 := rfl; omega
    · have : (earlyBatch 105).length = 32 := rfl; omega
    · have : (earlyBatch 106).length = 32 := rfl; omega
    · have : (earlyBatch 107).length = 32 := rfl; omega
    · have : (earlyBatch 108).length = 32 := rfl; omega
    · have : (earlyBatch 109).length = 32 := rfl; omega
    · have : (earlyBatch 110).length = 32 := rfl; omega
    · have : (earlyBatch 111).length = 32 := rfl; omega
    · have : (earlyBatch 112).length = 32 := rfl; omega
    · have : (earlyBatch 113).length = 32 := rfl; omega
    · have : (earlyBatch 114).length = 32 := rfl; omega
    · have : (earlyBatch 115).length = 32 := rfl; omega
    · have : (earlyBatch 116).length = 32 := rfl; omega
  unfold earlyAt
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.all_eq_true.mp (earlyBatch_ok (i / 32)) _ (List.getElem_mem hlen)

abbrev numNorm : ℕ := 5228
def normBatch (b : ℕ) : List NormalEntry :=
  match b with
  | 0 => RescuePlansN0.nBatch_0
  | 1 => RescuePlansN0.nBatch_1
  | 2 => RescuePlansN0.nBatch_2
  | 3 => RescuePlansN0.nBatch_3
  | 4 => RescuePlansN0.nBatch_4
  | 5 => RescuePlansN0.nBatch_5
  | 6 => RescuePlansN0.nBatch_6
  | 7 => RescuePlansN0.nBatch_7
  | 8 => RescuePlansN0.nBatch_8
  | 9 => RescuePlansN0.nBatch_9
  | 10 => RescuePlansN0.nBatch_10
  | 11 => RescuePlansN0.nBatch_11
  | 12 => RescuePlansN0.nBatch_12
  | 13 => RescuePlansN0.nBatch_13
  | 14 => RescuePlansN0.nBatch_14
  | 15 => RescuePlansN0.nBatch_15
  | 16 => RescuePlansN1.nBatch_16
  | 17 => RescuePlansN1.nBatch_17
  | 18 => RescuePlansN1.nBatch_18
  | 19 => RescuePlansN1.nBatch_19
  | 20 => RescuePlansN1.nBatch_20
  | 21 => RescuePlansN1.nBatch_21
  | 22 => RescuePlansN1.nBatch_22
  | 23 => RescuePlansN1.nBatch_23
  | 24 => RescuePlansN1.nBatch_24
  | 25 => RescuePlansN1.nBatch_25
  | 26 => RescuePlansN1.nBatch_26
  | 27 => RescuePlansN1.nBatch_27
  | 28 => RescuePlansN1.nBatch_28
  | 29 => RescuePlansN1.nBatch_29
  | 30 => RescuePlansN1.nBatch_30
  | 31 => RescuePlansN1.nBatch_31
  | 32 => RescuePlansN2.nBatch_32
  | 33 => RescuePlansN2.nBatch_33
  | 34 => RescuePlansN2.nBatch_34
  | 35 => RescuePlansN2.nBatch_35
  | 36 => RescuePlansN2.nBatch_36
  | 37 => RescuePlansN2.nBatch_37
  | 38 => RescuePlansN2.nBatch_38
  | 39 => RescuePlansN2.nBatch_39
  | 40 => RescuePlansN2.nBatch_40
  | 41 => RescuePlansN2.nBatch_41
  | 42 => RescuePlansN2.nBatch_42
  | 43 => RescuePlansN2.nBatch_43
  | 44 => RescuePlansN2.nBatch_44
  | 45 => RescuePlansN2.nBatch_45
  | 46 => RescuePlansN2.nBatch_46
  | 47 => RescuePlansN2.nBatch_47
  | 48 => RescuePlansN3.nBatch_48
  | 49 => RescuePlansN3.nBatch_49
  | 50 => RescuePlansN3.nBatch_50
  | 51 => RescuePlansN3.nBatch_51
  | 52 => RescuePlansN3.nBatch_52
  | 53 => RescuePlansN3.nBatch_53
  | 54 => RescuePlansN3.nBatch_54
  | 55 => RescuePlansN3.nBatch_55
  | 56 => RescuePlansN3.nBatch_56
  | 57 => RescuePlansN3.nBatch_57
  | 58 => RescuePlansN3.nBatch_58
  | 59 => RescuePlansN3.nBatch_59
  | 60 => RescuePlansN3.nBatch_60
  | 61 => RescuePlansN3.nBatch_61
  | 62 => RescuePlansN3.nBatch_62
  | 63 => RescuePlansN3.nBatch_63
  | 64 => RescuePlansN4.nBatch_64
  | 65 => RescuePlansN4.nBatch_65
  | 66 => RescuePlansN4.nBatch_66
  | 67 => RescuePlansN4.nBatch_67
  | 68 => RescuePlansN4.nBatch_68
  | 69 => RescuePlansN4.nBatch_69
  | 70 => RescuePlansN4.nBatch_70
  | 71 => RescuePlansN4.nBatch_71
  | 72 => RescuePlansN4.nBatch_72
  | 73 => RescuePlansN4.nBatch_73
  | 74 => RescuePlansN4.nBatch_74
  | 75 => RescuePlansN4.nBatch_75
  | 76 => RescuePlansN4.nBatch_76
  | 77 => RescuePlansN4.nBatch_77
  | 78 => RescuePlansN4.nBatch_78
  | 79 => RescuePlansN4.nBatch_79
  | 80 => RescuePlansN5.nBatch_80
  | 81 => RescuePlansN5.nBatch_81
  | 82 => RescuePlansN5.nBatch_82
  | 83 => RescuePlansN5.nBatch_83
  | 84 => RescuePlansN5.nBatch_84
  | 85 => RescuePlansN5.nBatch_85
  | 86 => RescuePlansN5.nBatch_86
  | 87 => RescuePlansN5.nBatch_87
  | 88 => RescuePlansN5.nBatch_88
  | 89 => RescuePlansN5.nBatch_89
  | 90 => RescuePlansN5.nBatch_90
  | 91 => RescuePlansN5.nBatch_91
  | 92 => RescuePlansN5.nBatch_92
  | 93 => RescuePlansN5.nBatch_93
  | 94 => RescuePlansN5.nBatch_94
  | 95 => RescuePlansN5.nBatch_95
  | 96 => RescuePlansN6.nBatch_96
  | 97 => RescuePlansN6.nBatch_97
  | 98 => RescuePlansN6.nBatch_98
  | 99 => RescuePlansN6.nBatch_99
  | 100 => RescuePlansN6.nBatch_100
  | 101 => RescuePlansN6.nBatch_101
  | 102 => RescuePlansN6.nBatch_102
  | 103 => RescuePlansN6.nBatch_103
  | 104 => RescuePlansN6.nBatch_104
  | 105 => RescuePlansN6.nBatch_105
  | 106 => RescuePlansN6.nBatch_106
  | 107 => RescuePlansN6.nBatch_107
  | 108 => RescuePlansN6.nBatch_108
  | 109 => RescuePlansN6.nBatch_109
  | 110 => RescuePlansN6.nBatch_110
  | 111 => RescuePlansN6.nBatch_111
  | 112 => RescuePlansN7.nBatch_112
  | 113 => RescuePlansN7.nBatch_113
  | 114 => RescuePlansN7.nBatch_114
  | 115 => RescuePlansN7.nBatch_115
  | 116 => RescuePlansN7.nBatch_116
  | 117 => RescuePlansN7.nBatch_117
  | 118 => RescuePlansN7.nBatch_118
  | 119 => RescuePlansN7.nBatch_119
  | 120 => RescuePlansN7.nBatch_120
  | 121 => RescuePlansN7.nBatch_121
  | 122 => RescuePlansN7.nBatch_122
  | 123 => RescuePlansN7.nBatch_123
  | 124 => RescuePlansN7.nBatch_124
  | 125 => RescuePlansN7.nBatch_125
  | 126 => RescuePlansN7.nBatch_126
  | 127 => RescuePlansN7.nBatch_127
  | 128 => RescuePlansN8.nBatch_128
  | 129 => RescuePlansN8.nBatch_129
  | 130 => RescuePlansN8.nBatch_130
  | 131 => RescuePlansN8.nBatch_131
  | 132 => RescuePlansN8.nBatch_132
  | 133 => RescuePlansN8.nBatch_133
  | 134 => RescuePlansN8.nBatch_134
  | 135 => RescuePlansN8.nBatch_135
  | 136 => RescuePlansN8.nBatch_136
  | 137 => RescuePlansN8.nBatch_137
  | 138 => RescuePlansN8.nBatch_138
  | 139 => RescuePlansN8.nBatch_139
  | 140 => RescuePlansN8.nBatch_140
  | 141 => RescuePlansN8.nBatch_141
  | 142 => RescuePlansN8.nBatch_142
  | 143 => RescuePlansN8.nBatch_143
  | 144 => RescuePlansN9.nBatch_144
  | 145 => RescuePlansN9.nBatch_145
  | 146 => RescuePlansN9.nBatch_146
  | 147 => RescuePlansN9.nBatch_147
  | 148 => RescuePlansN9.nBatch_148
  | 149 => RescuePlansN9.nBatch_149
  | 150 => RescuePlansN9.nBatch_150
  | 151 => RescuePlansN9.nBatch_151
  | 152 => RescuePlansN9.nBatch_152
  | 153 => RescuePlansN9.nBatch_153
  | 154 => RescuePlansN9.nBatch_154
  | 155 => RescuePlansN9.nBatch_155
  | 156 => RescuePlansN9.nBatch_156
  | 157 => RescuePlansN9.nBatch_157
  | 158 => RescuePlansN9.nBatch_158
  | 159 => RescuePlansN9.nBatch_159
  | 160 => RescuePlansN10.nBatch_160
  | 161 => RescuePlansN10.nBatch_161
  | 162 => RescuePlansN10.nBatch_162
  | 163 => RescuePlansN10.nBatch_163
  | _ => []

def normAt (i : ℕ) : NormalEntry := (normBatch (i / 32)).getD (i % 32) ⟨[], 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

theorem normBatch_ok (b : ℕ) : (normBatch b).all NormalEntry.ok = true := by
  by_cases h : b < 164
  · interval_cases b
    · exact RescuePlansN0.nBatch_0_ok
    · exact RescuePlansN0.nBatch_1_ok
    · exact RescuePlansN0.nBatch_2_ok
    · exact RescuePlansN0.nBatch_3_ok
    · exact RescuePlansN0.nBatch_4_ok
    · exact RescuePlansN0.nBatch_5_ok
    · exact RescuePlansN0.nBatch_6_ok
    · exact RescuePlansN0.nBatch_7_ok
    · exact RescuePlansN0.nBatch_8_ok
    · exact RescuePlansN0.nBatch_9_ok
    · exact RescuePlansN0.nBatch_10_ok
    · exact RescuePlansN0.nBatch_11_ok
    · exact RescuePlansN0.nBatch_12_ok
    · exact RescuePlansN0.nBatch_13_ok
    · exact RescuePlansN0.nBatch_14_ok
    · exact RescuePlansN0.nBatch_15_ok
    · exact RescuePlansN1.nBatch_16_ok
    · exact RescuePlansN1.nBatch_17_ok
    · exact RescuePlansN1.nBatch_18_ok
    · exact RescuePlansN1.nBatch_19_ok
    · exact RescuePlansN1.nBatch_20_ok
    · exact RescuePlansN1.nBatch_21_ok
    · exact RescuePlansN1.nBatch_22_ok
    · exact RescuePlansN1.nBatch_23_ok
    · exact RescuePlansN1.nBatch_24_ok
    · exact RescuePlansN1.nBatch_25_ok
    · exact RescuePlansN1.nBatch_26_ok
    · exact RescuePlansN1.nBatch_27_ok
    · exact RescuePlansN1.nBatch_28_ok
    · exact RescuePlansN1.nBatch_29_ok
    · exact RescuePlansN1.nBatch_30_ok
    · exact RescuePlansN1.nBatch_31_ok
    · exact RescuePlansN2.nBatch_32_ok
    · exact RescuePlansN2.nBatch_33_ok
    · exact RescuePlansN2.nBatch_34_ok
    · exact RescuePlansN2.nBatch_35_ok
    · exact RescuePlansN2.nBatch_36_ok
    · exact RescuePlansN2.nBatch_37_ok
    · exact RescuePlansN2.nBatch_38_ok
    · exact RescuePlansN2.nBatch_39_ok
    · exact RescuePlansN2.nBatch_40_ok
    · exact RescuePlansN2.nBatch_41_ok
    · exact RescuePlansN2.nBatch_42_ok
    · exact RescuePlansN2.nBatch_43_ok
    · exact RescuePlansN2.nBatch_44_ok
    · exact RescuePlansN2.nBatch_45_ok
    · exact RescuePlansN2.nBatch_46_ok
    · exact RescuePlansN2.nBatch_47_ok
    · exact RescuePlansN3.nBatch_48_ok
    · exact RescuePlansN3.nBatch_49_ok
    · exact RescuePlansN3.nBatch_50_ok
    · exact RescuePlansN3.nBatch_51_ok
    · exact RescuePlansN3.nBatch_52_ok
    · exact RescuePlansN3.nBatch_53_ok
    · exact RescuePlansN3.nBatch_54_ok
    · exact RescuePlansN3.nBatch_55_ok
    · exact RescuePlansN3.nBatch_56_ok
    · exact RescuePlansN3.nBatch_57_ok
    · exact RescuePlansN3.nBatch_58_ok
    · exact RescuePlansN3.nBatch_59_ok
    · exact RescuePlansN3.nBatch_60_ok
    · exact RescuePlansN3.nBatch_61_ok
    · exact RescuePlansN3.nBatch_62_ok
    · exact RescuePlansN3.nBatch_63_ok
    · exact RescuePlansN4.nBatch_64_ok
    · exact RescuePlansN4.nBatch_65_ok
    · exact RescuePlansN4.nBatch_66_ok
    · exact RescuePlansN4.nBatch_67_ok
    · exact RescuePlansN4.nBatch_68_ok
    · exact RescuePlansN4.nBatch_69_ok
    · exact RescuePlansN4.nBatch_70_ok
    · exact RescuePlansN4.nBatch_71_ok
    · exact RescuePlansN4.nBatch_72_ok
    · exact RescuePlansN4.nBatch_73_ok
    · exact RescuePlansN4.nBatch_74_ok
    · exact RescuePlansN4.nBatch_75_ok
    · exact RescuePlansN4.nBatch_76_ok
    · exact RescuePlansN4.nBatch_77_ok
    · exact RescuePlansN4.nBatch_78_ok
    · exact RescuePlansN4.nBatch_79_ok
    · exact RescuePlansN5.nBatch_80_ok
    · exact RescuePlansN5.nBatch_81_ok
    · exact RescuePlansN5.nBatch_82_ok
    · exact RescuePlansN5.nBatch_83_ok
    · exact RescuePlansN5.nBatch_84_ok
    · exact RescuePlansN5.nBatch_85_ok
    · exact RescuePlansN5.nBatch_86_ok
    · exact RescuePlansN5.nBatch_87_ok
    · exact RescuePlansN5.nBatch_88_ok
    · exact RescuePlansN5.nBatch_89_ok
    · exact RescuePlansN5.nBatch_90_ok
    · exact RescuePlansN5.nBatch_91_ok
    · exact RescuePlansN5.nBatch_92_ok
    · exact RescuePlansN5.nBatch_93_ok
    · exact RescuePlansN5.nBatch_94_ok
    · exact RescuePlansN5.nBatch_95_ok
    · exact RescuePlansN6.nBatch_96_ok
    · exact RescuePlansN6.nBatch_97_ok
    · exact RescuePlansN6.nBatch_98_ok
    · exact RescuePlansN6.nBatch_99_ok
    · exact RescuePlansN6.nBatch_100_ok
    · exact RescuePlansN6.nBatch_101_ok
    · exact RescuePlansN6.nBatch_102_ok
    · exact RescuePlansN6.nBatch_103_ok
    · exact RescuePlansN6.nBatch_104_ok
    · exact RescuePlansN6.nBatch_105_ok
    · exact RescuePlansN6.nBatch_106_ok
    · exact RescuePlansN6.nBatch_107_ok
    · exact RescuePlansN6.nBatch_108_ok
    · exact RescuePlansN6.nBatch_109_ok
    · exact RescuePlansN6.nBatch_110_ok
    · exact RescuePlansN6.nBatch_111_ok
    · exact RescuePlansN7.nBatch_112_ok
    · exact RescuePlansN7.nBatch_113_ok
    · exact RescuePlansN7.nBatch_114_ok
    · exact RescuePlansN7.nBatch_115_ok
    · exact RescuePlansN7.nBatch_116_ok
    · exact RescuePlansN7.nBatch_117_ok
    · exact RescuePlansN7.nBatch_118_ok
    · exact RescuePlansN7.nBatch_119_ok
    · exact RescuePlansN7.nBatch_120_ok
    · exact RescuePlansN7.nBatch_121_ok
    · exact RescuePlansN7.nBatch_122_ok
    · exact RescuePlansN7.nBatch_123_ok
    · exact RescuePlansN7.nBatch_124_ok
    · exact RescuePlansN7.nBatch_125_ok
    · exact RescuePlansN7.nBatch_126_ok
    · exact RescuePlansN7.nBatch_127_ok
    · exact RescuePlansN8.nBatch_128_ok
    · exact RescuePlansN8.nBatch_129_ok
    · exact RescuePlansN8.nBatch_130_ok
    · exact RescuePlansN8.nBatch_131_ok
    · exact RescuePlansN8.nBatch_132_ok
    · exact RescuePlansN8.nBatch_133_ok
    · exact RescuePlansN8.nBatch_134_ok
    · exact RescuePlansN8.nBatch_135_ok
    · exact RescuePlansN8.nBatch_136_ok
    · exact RescuePlansN8.nBatch_137_ok
    · exact RescuePlansN8.nBatch_138_ok
    · exact RescuePlansN8.nBatch_139_ok
    · exact RescuePlansN8.nBatch_140_ok
    · exact RescuePlansN8.nBatch_141_ok
    · exact RescuePlansN8.nBatch_142_ok
    · exact RescuePlansN8.nBatch_143_ok
    · exact RescuePlansN9.nBatch_144_ok
    · exact RescuePlansN9.nBatch_145_ok
    · exact RescuePlansN9.nBatch_146_ok
    · exact RescuePlansN9.nBatch_147_ok
    · exact RescuePlansN9.nBatch_148_ok
    · exact RescuePlansN9.nBatch_149_ok
    · exact RescuePlansN9.nBatch_150_ok
    · exact RescuePlansN9.nBatch_151_ok
    · exact RescuePlansN9.nBatch_152_ok
    · exact RescuePlansN9.nBatch_153_ok
    · exact RescuePlansN9.nBatch_154_ok
    · exact RescuePlansN9.nBatch_155_ok
    · exact RescuePlansN9.nBatch_156_ok
    · exact RescuePlansN9.nBatch_157_ok
    · exact RescuePlansN9.nBatch_158_ok
    · exact RescuePlansN9.nBatch_159_ok
    · exact RescuePlansN10.nBatch_160_ok
    · exact RescuePlansN10.nBatch_161_ok
    · exact RescuePlansN10.nBatch_162_ok
    · exact RescuePlansN10.nBatch_163_ok
  · unfold normBatch; split <;> first | omega | rfl

theorem normAt_ok {i : ℕ} (hi : i < numNorm) : (normAt i).ok = true := by
  dsimp only [numNorm] at hi
  have hlen : i % 32 < (normBatch (i / 32)).length := by
    have hb : i / 32 < 164 := by omega
    interval_cases hdv : i / 32
    · have : (normBatch 0).length = 32 := rfl; omega
    · have : (normBatch 1).length = 32 := rfl; omega
    · have : (normBatch 2).length = 32 := rfl; omega
    · have : (normBatch 3).length = 32 := rfl; omega
    · have : (normBatch 4).length = 32 := rfl; omega
    · have : (normBatch 5).length = 32 := rfl; omega
    · have : (normBatch 6).length = 32 := rfl; omega
    · have : (normBatch 7).length = 32 := rfl; omega
    · have : (normBatch 8).length = 32 := rfl; omega
    · have : (normBatch 9).length = 32 := rfl; omega
    · have : (normBatch 10).length = 32 := rfl; omega
    · have : (normBatch 11).length = 32 := rfl; omega
    · have : (normBatch 12).length = 32 := rfl; omega
    · have : (normBatch 13).length = 32 := rfl; omega
    · have : (normBatch 14).length = 32 := rfl; omega
    · have : (normBatch 15).length = 32 := rfl; omega
    · have : (normBatch 16).length = 32 := rfl; omega
    · have : (normBatch 17).length = 32 := rfl; omega
    · have : (normBatch 18).length = 32 := rfl; omega
    · have : (normBatch 19).length = 32 := rfl; omega
    · have : (normBatch 20).length = 32 := rfl; omega
    · have : (normBatch 21).length = 32 := rfl; omega
    · have : (normBatch 22).length = 32 := rfl; omega
    · have : (normBatch 23).length = 32 := rfl; omega
    · have : (normBatch 24).length = 32 := rfl; omega
    · have : (normBatch 25).length = 32 := rfl; omega
    · have : (normBatch 26).length = 32 := rfl; omega
    · have : (normBatch 27).length = 32 := rfl; omega
    · have : (normBatch 28).length = 32 := rfl; omega
    · have : (normBatch 29).length = 32 := rfl; omega
    · have : (normBatch 30).length = 32 := rfl; omega
    · have : (normBatch 31).length = 32 := rfl; omega
    · have : (normBatch 32).length = 32 := rfl; omega
    · have : (normBatch 33).length = 32 := rfl; omega
    · have : (normBatch 34).length = 32 := rfl; omega
    · have : (normBatch 35).length = 32 := rfl; omega
    · have : (normBatch 36).length = 32 := rfl; omega
    · have : (normBatch 37).length = 32 := rfl; omega
    · have : (normBatch 38).length = 32 := rfl; omega
    · have : (normBatch 39).length = 32 := rfl; omega
    · have : (normBatch 40).length = 32 := rfl; omega
    · have : (normBatch 41).length = 32 := rfl; omega
    · have : (normBatch 42).length = 32 := rfl; omega
    · have : (normBatch 43).length = 32 := rfl; omega
    · have : (normBatch 44).length = 32 := rfl; omega
    · have : (normBatch 45).length = 32 := rfl; omega
    · have : (normBatch 46).length = 32 := rfl; omega
    · have : (normBatch 47).length = 32 := rfl; omega
    · have : (normBatch 48).length = 32 := rfl; omega
    · have : (normBatch 49).length = 32 := rfl; omega
    · have : (normBatch 50).length = 32 := rfl; omega
    · have : (normBatch 51).length = 32 := rfl; omega
    · have : (normBatch 52).length = 32 := rfl; omega
    · have : (normBatch 53).length = 32 := rfl; omega
    · have : (normBatch 54).length = 32 := rfl; omega
    · have : (normBatch 55).length = 32 := rfl; omega
    · have : (normBatch 56).length = 32 := rfl; omega
    · have : (normBatch 57).length = 32 := rfl; omega
    · have : (normBatch 58).length = 32 := rfl; omega
    · have : (normBatch 59).length = 32 := rfl; omega
    · have : (normBatch 60).length = 32 := rfl; omega
    · have : (normBatch 61).length = 32 := rfl; omega
    · have : (normBatch 62).length = 32 := rfl; omega
    · have : (normBatch 63).length = 32 := rfl; omega
    · have : (normBatch 64).length = 32 := rfl; omega
    · have : (normBatch 65).length = 32 := rfl; omega
    · have : (normBatch 66).length = 32 := rfl; omega
    · have : (normBatch 67).length = 32 := rfl; omega
    · have : (normBatch 68).length = 32 := rfl; omega
    · have : (normBatch 69).length = 32 := rfl; omega
    · have : (normBatch 70).length = 32 := rfl; omega
    · have : (normBatch 71).length = 32 := rfl; omega
    · have : (normBatch 72).length = 32 := rfl; omega
    · have : (normBatch 73).length = 32 := rfl; omega
    · have : (normBatch 74).length = 32 := rfl; omega
    · have : (normBatch 75).length = 32 := rfl; omega
    · have : (normBatch 76).length = 32 := rfl; omega
    · have : (normBatch 77).length = 32 := rfl; omega
    · have : (normBatch 78).length = 32 := rfl; omega
    · have : (normBatch 79).length = 32 := rfl; omega
    · have : (normBatch 80).length = 32 := rfl; omega
    · have : (normBatch 81).length = 32 := rfl; omega
    · have : (normBatch 82).length = 32 := rfl; omega
    · have : (normBatch 83).length = 32 := rfl; omega
    · have : (normBatch 84).length = 32 := rfl; omega
    · have : (normBatch 85).length = 32 := rfl; omega
    · have : (normBatch 86).length = 32 := rfl; omega
    · have : (normBatch 87).length = 32 := rfl; omega
    · have : (normBatch 88).length = 32 := rfl; omega
    · have : (normBatch 89).length = 32 := rfl; omega
    · have : (normBatch 90).length = 32 := rfl; omega
    · have : (normBatch 91).length = 32 := rfl; omega
    · have : (normBatch 92).length = 32 := rfl; omega
    · have : (normBatch 93).length = 32 := rfl; omega
    · have : (normBatch 94).length = 32 := rfl; omega
    · have : (normBatch 95).length = 32 := rfl; omega
    · have : (normBatch 96).length = 32 := rfl; omega
    · have : (normBatch 97).length = 32 := rfl; omega
    · have : (normBatch 98).length = 32 := rfl; omega
    · have : (normBatch 99).length = 32 := rfl; omega
    · have : (normBatch 100).length = 32 := rfl; omega
    · have : (normBatch 101).length = 32 := rfl; omega
    · have : (normBatch 102).length = 32 := rfl; omega
    · have : (normBatch 103).length = 32 := rfl; omega
    · have : (normBatch 104).length = 32 := rfl; omega
    · have : (normBatch 105).length = 32 := rfl; omega
    · have : (normBatch 106).length = 32 := rfl; omega
    · have : (normBatch 107).length = 32 := rfl; omega
    · have : (normBatch 108).length = 32 := rfl; omega
    · have : (normBatch 109).length = 32 := rfl; omega
    · have : (normBatch 110).length = 32 := rfl; omega
    · have : (normBatch 111).length = 32 := rfl; omega
    · have : (normBatch 112).length = 32 := rfl; omega
    · have : (normBatch 113).length = 32 := rfl; omega
    · have : (normBatch 114).length = 32 := rfl; omega
    · have : (normBatch 115).length = 32 := rfl; omega
    · have : (normBatch 116).length = 32 := rfl; omega
    · have : (normBatch 117).length = 32 := rfl; omega
    · have : (normBatch 118).length = 32 := rfl; omega
    · have : (normBatch 119).length = 32 := rfl; omega
    · have : (normBatch 120).length = 32 := rfl; omega
    · have : (normBatch 121).length = 32 := rfl; omega
    · have : (normBatch 122).length = 32 := rfl; omega
    · have : (normBatch 123).length = 32 := rfl; omega
    · have : (normBatch 124).length = 32 := rfl; omega
    · have : (normBatch 125).length = 32 := rfl; omega
    · have : (normBatch 126).length = 32 := rfl; omega
    · have : (normBatch 127).length = 32 := rfl; omega
    · have : (normBatch 128).length = 32 := rfl; omega
    · have : (normBatch 129).length = 32 := rfl; omega
    · have : (normBatch 130).length = 32 := rfl; omega
    · have : (normBatch 131).length = 32 := rfl; omega
    · have : (normBatch 132).length = 32 := rfl; omega
    · have : (normBatch 133).length = 32 := rfl; omega
    · have : (normBatch 134).length = 32 := rfl; omega
    · have : (normBatch 135).length = 32 := rfl; omega
    · have : (normBatch 136).length = 32 := rfl; omega
    · have : (normBatch 137).length = 32 := rfl; omega
    · have : (normBatch 138).length = 32 := rfl; omega
    · have : (normBatch 139).length = 32 := rfl; omega
    · have : (normBatch 140).length = 32 := rfl; omega
    · have : (normBatch 141).length = 32 := rfl; omega
    · have : (normBatch 142).length = 32 := rfl; omega
    · have : (normBatch 143).length = 32 := rfl; omega
    · have : (normBatch 144).length = 32 := rfl; omega
    · have : (normBatch 145).length = 32 := rfl; omega
    · have : (normBatch 146).length = 32 := rfl; omega
    · have : (normBatch 147).length = 32 := rfl; omega
    · have : (normBatch 148).length = 32 := rfl; omega
    · have : (normBatch 149).length = 32 := rfl; omega
    · have : (normBatch 150).length = 32 := rfl; omega
    · have : (normBatch 151).length = 32 := rfl; omega
    · have : (normBatch 152).length = 32 := rfl; omega
    · have : (normBatch 153).length = 32 := rfl; omega
    · have : (normBatch 154).length = 32 := rfl; omega
    · have : (normBatch 155).length = 32 := rfl; omega
    · have : (normBatch 156).length = 32 := rfl; omega
    · have : (normBatch 157).length = 32 := rfl; omega
    · have : (normBatch 158).length = 32 := rfl; omega
    · have : (normBatch 159).length = 32 := rfl; omega
    · have : (normBatch 160).length = 32 := rfl; omega
    · have : (normBatch 161).length = 32 := rfl; omega
    · have : (normBatch 162).length = 32 := rfl; omega
    · have : (normBatch 163).length = 12 := rfl; omega
  unfold normAt
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.all_eq_true.mp (normBatch_ok (i / 32)) _ (List.getElem_mem hlen)

end Koala6978.Band78A1.RescuePlans
