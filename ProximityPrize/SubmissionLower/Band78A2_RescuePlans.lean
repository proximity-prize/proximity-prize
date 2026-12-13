import ProximityPrize.SubmissionLower.Band78A2_RescuePlansE0
import ProximityPrize.SubmissionLower.Band78A2_RescuePlansE1
import ProximityPrize.SubmissionLower.Band78A2_RescuePlansE2
import ProximityPrize.SubmissionLower.Band78A2_RescuePlansN0
import ProximityPrize.SubmissionLower.Band78A2_RescuePlansN1
import ProximityPrize.SubmissionLower.Band78A2_RescuePlansN2

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A2.RescuePlans

abbrev numEarly : ℕ := 2569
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
  | 16 => RescuePlansE0.eBatch_16
  | 17 => RescuePlansE0.eBatch_17
  | 18 => RescuePlansE0.eBatch_18
  | 19 => RescuePlansE0.eBatch_19
  | 20 => RescuePlansE0.eBatch_20
  | 21 => RescuePlansE0.eBatch_21
  | 22 => RescuePlansE0.eBatch_22
  | 23 => RescuePlansE0.eBatch_23
  | 24 => RescuePlansE0.eBatch_24
  | 25 => RescuePlansE0.eBatch_25
  | 26 => RescuePlansE0.eBatch_26
  | 27 => RescuePlansE0.eBatch_27
  | 28 => RescuePlansE0.eBatch_28
  | 29 => RescuePlansE0.eBatch_29
  | 30 => RescuePlansE0.eBatch_30
  | 31 => RescuePlansE0.eBatch_31
  | 32 => RescuePlansE0.eBatch_32
  | 33 => RescuePlansE0.eBatch_33
  | 34 => RescuePlansE0.eBatch_34
  | 35 => RescuePlansE0.eBatch_35
  | 36 => RescuePlansE0.eBatch_36
  | 37 => RescuePlansE0.eBatch_37
  | 38 => RescuePlansE0.eBatch_38
  | 39 => RescuePlansE0.eBatch_39
  | 40 => RescuePlansE1.eBatch_40
  | 41 => RescuePlansE1.eBatch_41
  | 42 => RescuePlansE1.eBatch_42
  | 43 => RescuePlansE1.eBatch_43
  | 44 => RescuePlansE1.eBatch_44
  | 45 => RescuePlansE1.eBatch_45
  | 46 => RescuePlansE1.eBatch_46
  | 47 => RescuePlansE1.eBatch_47
  | 48 => RescuePlansE1.eBatch_48
  | 49 => RescuePlansE1.eBatch_49
  | 50 => RescuePlansE1.eBatch_50
  | 51 => RescuePlansE1.eBatch_51
  | 52 => RescuePlansE1.eBatch_52
  | 53 => RescuePlansE1.eBatch_53
  | 54 => RescuePlansE1.eBatch_54
  | 55 => RescuePlansE1.eBatch_55
  | 56 => RescuePlansE1.eBatch_56
  | 57 => RescuePlansE1.eBatch_57
  | 58 => RescuePlansE1.eBatch_58
  | 59 => RescuePlansE1.eBatch_59
  | 60 => RescuePlansE1.eBatch_60
  | 61 => RescuePlansE1.eBatch_61
  | 62 => RescuePlansE1.eBatch_62
  | 63 => RescuePlansE1.eBatch_63
  | 64 => RescuePlansE1.eBatch_64
  | 65 => RescuePlansE1.eBatch_65
  | 66 => RescuePlansE1.eBatch_66
  | 67 => RescuePlansE1.eBatch_67
  | 68 => RescuePlansE1.eBatch_68
  | 69 => RescuePlansE1.eBatch_69
  | 70 => RescuePlansE1.eBatch_70
  | 71 => RescuePlansE1.eBatch_71
  | 72 => RescuePlansE1.eBatch_72
  | 73 => RescuePlansE1.eBatch_73
  | 74 => RescuePlansE1.eBatch_74
  | 75 => RescuePlansE1.eBatch_75
  | 76 => RescuePlansE1.eBatch_76
  | 77 => RescuePlansE1.eBatch_77
  | 78 => RescuePlansE1.eBatch_78
  | 79 => RescuePlansE1.eBatch_79
  | 80 => RescuePlansE2.eBatch_80
  | _ => []

def earlyAt (i : ℕ) : EarlyEntry := (earlyBatch (i / 32)).getD (i % 32) ⟨[], 2, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem earlyBatch_ok (b : ℕ) : (earlyBatch b).all EarlyEntry.ok = true := by
  by_cases h : b < 81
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
    · exact RescuePlansE0.eBatch_16_ok
    · exact RescuePlansE0.eBatch_17_ok
    · exact RescuePlansE0.eBatch_18_ok
    · exact RescuePlansE0.eBatch_19_ok
    · exact RescuePlansE0.eBatch_20_ok
    · exact RescuePlansE0.eBatch_21_ok
    · exact RescuePlansE0.eBatch_22_ok
    · exact RescuePlansE0.eBatch_23_ok
    · exact RescuePlansE0.eBatch_24_ok
    · exact RescuePlansE0.eBatch_25_ok
    · exact RescuePlansE0.eBatch_26_ok
    · exact RescuePlansE0.eBatch_27_ok
    · exact RescuePlansE0.eBatch_28_ok
    · exact RescuePlansE0.eBatch_29_ok
    · exact RescuePlansE0.eBatch_30_ok
    · exact RescuePlansE0.eBatch_31_ok
    · exact RescuePlansE0.eBatch_32_ok
    · exact RescuePlansE0.eBatch_33_ok
    · exact RescuePlansE0.eBatch_34_ok
    · exact RescuePlansE0.eBatch_35_ok
    · exact RescuePlansE0.eBatch_36_ok
    · exact RescuePlansE0.eBatch_37_ok
    · exact RescuePlansE0.eBatch_38_ok
    · exact RescuePlansE0.eBatch_39_ok
    · exact RescuePlansE1.eBatch_40_ok
    · exact RescuePlansE1.eBatch_41_ok
    · exact RescuePlansE1.eBatch_42_ok
    · exact RescuePlansE1.eBatch_43_ok
    · exact RescuePlansE1.eBatch_44_ok
    · exact RescuePlansE1.eBatch_45_ok
    · exact RescuePlansE1.eBatch_46_ok
    · exact RescuePlansE1.eBatch_47_ok
    · exact RescuePlansE1.eBatch_48_ok
    · exact RescuePlansE1.eBatch_49_ok
    · exact RescuePlansE1.eBatch_50_ok
    · exact RescuePlansE1.eBatch_51_ok
    · exact RescuePlansE1.eBatch_52_ok
    · exact RescuePlansE1.eBatch_53_ok
    · exact RescuePlansE1.eBatch_54_ok
    · exact RescuePlansE1.eBatch_55_ok
    · exact RescuePlansE1.eBatch_56_ok
    · exact RescuePlansE1.eBatch_57_ok
    · exact RescuePlansE1.eBatch_58_ok
    · exact RescuePlansE1.eBatch_59_ok
    · exact RescuePlansE1.eBatch_60_ok
    · exact RescuePlansE1.eBatch_61_ok
    · exact RescuePlansE1.eBatch_62_ok
    · exact RescuePlansE1.eBatch_63_ok
    · exact RescuePlansE1.eBatch_64_ok
    · exact RescuePlansE1.eBatch_65_ok
    · exact RescuePlansE1.eBatch_66_ok
    · exact RescuePlansE1.eBatch_67_ok
    · exact RescuePlansE1.eBatch_68_ok
    · exact RescuePlansE1.eBatch_69_ok
    · exact RescuePlansE1.eBatch_70_ok
    · exact RescuePlansE1.eBatch_71_ok
    · exact RescuePlansE1.eBatch_72_ok
    · exact RescuePlansE1.eBatch_73_ok
    · exact RescuePlansE1.eBatch_74_ok
    · exact RescuePlansE1.eBatch_75_ok
    · exact RescuePlansE1.eBatch_76_ok
    · exact RescuePlansE1.eBatch_77_ok
    · exact RescuePlansE1.eBatch_78_ok
    · exact RescuePlansE1.eBatch_79_ok
    · exact RescuePlansE2.eBatch_80_ok
  · unfold earlyBatch; split <;> first | omega | rfl

theorem earlyAt_ok {i : ℕ} (hi : i < numEarly) : (earlyAt i).ok = true := by
  dsimp only [numEarly] at hi
  have hlen : i % 32 < (earlyBatch (i / 32)).length := by
    have hb : i / 32 < 81 := by omega
    have hq : i / 32 < 81 := hb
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
    · have : (earlyBatch 80).length = 9 := rfl; omega
  unfold earlyAt
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.all_eq_true.mp (earlyBatch_ok (i / 32)) _ (List.getElem_mem hlen)

abbrev numNorm : ℕ := 3673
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
  | 16 => RescuePlansN0.nBatch_16
  | 17 => RescuePlansN0.nBatch_17
  | 18 => RescuePlansN0.nBatch_18
  | 19 => RescuePlansN0.nBatch_19
  | 20 => RescuePlansN0.nBatch_20
  | 21 => RescuePlansN0.nBatch_21
  | 22 => RescuePlansN0.nBatch_22
  | 23 => RescuePlansN0.nBatch_23
  | 24 => RescuePlansN0.nBatch_24
  | 25 => RescuePlansN0.nBatch_25
  | 26 => RescuePlansN0.nBatch_26
  | 27 => RescuePlansN0.nBatch_27
  | 28 => RescuePlansN0.nBatch_28
  | 29 => RescuePlansN0.nBatch_29
  | 30 => RescuePlansN0.nBatch_30
  | 31 => RescuePlansN0.nBatch_31
  | 32 => RescuePlansN0.nBatch_32
  | 33 => RescuePlansN0.nBatch_33
  | 34 => RescuePlansN0.nBatch_34
  | 35 => RescuePlansN0.nBatch_35
  | 36 => RescuePlansN0.nBatch_36
  | 37 => RescuePlansN0.nBatch_37
  | 38 => RescuePlansN0.nBatch_38
  | 39 => RescuePlansN0.nBatch_39
  | 40 => RescuePlansN1.nBatch_40
  | 41 => RescuePlansN1.nBatch_41
  | 42 => RescuePlansN1.nBatch_42
  | 43 => RescuePlansN1.nBatch_43
  | 44 => RescuePlansN1.nBatch_44
  | 45 => RescuePlansN1.nBatch_45
  | 46 => RescuePlansN1.nBatch_46
  | 47 => RescuePlansN1.nBatch_47
  | 48 => RescuePlansN1.nBatch_48
  | 49 => RescuePlansN1.nBatch_49
  | 50 => RescuePlansN1.nBatch_50
  | 51 => RescuePlansN1.nBatch_51
  | 52 => RescuePlansN1.nBatch_52
  | 53 => RescuePlansN1.nBatch_53
  | 54 => RescuePlansN1.nBatch_54
  | 55 => RescuePlansN1.nBatch_55
  | 56 => RescuePlansN1.nBatch_56
  | 57 => RescuePlansN1.nBatch_57
  | 58 => RescuePlansN1.nBatch_58
  | 59 => RescuePlansN1.nBatch_59
  | 60 => RescuePlansN1.nBatch_60
  | 61 => RescuePlansN1.nBatch_61
  | 62 => RescuePlansN1.nBatch_62
  | 63 => RescuePlansN1.nBatch_63
  | 64 => RescuePlansN1.nBatch_64
  | 65 => RescuePlansN1.nBatch_65
  | 66 => RescuePlansN1.nBatch_66
  | 67 => RescuePlansN1.nBatch_67
  | 68 => RescuePlansN1.nBatch_68
  | 69 => RescuePlansN1.nBatch_69
  | 70 => RescuePlansN1.nBatch_70
  | 71 => RescuePlansN1.nBatch_71
  | 72 => RescuePlansN1.nBatch_72
  | 73 => RescuePlansN1.nBatch_73
  | 74 => RescuePlansN1.nBatch_74
  | 75 => RescuePlansN1.nBatch_75
  | 76 => RescuePlansN1.nBatch_76
  | 77 => RescuePlansN1.nBatch_77
  | 78 => RescuePlansN1.nBatch_78
  | 79 => RescuePlansN1.nBatch_79
  | 80 => RescuePlansN2.nBatch_80
  | 81 => RescuePlansN2.nBatch_81
  | 82 => RescuePlansN2.nBatch_82
  | 83 => RescuePlansN2.nBatch_83
  | 84 => RescuePlansN2.nBatch_84
  | 85 => RescuePlansN2.nBatch_85
  | 86 => RescuePlansN2.nBatch_86
  | 87 => RescuePlansN2.nBatch_87
  | 88 => RescuePlansN2.nBatch_88
  | 89 => RescuePlansN2.nBatch_89
  | 90 => RescuePlansN2.nBatch_90
  | 91 => RescuePlansN2.nBatch_91
  | 92 => RescuePlansN2.nBatch_92
  | 93 => RescuePlansN2.nBatch_93
  | 94 => RescuePlansN2.nBatch_94
  | 95 => RescuePlansN2.nBatch_95
  | 96 => RescuePlansN2.nBatch_96
  | 97 => RescuePlansN2.nBatch_97
  | 98 => RescuePlansN2.nBatch_98
  | 99 => RescuePlansN2.nBatch_99
  | 100 => RescuePlansN2.nBatch_100
  | 101 => RescuePlansN2.nBatch_101
  | 102 => RescuePlansN2.nBatch_102
  | 103 => RescuePlansN2.nBatch_103
  | 104 => RescuePlansN2.nBatch_104
  | 105 => RescuePlansN2.nBatch_105
  | 106 => RescuePlansN2.nBatch_106
  | 107 => RescuePlansN2.nBatch_107
  | 108 => RescuePlansN2.nBatch_108
  | 109 => RescuePlansN2.nBatch_109
  | 110 => RescuePlansN2.nBatch_110
  | 111 => RescuePlansN2.nBatch_111
  | 112 => RescuePlansN2.nBatch_112
  | 113 => RescuePlansN2.nBatch_113
  | 114 => RescuePlansN2.nBatch_114
  | _ => []

def normAt (i : ℕ) : NormalEntry := (normBatch (i / 32)).getD (i % 32) ⟨[], 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩

theorem normBatch_ok (b : ℕ) : (normBatch b).all NormalEntry.ok = true := by
  by_cases h : b < 115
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
    · exact RescuePlansN0.nBatch_16_ok
    · exact RescuePlansN0.nBatch_17_ok
    · exact RescuePlansN0.nBatch_18_ok
    · exact RescuePlansN0.nBatch_19_ok
    · exact RescuePlansN0.nBatch_20_ok
    · exact RescuePlansN0.nBatch_21_ok
    · exact RescuePlansN0.nBatch_22_ok
    · exact RescuePlansN0.nBatch_23_ok
    · exact RescuePlansN0.nBatch_24_ok
    · exact RescuePlansN0.nBatch_25_ok
    · exact RescuePlansN0.nBatch_26_ok
    · exact RescuePlansN0.nBatch_27_ok
    · exact RescuePlansN0.nBatch_28_ok
    · exact RescuePlansN0.nBatch_29_ok
    · exact RescuePlansN0.nBatch_30_ok
    · exact RescuePlansN0.nBatch_31_ok
    · exact RescuePlansN0.nBatch_32_ok
    · exact RescuePlansN0.nBatch_33_ok
    · exact RescuePlansN0.nBatch_34_ok
    · exact RescuePlansN0.nBatch_35_ok
    · exact RescuePlansN0.nBatch_36_ok
    · exact RescuePlansN0.nBatch_37_ok
    · exact RescuePlansN0.nBatch_38_ok
    · exact RescuePlansN0.nBatch_39_ok
    · exact RescuePlansN1.nBatch_40_ok
    · exact RescuePlansN1.nBatch_41_ok
    · exact RescuePlansN1.nBatch_42_ok
    · exact RescuePlansN1.nBatch_43_ok
    · exact RescuePlansN1.nBatch_44_ok
    · exact RescuePlansN1.nBatch_45_ok
    · exact RescuePlansN1.nBatch_46_ok
    · exact RescuePlansN1.nBatch_47_ok
    · exact RescuePlansN1.nBatch_48_ok
    · exact RescuePlansN1.nBatch_49_ok
    · exact RescuePlansN1.nBatch_50_ok
    · exact RescuePlansN1.nBatch_51_ok
    · exact RescuePlansN1.nBatch_52_ok
    · exact RescuePlansN1.nBatch_53_ok
    · exact RescuePlansN1.nBatch_54_ok
    · exact RescuePlansN1.nBatch_55_ok
    · exact RescuePlansN1.nBatch_56_ok
    · exact RescuePlansN1.nBatch_57_ok
    · exact RescuePlansN1.nBatch_58_ok
    · exact RescuePlansN1.nBatch_59_ok
    · exact RescuePlansN1.nBatch_60_ok
    · exact RescuePlansN1.nBatch_61_ok
    · exact RescuePlansN1.nBatch_62_ok
    · exact RescuePlansN1.nBatch_63_ok
    · exact RescuePlansN1.nBatch_64_ok
    · exact RescuePlansN1.nBatch_65_ok
    · exact RescuePlansN1.nBatch_66_ok
    · exact RescuePlansN1.nBatch_67_ok
    · exact RescuePlansN1.nBatch_68_ok
    · exact RescuePlansN1.nBatch_69_ok
    · exact RescuePlansN1.nBatch_70_ok
    · exact RescuePlansN1.nBatch_71_ok
    · exact RescuePlansN1.nBatch_72_ok
    · exact RescuePlansN1.nBatch_73_ok
    · exact RescuePlansN1.nBatch_74_ok
    · exact RescuePlansN1.nBatch_75_ok
    · exact RescuePlansN1.nBatch_76_ok
    · exact RescuePlansN1.nBatch_77_ok
    · exact RescuePlansN1.nBatch_78_ok
    · exact RescuePlansN1.nBatch_79_ok
    · exact RescuePlansN2.nBatch_80_ok
    · exact RescuePlansN2.nBatch_81_ok
    · exact RescuePlansN2.nBatch_82_ok
    · exact RescuePlansN2.nBatch_83_ok
    · exact RescuePlansN2.nBatch_84_ok
    · exact RescuePlansN2.nBatch_85_ok
    · exact RescuePlansN2.nBatch_86_ok
    · exact RescuePlansN2.nBatch_87_ok
    · exact RescuePlansN2.nBatch_88_ok
    · exact RescuePlansN2.nBatch_89_ok
    · exact RescuePlansN2.nBatch_90_ok
    · exact RescuePlansN2.nBatch_91_ok
    · exact RescuePlansN2.nBatch_92_ok
    · exact RescuePlansN2.nBatch_93_ok
    · exact RescuePlansN2.nBatch_94_ok
    · exact RescuePlansN2.nBatch_95_ok
    · exact RescuePlansN2.nBatch_96_ok
    · exact RescuePlansN2.nBatch_97_ok
    · exact RescuePlansN2.nBatch_98_ok
    · exact RescuePlansN2.nBatch_99_ok
    · exact RescuePlansN2.nBatch_100_ok
    · exact RescuePlansN2.nBatch_101_ok
    · exact RescuePlansN2.nBatch_102_ok
    · exact RescuePlansN2.nBatch_103_ok
    · exact RescuePlansN2.nBatch_104_ok
    · exact RescuePlansN2.nBatch_105_ok
    · exact RescuePlansN2.nBatch_106_ok
    · exact RescuePlansN2.nBatch_107_ok
    · exact RescuePlansN2.nBatch_108_ok
    · exact RescuePlansN2.nBatch_109_ok
    · exact RescuePlansN2.nBatch_110_ok
    · exact RescuePlansN2.nBatch_111_ok
    · exact RescuePlansN2.nBatch_112_ok
    · exact RescuePlansN2.nBatch_113_ok
    · exact RescuePlansN2.nBatch_114_ok
  · unfold normBatch; split <;> first | omega | rfl

theorem normAt_ok {i : ℕ} (hi : i < numNorm) : (normAt i).ok = true := by
  dsimp only [numNorm] at hi
  have hlen : i % 32 < (normBatch (i / 32)).length := by
    have hb : i / 32 < 115 := by omega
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
    · have : (normBatch 114).length = 25 := rfl; omega
  unfold normAt
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.all_eq_true.mp (normBatch_ok (i / 32)) _ (List.getElem_mem hlen)

end Koala6978.Band78A2.RescuePlans
