import ProximityPrize.SubmissionLower.ScalarCore6978
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Re-optimized Hall cuts for the locked 69.83 order-two scalar source.

Same source, same `block_rank_le_cut` / `rank_le_cut` / `rank_le_nominal_cut` lemmas as
`ScalarGrade6978` (credit: public 69.80/69.83 lower trees); here every `(q, u)` uses the
best cut threshold `t < 40` instead of 20 hand-picked ones.  Prefix rank drops from
`580719` to `580536`, enough for the scalar interpolant at agreement `179594`
(needs `≤ 580663`). -/

namespace Koala6984.ScalarCore
open Koala6978.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

-- 75 Hall cuts with optimized thresholds.
def bestT : ℕ → ℕ → Option ℕ
  | 76, 10 => some 1
  | 77, 9 => some 3
  | 78, 9 => some 2
  | 79, 8 => some 4
  | 79, 9 => some 1
  | 80, 8 => some 3
  | 81, 7 => some 5
  | 81, 8 => some 2
  | 82, 7 => some 4
  | 82, 8 => some 1
  | 83, 6 => some 6
  | 83, 7 => some 3
  | 84, 6 => some 5
  | 84, 7 => some 2
  | 85, 5 => some 7
  | 85, 6 => some 4
  | 85, 7 => some 1
  | 86, 5 => some 6
  | 86, 6 => some 3
  | 87, 4 => some 8
  | 87, 5 => some 5
  | 87, 6 => some 2
  | 88, 4 => some 7
  | 88, 5 => some 4
  | 88, 6 => some 1
  | 89, 3 => some 9
  | 89, 4 => some 6
  | 89, 5 => some 3
  | 90, 3 => some 8
  | 90, 4 => some 5
  | 90, 5 => some 2
  | 91, 2 => some 10
  | 91, 3 => some 7
  | 91, 4 => some 4
  | 91, 5 => some 1
  | 92, 2 => some 9
  | 92, 3 => some 6
  | 92, 4 => some 3
  | 93, 1 => some 11
  | 93, 2 => some 8
  | 93, 3 => some 5
  | 93, 4 => some 2
  | 94, 1 => some 10
  | 94, 2 => some 7
  | 94, 3 => some 4
  | 94, 4 => some 1
  | 95, 0 => some 12
  | 95, 1 => some 9
  | 95, 2 => some 6
  | 95, 3 => some 3
  | 96, 0 => some 11
  | 96, 1 => some 8
  | 96, 2 => some 5
  | 96, 3 => some 2
  | 97, 0 => some 10
  | 97, 1 => some 7
  | 97, 2 => some 4
  | 97, 3 => some 1
  | 98, 0 => some 9
  | 98, 1 => some 6
  | 98, 2 => some 3
  | 99, 0 => some 8
  | 99, 1 => some 5
  | 99, 2 => some 2
  | 100, 0 => some 7
  | 100, 1 => some 4
  | 100, 2 => some 1
  | 101, 0 => some 6
  | 101, 1 => some 3
  | 102, 0 => some 5
  | 102, 1 => some 2
  | 103, 0 => some 4
  | 103, 1 => some 1
  | 104, 0 => some 3
  | 105, 0 => some 2
  | _, _ => none

def allowance (q u : ℕ) : ℕ :=
  (bestT q u).elim (nominalCut q u) (fun t => cutRows q u t + cutCols q u t)

theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 32)).rank ≤ allowance q u := by
  unfold allowance
  cases bestT q u with
  | none => exact (block_rank_le_cut q u).trans (rank_le_nominal_cut q u)
  | some t => exact (block_rank_le_cut q u).trans (rank_le_cut q u t)

def grade (q : ℕ) := total (allowance q) (109 - q)
def gradeTable : Fin 106 → ℕ := ![77, 228, 450, 740, 1095, 1512, 1988, 2520, 3105, 3740, 4422, 5148, 5915, 6720, 7560, 8370, 9150, 9901, 10622, 11255, 11802, 12267, 12653, 12963, 13200, 13367, 13467, 13503, 13478, 13395, 13257, 13067, 12828, 12543, 12258, 11973, 11688, 11403, 11118, 10833, 10548, 10263, 9978, 9693, 9408, 9123, 8839, 8556, 8275, 7996, 7720, 7447, 7175, 6906, 6641, 6381, 6125, 5870, 5621, 5378, 5138, 4902, 4673, 4448, 4227, 4014, 3804, 3600, 3404, 3209, 3024, 2842, 2667, 2498, 2334, 2178, 2024, 1880, 1738, 1604, 1475, 1352, 1235, 1123, 1018, 917, 824, 734, 652, 574, 503, 436, 376, 320, 270, 225, 185, 150, 120, 94, 72, 54, 39, 27, 18, 11]
private theorem grade_0 : grade 0 = 77 := by decide +kernel
private theorem grade_1 : grade 1 = 228 := by decide +kernel
private theorem grade_2 : grade 2 = 450 := by decide +kernel
private theorem grade_3 : grade 3 = 740 := by decide +kernel
private theorem grade_4 : grade 4 = 1095 := by decide +kernel
private theorem grade_5 : grade 5 = 1512 := by decide +kernel
private theorem grade_6 : grade 6 = 1988 := by decide +kernel
private theorem grade_7 : grade 7 = 2520 := by decide +kernel
private theorem grade_8 : grade 8 = 3105 := by decide +kernel
private theorem grade_9 : grade 9 = 3740 := by decide +kernel
private theorem grade_10 : grade 10 = 4422 := by decide +kernel
private theorem grade_11 : grade 11 = 5148 := by decide +kernel
private theorem grade_12 : grade 12 = 5915 := by decide +kernel
private theorem grade_13 : grade 13 = 6720 := by decide +kernel
private theorem grade_14 : grade 14 = 7560 := by decide +kernel
private theorem grade_15 : grade 15 = 8370 := by decide +kernel
private theorem grade_16 : grade 16 = 9150 := by decide +kernel
private theorem grade_17 : grade 17 = 9901 := by decide +kernel
private theorem grade_18 : grade 18 = 10622 := by decide +kernel
private theorem grade_19 : grade 19 = 11255 := by decide +kernel
private theorem grade_20 : grade 20 = 11802 := by decide +kernel
private theorem grade_21 : grade 21 = 12267 := by decide +kernel
private theorem grade_22 : grade 22 = 12653 := by decide +kernel
private theorem grade_23 : grade 23 = 12963 := by decide +kernel
private theorem grade_24 : grade 24 = 13200 := by decide +kernel
private theorem grade_25 : grade 25 = 13367 := by decide +kernel
private theorem grade_26 : grade 26 = 13467 := by decide +kernel
private theorem grade_27 : grade 27 = 13503 := by decide +kernel
private theorem grade_28 : grade 28 = 13478 := by decide +kernel
private theorem grade_29 : grade 29 = 13395 := by decide +kernel
private theorem grade_30 : grade 30 = 13257 := by decide +kernel
private theorem grade_31 : grade 31 = 13067 := by decide +kernel
private theorem grade_32 : grade 32 = 12828 := by decide +kernel
private theorem grade_33 : grade 33 = 12543 := by decide +kernel
private theorem grade_34 : grade 34 = 12258 := by decide +kernel
private theorem grade_35 : grade 35 = 11973 := by decide +kernel
private theorem grade_36 : grade 36 = 11688 := by decide +kernel
private theorem grade_37 : grade 37 = 11403 := by decide +kernel
private theorem grade_38 : grade 38 = 11118 := by decide +kernel
private theorem grade_39 : grade 39 = 10833 := by decide +kernel
private theorem grade_40 : grade 40 = 10548 := by decide +kernel
private theorem grade_41 : grade 41 = 10263 := by decide +kernel
private theorem grade_42 : grade 42 = 9978 := by decide +kernel
private theorem grade_43 : grade 43 = 9693 := by decide +kernel
private theorem grade_44 : grade 44 = 9408 := by decide +kernel
private theorem grade_45 : grade 45 = 9123 := by decide +kernel
private theorem grade_46 : grade 46 = 8839 := by decide +kernel
private theorem grade_47 : grade 47 = 8556 := by decide +kernel
private theorem grade_48 : grade 48 = 8275 := by decide +kernel
private theorem grade_49 : grade 49 = 7996 := by decide +kernel
private theorem grade_50 : grade 50 = 7720 := by decide +kernel
private theorem grade_51 : grade 51 = 7447 := by decide +kernel
private theorem grade_52 : grade 52 = 7175 := by decide +kernel
private theorem grade_53 : grade 53 = 6906 := by decide +kernel
private theorem grade_54 : grade 54 = 6641 := by decide +kernel
private theorem grade_55 : grade 55 = 6381 := by decide +kernel
private theorem grade_56 : grade 56 = 6125 := by decide +kernel
private theorem grade_57 : grade 57 = 5870 := by decide +kernel
private theorem grade_58 : grade 58 = 5621 := by decide +kernel
private theorem grade_59 : grade 59 = 5378 := by decide +kernel
private theorem grade_60 : grade 60 = 5138 := by decide +kernel
private theorem grade_61 : grade 61 = 4902 := by decide +kernel
private theorem grade_62 : grade 62 = 4673 := by decide +kernel
private theorem grade_63 : grade 63 = 4448 := by decide +kernel
private theorem grade_64 : grade 64 = 4227 := by decide +kernel
private theorem grade_65 : grade 65 = 4014 := by decide +kernel
private theorem grade_66 : grade 66 = 3804 := by decide +kernel
private theorem grade_67 : grade 67 = 3600 := by decide +kernel
private theorem grade_68 : grade 68 = 3404 := by decide +kernel
private theorem grade_69 : grade 69 = 3209 := by decide +kernel
private theorem grade_70 : grade 70 = 3024 := by decide +kernel
private theorem grade_71 : grade 71 = 2842 := by decide +kernel
private theorem grade_72 : grade 72 = 2667 := by decide +kernel
private theorem grade_73 : grade 73 = 2498 := by decide +kernel
private theorem grade_74 : grade 74 = 2334 := by decide +kernel
private theorem grade_75 : grade 75 = 2178 := by decide +kernel
private theorem grade_76 : grade 76 = 2024 := by decide +kernel
private theorem grade_77 : grade 77 = 1880 := by decide +kernel
private theorem grade_78 : grade 78 = 1738 := by decide +kernel
private theorem grade_79 : grade 79 = 1604 := by decide +kernel
private theorem grade_80 : grade 80 = 1475 := by decide +kernel
private theorem grade_81 : grade 81 = 1352 := by decide +kernel
private theorem grade_82 : grade 82 = 1235 := by decide +kernel
private theorem grade_83 : grade 83 = 1123 := by decide +kernel
private theorem grade_84 : grade 84 = 1018 := by decide +kernel
private theorem grade_85 : grade 85 = 917 := by decide +kernel
private theorem grade_86 : grade 86 = 824 := by decide +kernel
private theorem grade_87 : grade 87 = 734 := by decide +kernel
private theorem grade_88 : grade 88 = 652 := by decide +kernel
private theorem grade_89 : grade 89 = 574 := by decide +kernel
private theorem grade_90 : grade 90 = 503 := by decide +kernel
private theorem grade_91 : grade 91 = 436 := by decide +kernel
private theorem grade_92 : grade 92 = 376 := by decide +kernel
private theorem grade_93 : grade 93 = 320 := by decide +kernel
private theorem grade_94 : grade 94 = 270 := by decide +kernel
private theorem grade_95 : grade 95 = 225 := by decide +kernel
private theorem grade_96 : grade 96 = 185 := by decide +kernel
private theorem grade_97 : grade 97 = 150 := by decide +kernel
private theorem grade_98 : grade 98 = 120 := by decide +kernel
private theorem grade_99 : grade 99 = 94 := by decide +kernel
private theorem grade_100 : grade 100 = 72 := by decide +kernel
private theorem grade_101 : grade 101 = 54 := by decide +kernel
private theorem grade_102 : grade 102 = 39 := by decide +kernel
private theorem grade_103 : grade 103 = 27 := by decide +kernel
private theorem grade_104 : grade 104 = 18 := by decide +kernel
private theorem grade_105 : grade 105 = 11 := by decide +kernel
private theorem grade_table (q : Fin 106) : grade q.val = gradeTable q := by
  fin_cases q
  · exact grade_0
  · exact grade_1
  · exact grade_2
  · exact grade_3
  · exact grade_4
  · exact grade_5
  · exact grade_6
  · exact grade_7
  · exact grade_8
  · exact grade_9
  · exact grade_10
  · exact grade_11
  · exact grade_12
  · exact grade_13
  · exact grade_14
  · exact grade_15
  · exact grade_16
  · exact grade_17
  · exact grade_18
  · exact grade_19
  · exact grade_20
  · exact grade_21
  · exact grade_22
  · exact grade_23
  · exact grade_24
  · exact grade_25
  · exact grade_26
  · exact grade_27
  · exact grade_28
  · exact grade_29
  · exact grade_30
  · exact grade_31
  · exact grade_32
  · exact grade_33
  · exact grade_34
  · exact grade_35
  · exact grade_36
  · exact grade_37
  · exact grade_38
  · exact grade_39
  · exact grade_40
  · exact grade_41
  · exact grade_42
  · exact grade_43
  · exact grade_44
  · exact grade_45
  · exact grade_46
  · exact grade_47
  · exact grade_48
  · exact grade_49
  · exact grade_50
  · exact grade_51
  · exact grade_52
  · exact grade_53
  · exact grade_54
  · exact grade_55
  · exact grade_56
  · exact grade_57
  · exact grade_58
  · exact grade_59
  · exact grade_60
  · exact grade_61
  · exact grade_62
  · exact grade_63
  · exact grade_64
  · exact grade_65
  · exact grade_66
  · exact grade_67
  · exact grade_68
  · exact grade_69
  · exact grade_70
  · exact grade_71
  · exact grade_72
  · exact grade_73
  · exact grade_74
  · exact grade_75
  · exact grade_76
  · exact grade_77
  · exact grade_78
  · exact grade_79
  · exact grade_80
  · exact grade_81
  · exact grade_82
  · exact grade_83
  · exact grade_84
  · exact grade_85
  · exact grade_86
  · exact grade_87
  · exact grade_88
  · exact grade_89
  · exact grade_90
  · exact grade_91
  · exact grade_92
  · exact grade_93
  · exact grade_94
  · exact grade_95
  · exact grade_96
  · exact grade_97
  · exact grade_98
  · exact grade_99
  · exact grade_100
  · exact grade_101
  · exact grade_102
  · exact grade_103
  · exact grade_104
  · exact grade_105

theorem prefix_bound : CJ0.prefixRank source 106 ≤ 580536 := by
  change (∑ q ∈ range 106, ∑ u ∈ range (109 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 32)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 106, ∑ u ∈ range (109 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 106, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 106, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 580536 := by decide +kernel

#print axioms prefix_bound
end Koala6984.ScalarCore
