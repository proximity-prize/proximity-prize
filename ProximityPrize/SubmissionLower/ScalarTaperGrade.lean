import ProximityPrize.SubmissionLower.ScalarTaperShape
import ProximityPrize.SubmissionLower.ScalarTaperPrior
import ProximityPrize.SubmissionLower.ScalarTaperVectors
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false
namespace Koala6971.ScalarTaper
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox Surplus SilentTail RankCertificate)
open Finset
open scoped BigOperators
private def allowance : ℕ → ℕ → ℕ
  | 40, 22 => 178
  | 41, 21 => 176
  | 43, 20 => 166
  | 44, 19 => 164
  | 45, 18 => 162
  | 78, 0 => 9
  | 78, 1 => 15
  | 78, 2 => 17
  | 78, 3 => 15
  | 79, 0 => 8
  | 79, 1 => 13
  | 79, 2 => 14
  | 80, 0 => 6
  | 80, 1 => 9
  | 80, 2 => 9
  | 80, 3 => 8
  | 81, 0 => 5
  | 81, 1 => 7
  | 81, 2 => 7
  | 82, 0 => 3
  | 82, 1 => 3
  | 82, 2 => 3
  | 82, 3 => 3
  | 83, 0 => 2
  | 83, 1 => 2
  | 83, 2 => 2
  | 84, 0 => 0
  | 84, 1 => 0
  | 84, 2 => 0
  | 84, 3 => 0
  | q, u => Koala6971.TaperPrior.allowance q u
private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ)-26)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact (rank_le_old 40 22).trans R6970Scalar84Rank.Koala6971Rows.cut_40_22
  · exact (rank_le_old 41 21).trans R6970Scalar84Rank.Koala6971Rows.cut_41_21
  · exact (rank_le_old 43 20).trans R6970Scalar84Rank.Koala6971Rows.cut_43_20
  · exact (rank_le_old 44 19).trans R6970Scalar84Rank.Koala6971Rows.cut_44_19
  · exact (rank_le_old 45 18).trans R6970Scalar84Rank.Koala6971Rows.cut_45_18
  · exact (block_rank_le 78 0).trans ((rank_le_cut 78 0 8).trans (by decide +kernel))
  · exact (block_rank_le 78 1).trans ((rank_le_cut 78 1 5).trans (by decide +kernel))
  · exact (block_rank_le 78 2).trans ((rank_le_cut 78 2 2).trans (by decide +kernel))
  · exact (block_rank_le 78 3).trans ((rank_le_cut 78 3 1).trans (by decide +kernel))
  · exact (block_rank_le 79 0).trans ((rank_le_cut 79 0 7).trans (by decide +kernel))
  · exact (block_rank_le 79 1).trans ((rank_le_cut 79 1 4).trans (by decide +kernel))
  · exact (block_rank_le 79 2).trans ((rank_le_cut 79 2 1).trans (by decide +kernel))
  · exact (block_rank_le 80 0).trans ((rank_le_cut 80 0 6).trans (by decide +kernel))
  · exact (block_rank_le 80 1).trans ((rank_le_cut 80 1 3).trans (by decide +kernel))
  · exact (block_rank_le 80 2).trans ((rank_le_cut 80 2 2).trans (by decide +kernel))
  · exact (block_rank_le 80 3).trans ((rank_le_cut 80 3 1).trans (by decide +kernel))
  · exact (block_rank_le 81 0).trans ((rank_le_cut 81 0 5).trans (by decide +kernel))
  · exact (block_rank_le 81 1).trans ((rank_le_cut 81 1 2).trans (by decide +kernel))
  · exact (block_rank_le 81 2).trans ((rank_le_cut 81 2 1).trans (by decide +kernel))
  · exact (block_rank_le 82 0).trans ((rank_le_cut 82 0 4).trans (by decide +kernel))
  · exact (block_rank_le 82 1).trans ((rank_le_cut 82 1 3).trans (by decide +kernel))
  · exact (block_rank_le 82 2).trans ((rank_le_cut 82 2 2).trans (by decide +kernel))
  · exact (block_rank_le 82 3).trans ((rank_le_cut 82 3 1).trans (by decide +kernel))
  · exact (block_rank_le 83 0).trans ((rank_le_cut 83 0 3).trans (by decide +kernel))
  · exact (block_rank_le 83 1).trans ((rank_le_cut 83 1 2).trans (by decide +kernel))
  · exact (block_rank_le 83 2).trans ((rank_le_cut 83 2 1).trans (by decide +kernel))
  · exact (block_rank_le 84 0).trans ((rank_le_cut 84 0 4).trans (by decide +kernel))
  · exact (block_rank_le 84 1).trans ((rank_le_cut 84 1 3).trans (by decide +kernel))
  · exact (block_rank_le 84 2).trans ((rank_le_cut 84 2 2).trans (by decide +kernel))
  · exact (block_rank_le 84 3).trans ((rank_le_cut 84 3 1).trans (by decide +kernel))
  · exact (rank_le_old _ _).trans (Koala6971.TaperPrior.bound _ _)
private def grade (q : ℕ) := total (allowance q) (88-q)
private def gradeTable : Fin 85 → ℕ := ![62, 183, 360, 590, 870, 1197, 1568, 1980, 2430, 2915, 3432, 3978, 4500, 4998, 5472, 5922, 6302, 6615, 6864, 7052, 7182, 7257, 7280, 7254, 7182, 7067, 6912, 6720, 6528, 6336, 6144, 5952, 5760, 5568, 5376, 5184, 4992, 4801, 4611, 4423, 4235, 4050, 3868, 3687, 3510, 3337, 3166, 3001, 2839, 2680, 2527, 2378, 2233, 2092, 1958, 1825, 1700, 1577, 1461, 1348, 1241, 1137, 1040, 946, 857, 772, 693, 617, 548, 481, 421, 364, 313, 265, 223, 184, 150, 120, 90, 69, 45, 32, 15, 9, 0]
private theorem grade_0 : grade 0 = 62 := by decide +kernel
private theorem grade_1 : grade 1 = 183 := by decide +kernel
private theorem grade_2 : grade 2 = 360 := by decide +kernel
private theorem grade_3 : grade 3 = 590 := by decide +kernel
private theorem grade_4 : grade 4 = 870 := by decide +kernel
private theorem grade_5 : grade 5 = 1197 := by decide +kernel
private theorem grade_6 : grade 6 = 1568 := by decide +kernel
private theorem grade_7 : grade 7 = 1980 := by decide +kernel
private theorem grade_8 : grade 8 = 2430 := by decide +kernel
private theorem grade_9 : grade 9 = 2915 := by decide +kernel
private theorem grade_10 : grade 10 = 3432 := by decide +kernel
private theorem grade_11 : grade 11 = 3978 := by decide +kernel
private theorem grade_12 : grade 12 = 4500 := by decide +kernel
private theorem grade_13 : grade 13 = 4998 := by decide +kernel
private theorem grade_14 : grade 14 = 5472 := by decide +kernel
private theorem grade_15 : grade 15 = 5922 := by decide +kernel
private theorem grade_16 : grade 16 = 6302 := by decide +kernel
private theorem grade_17 : grade 17 = 6615 := by decide +kernel
private theorem grade_18 : grade 18 = 6864 := by decide +kernel
private theorem grade_19 : grade 19 = 7052 := by decide +kernel
private theorem grade_20 : grade 20 = 7182 := by decide +kernel
private theorem grade_21 : grade 21 = 7257 := by decide +kernel
private theorem grade_22 : grade 22 = 7280 := by decide +kernel
private theorem grade_23 : grade 23 = 7254 := by decide +kernel
private theorem grade_24 : grade 24 = 7182 := by decide +kernel
private theorem grade_25 : grade 25 = 7067 := by decide +kernel
private theorem grade_26 : grade 26 = 6912 := by decide +kernel
private theorem grade_27 : grade 27 = 6720 := by decide +kernel
private theorem grade_28 : grade 28 = 6528 := by decide +kernel
private theorem grade_29 : grade 29 = 6336 := by decide +kernel
private theorem grade_30 : grade 30 = 6144 := by decide +kernel
private theorem grade_31 : grade 31 = 5952 := by decide +kernel
private theorem grade_32 : grade 32 = 5760 := by decide +kernel
private theorem grade_33 : grade 33 = 5568 := by decide +kernel
private theorem grade_34 : grade 34 = 5376 := by decide +kernel
private theorem grade_35 : grade 35 = 5184 := by decide +kernel
private theorem grade_36 : grade 36 = 4992 := by decide +kernel
private theorem grade_37 : grade 37 = 4801 := by decide +kernel
private theorem grade_38 : grade 38 = 4611 := by decide +kernel
private theorem grade_39 : grade 39 = 4423 := by decide +kernel
private theorem grade_40 : grade 40 = 4235 := by decide +kernel
private theorem grade_41 : grade 41 = 4050 := by decide +kernel
private theorem grade_42 : grade 42 = 3868 := by decide +kernel
private theorem grade_43 : grade 43 = 3687 := by decide +kernel
private theorem grade_44 : grade 44 = 3510 := by decide +kernel
private theorem grade_45 : grade 45 = 3337 := by decide +kernel
private theorem grade_46 : grade 46 = 3166 := by decide +kernel
private theorem grade_47 : grade 47 = 3001 := by decide +kernel
private theorem grade_48 : grade 48 = 2839 := by decide +kernel
private theorem grade_49 : grade 49 = 2680 := by decide +kernel
private theorem grade_50 : grade 50 = 2527 := by decide +kernel
private theorem grade_51 : grade 51 = 2378 := by decide +kernel
private theorem grade_52 : grade 52 = 2233 := by decide +kernel
private theorem grade_53 : grade 53 = 2092 := by decide +kernel
private theorem grade_54 : grade 54 = 1958 := by decide +kernel
private theorem grade_55 : grade 55 = 1825 := by decide +kernel
private theorem grade_56 : grade 56 = 1700 := by decide +kernel
private theorem grade_57 : grade 57 = 1577 := by decide +kernel
private theorem grade_58 : grade 58 = 1461 := by decide +kernel
private theorem grade_59 : grade 59 = 1348 := by decide +kernel
private theorem grade_60 : grade 60 = 1241 := by decide +kernel
private theorem grade_61 : grade 61 = 1137 := by decide +kernel
private theorem grade_62 : grade 62 = 1040 := by decide +kernel
private theorem grade_63 : grade 63 = 946 := by decide +kernel
private theorem grade_64 : grade 64 = 857 := by decide +kernel
private theorem grade_65 : grade 65 = 772 := by decide +kernel
private theorem grade_66 : grade 66 = 693 := by decide +kernel
private theorem grade_67 : grade 67 = 617 := by decide +kernel
private theorem grade_68 : grade 68 = 548 := by decide +kernel
private theorem grade_69 : grade 69 = 481 := by decide +kernel
private theorem grade_70 : grade 70 = 421 := by decide +kernel
private theorem grade_71 : grade 71 = 364 := by decide +kernel
private theorem grade_72 : grade 72 = 313 := by decide +kernel
private theorem grade_73 : grade 73 = 265 := by decide +kernel
private theorem grade_74 : grade 74 = 223 := by decide +kernel
private theorem grade_75 : grade 75 = 184 := by decide +kernel
private theorem grade_76 : grade 76 = 150 := by decide +kernel
private theorem grade_77 : grade 77 = 120 := by decide +kernel
private theorem grade_78 : grade 78 = 90 := by decide +kernel
private theorem grade_79 : grade 79 = 69 := by decide +kernel
private theorem grade_80 : grade 80 = 45 := by decide +kernel
private theorem grade_81 : grade 81 = 32 := by decide +kernel
private theorem grade_82 : grade 82 = 15 := by decide +kernel
private theorem grade_83 : grade 83 = 9 := by decide +kernel
private theorem grade_84 : grade 84 = 0 := by decide +kernel
private theorem grade_table (q : Fin 85) : grade q.val = gradeTable q := by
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
theorem prefix_bound : CJ0.prefixRank source 85 ≤ 253923 := by
  change (∑ q ∈ range 85, ∑ u ∈ range (88-q),
    (CJ0.blockMatrix source q ((u : ℤ)-26)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 85, ∑ u ∈ range (88-q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 85, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 85, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 253923 := by decide +kernel


end Koala6971.ScalarTaper
