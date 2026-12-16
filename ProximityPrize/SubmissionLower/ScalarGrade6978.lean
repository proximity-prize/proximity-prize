import ProximityPrize.SubmissionLower.Rank87E68_14
import ProximityPrize.SubmissionLower.Rank87E65_16
import ProximityPrize.SubmissionLower.Rank87E70_13
import ProximityPrize.SubmissionLower.Rank87E63_17
import ProximityPrize.SubmissionLower.Rank87E66_15
import ProximityPrize.SubmissionLower.Rank87E62_18
import ProximityPrize.SubmissionLower.Rank87E67_15
import ProximityPrize.SubmissionLower.Rank87E60_19
import ProximityPrize.SubmissionLower.Rank87E75_10
import ProximityPrize.SubmissionLower.Rank87E59_20
import ProximityPrize.SubmissionLower.Rank87E72_12
import ProximityPrize.SubmissionLower.Rank87E64_17
import ProximityPrize.SubmissionLower.Rank87E56_22
import ProximityPrize.SubmissionLower.Rank87E73_11
import ProximityPrize.SubmissionLower.Rank87E61_19
import ProximityPrize.SubmissionLower.Rank87E69_14
import ProximityPrize.SubmissionLower.Rank87E64_16
import ProximityPrize.SubmissionLower.Rank87E61_18
import ProximityPrize.SubmissionLower.Rank87E71_12
import ProximityPrize.SubmissionLower.Rank87E57_21
import ProximityPrize.SubmissionLower.Rank87E74_11
import ProximityPrize.SubmissionLower.Rank87E58_21
import ProximityPrize.SubmissionLower.Rank87E55_23
import ProximityPrize.SubmissionLower.Rank87E66_16
import ProximityPrize.SubmissionLower.Rank87E69_13
import ProximityPrize.SubmissionLower.Rank87E58_20
import ProximityPrize.SubmissionLower.Rank87E71_13
import ProximityPrize.SubmissionLower.Rank87E63_18
import ProximityPrize.SubmissionLower.Rank87E67_14
import ProximityPrize.SubmissionLower.Rank87E62_17
import ProximityPrize.SubmissionLower.Rank87E60_20
import ProximityPrize.SubmissionLower.Rank87E52_25
import ProximityPrize.SubmissionLower.Rank87E51_26
import ProximityPrize.SubmissionLower.Rank87E68_15
import ProximityPrize.SubmissionLower.Rank87E54_24
import ProximityPrize.SubmissionLower.Rank87E59_19
import ProximityPrize.SubmissionLower.ScalarRow6991
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6978.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

-- 94 Hall cuts save 487 rank units in the prefix.
-- Explicit null vectors give 285 additional rank savings.
private def ordinaryAllowance : ℕ → ℕ → ℕ
  | 68, 14 => 184
  | 65, 16 => 198
  | 70, 13 => 173
  | 63, 17 => 209
  | 66, 15 => 194
  | 62, 18 => 213
  | 67, 15 => 187
  | 60, 19 => 224
  | 75, 10 => 148
  | 59, 20 => 228
  | 72, 12 => 163
  | 64, 17 => 201
  | 56, 22 => 243
  | 73, 11 => 159
  | 61, 19 => 216
  | 69, 14 => 176
  | 64, 16 => 205
  | 61, 18 => 220
  | 71, 12 => 170
  | 57, 21 => 239
  | 74, 11 => 152
  | 58, 21 => 231
  | 55, 23 => 246
  | 66, 16 => 190
  | 69, 13 => 180
  | 58, 20 => 235
  | 71, 13 => 165
  | 63, 18 => 204
  | 67, 14 => 190
  | 62, 17 => 215
  | 60, 20 => 219
  | 52, 25 => 261
  | 51, 26 => 264
  | 68, 15 => 178
  | 54, 24 => 249
  | 59, 19 => 230
  | 99, 1 => 13
  | 98, 1 => 15
  | 95, 2 => 30
  | 94, 2 => 33
  | 92, 3 => 44
  | 91, 3 => 48
  | 89, 4 => 60
  | 100, 1 => 9
  | 86, 5 => 78
  | 97, 1 => 19
  | 96, 2 => 26
  | 88, 4 => 65
  | 104, 0 => 0
  | 103, 0 => 2
  | 102, 1 => 3
  | 101, 1 => 7
  | 93, 3 => 40
  | 93, 2 => 36
  | 90, 4 => 55
  | 87, 5 => 72
  | 84, 6 => 91
  | 102, 0 => 3
  | 96, 1 => 21
  | 90, 3 => 52
  | 103, 1 => 2
  | 101, 0 => 5
  | 100, 2 => 9
  | 98, 2 => 18
  | 97, 2 => 23
  | 105, 0 => 0
  | 104, 1 => 0
  | 102, 2 => 3
  | 100, 0 => 6
  | 95, 1 => 24
  | 94, 3 => 36
  | 92, 2 => 39
  | 91, 4 => 50
  | 88, 5 => 66
  | 85, 6 => 84
  | 82, 7 => 104
  | 101, 2 => 7
  | 99, 2 => 15
  | 99, 0 => 8
  | 87, 4 => 70
  | 85, 5 => 84
  | 83, 6 => 98
  | 105, 1 => 0
  | 104, 2 => 0
  | 103, 2 => 2
  | 98, 0 => 9
  | 95, 3 => 32
  | 94, 1 => 26
  | 92, 4 => 45
  | 89, 5 => 60
  | 89, 3 => 56
  | 86, 6 => 77
  | 83, 7 => 96
  | 81, 7 => 112
  | 80, 8 => 117
  | 102, 3 => 3
  | 100, 3 => 9
  | 98, 3 => 17
  | 97, 0 => 11
  | 96, 3 => 27
  | 91, 2 => 42
  | 79, 8 => 126
  | 105, 2 => 0
  | 104, 3 => 0
  | 103, 3 => 2
  | 101, 3 => 7
  | 99, 3 => 14
  | 97, 3 => 23
  | 96, 0 => 12
  | 93, 4 => 40
  | 93, 1 => 28
  | 90, 5 => 54
  | 87, 6 => 70
  | 84, 7 => 88
  | 81, 8 => 108
  | 78, 9 => 130
  | 105, 3 => 0
  | 104, 4 => 0
  | 102, 4 => 3
  | 100, 4 => 8
  | 98, 4 => 15
  | 96, 4 => 24
  | 95, 0 => 14
  | 94, 4 => 35
  | 91, 5 => 48
  | 88, 6 => 63
  | 85, 7 => 80
  | 82, 8 => 99
  | 79, 9 => 120
  | 77, 9 => 140
  | q, u => nominalCut q u

set_option maxHeartbeats 16000000 in
private theorem ordinaryBound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 32)).rank ≤ ordinaryAllowance q u := by
  unfold ordinaryAllowance
  split
  · exact (rank_le_full 68 14).trans ((block_rank_le_full 68 14).trans E68_14.upper)
  · exact (rank_le_full 65 16).trans ((block_rank_le_full 65 16).trans E65_16.upper)
  · exact (rank_le_full 70 13).trans ((block_rank_le_full 70 13).trans E70_13.upper)
  · exact (rank_le_full 63 17).trans ((block_rank_le_full 63 17).trans E63_17.upper)
  · exact (rank_le_full 66 15).trans ((block_rank_le_full 66 15).trans E66_15.upper)
  · exact (rank_le_full 62 18).trans ((block_rank_le_full 62 18).trans E62_18.upper)
  · exact (rank_le_full 67 15).trans ((block_rank_le_full 67 15).trans E67_15.upper)
  · exact (rank_le_full 60 19).trans ((block_rank_le_full 60 19).trans E60_19.upper)
  · exact (rank_le_full 75 10).trans ((block_rank_le_full 75 10).trans E75_10.upper)
  · exact (rank_le_full 59 20).trans ((block_rank_le_full 59 20).trans E59_20.upper)
  · exact (rank_le_full 72 12).trans ((block_rank_le_full 72 12).trans E72_12.upper)
  · exact (rank_le_full 64 17).trans ((block_rank_le_full 64 17).trans E64_17.upper)
  · exact (rank_le_full 56 22).trans ((block_rank_le_full 56 22).trans E56_22.upper)
  · exact (rank_le_full 73 11).trans ((block_rank_le_full 73 11).trans E73_11.upper)
  · exact (rank_le_full 61 19).trans ((block_rank_le_full 61 19).trans E61_19.upper)
  · exact (rank_le_full 69 14).trans ((block_rank_le_full 69 14).trans E69_14.upper)
  · exact (rank_le_full 64 16).trans ((block_rank_le_full 64 16).trans E64_16.upper)
  · exact (rank_le_full 61 18).trans ((block_rank_le_full 61 18).trans E61_18.upper)
  · exact (rank_le_full 71 12).trans ((block_rank_le_full 71 12).trans E71_12.upper)
  · exact (rank_le_full 57 21).trans ((block_rank_le_full 57 21).trans E57_21.upper)
  · exact (rank_le_full 74 11).trans ((block_rank_le_full 74 11).trans E74_11.upper)
  · exact (rank_le_full 58 21).trans ((block_rank_le_full 58 21).trans E58_21.upper)
  · exact (rank_le_full 55 23).trans ((block_rank_le_full 55 23).trans E55_23.upper)
  · exact (rank_le_full 66 16).trans ((block_rank_le_full 66 16).trans E66_16.upper)
  · exact (rank_le_full 69 13).trans ((block_rank_le_full 69 13).trans E69_13.upper)
  · exact (rank_le_full 58 20).trans ((block_rank_le_full 58 20).trans E58_20.upper)
  · exact (rank_le_full 71 13).trans ((block_rank_le_full 71 13).trans E71_13.upper)
  · exact (rank_le_full 63 18).trans ((block_rank_le_full 63 18).trans E63_18.upper)
  · exact (rank_le_full 67 14).trans ((block_rank_le_full 67 14).trans E67_14.upper)
  · exact (rank_le_full 62 17).trans ((block_rank_le_full 62 17).trans E62_17.upper)
  · exact (rank_le_full 60 20).trans ((block_rank_le_full 60 20).trans E60_20.upper)
  · exact (rank_le_full 52 25).trans ((block_rank_le_full 52 25).trans E52_25.upper)
  · exact (rank_le_full 51 26).trans ((block_rank_le_full 51 26).trans E51_26.upper)
  · exact (rank_le_full 68 15).trans ((block_rank_le_full 68 15).trans E68_15.upper)
  · exact (rank_le_full 54 24).trans ((block_rank_le_full 54 24).trans E54_24.upper)
  · exact (rank_le_full 59 19).trans ((block_rank_le_full 59 19).trans E59_19.upper)
  · exact (block_rank_le_cut 99 1).trans ((rank_le_cut 99 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 1).trans ((rank_le_cut 98 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 2).trans ((rank_le_cut 95 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 2).trans ((rank_le_cut 94 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 3).trans ((rank_le_cut 92 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 3).trans ((rank_le_cut 91 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 4).trans ((rank_le_cut 89 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 1).trans ((rank_le_cut 100 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 5).trans ((rank_le_cut 86 5 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 1).trans ((rank_le_cut 97 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 2).trans ((rank_le_cut 96 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 4).trans ((rank_le_cut 88 4 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 0).trans ((rank_le_cut 104 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 0).trans ((rank_le_cut 103 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 1).trans ((rank_le_cut 102 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 1).trans ((rank_le_cut 101 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 3).trans ((rank_le_cut 93 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 2).trans ((rank_le_cut 93 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 4).trans ((rank_le_cut 90 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 5).trans ((rank_le_cut 87 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 6).trans ((rank_le_cut 84 6 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 0).trans ((rank_le_cut 102 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 1).trans ((rank_le_cut 96 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 3).trans ((rank_le_cut 90 3 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 1).trans ((rank_le_cut 103 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 0).trans ((rank_le_cut 101 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 2).trans ((rank_le_cut 100 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 2).trans ((rank_le_cut 98 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 2).trans ((rank_le_cut 97 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 0).trans ((rank_le_cut 105 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 1).trans ((rank_le_cut 104 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 2).trans ((rank_le_cut 102 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 0).trans ((rank_le_cut 100 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 1).trans ((rank_le_cut 95 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 3).trans ((rank_le_cut 94 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 2).trans ((rank_le_cut 92 2 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 4).trans ((rank_le_cut 91 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 5).trans ((rank_le_cut 88 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 6).trans ((rank_le_cut 85 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 7).trans ((rank_le_cut 82 7 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 2).trans ((rank_le_cut 101 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 2).trans ((rank_le_cut 99 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 0).trans ((rank_le_cut 99 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 4).trans ((rank_le_cut 87 4 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 5).trans ((rank_le_cut 85 5 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 6).trans ((rank_le_cut 83 6 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 1).trans ((rank_le_cut 105 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 2).trans ((rank_le_cut 104 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 2).trans ((rank_le_cut 103 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 0).trans ((rank_le_cut 98 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 3).trans ((rank_le_cut 95 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 1).trans ((rank_le_cut 94 1 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 92 4).trans ((rank_le_cut 92 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 5).trans ((rank_le_cut 89 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 3).trans ((rank_le_cut 89 3 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 6).trans ((rank_le_cut 86 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 7).trans ((rank_le_cut 83 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 7).trans ((rank_le_cut 81 7 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 8).trans ((rank_le_cut 80 8 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 3).trans ((rank_le_cut 102 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 3).trans ((rank_le_cut 100 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 3).trans ((rank_le_cut 98 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 0).trans ((rank_le_cut 97 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 3).trans ((rank_le_cut 96 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 2).trans ((rank_le_cut 91 2 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 8).trans ((rank_le_cut 79 8 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 2).trans ((rank_le_cut 105 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 3).trans ((rank_le_cut 104 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 103 3).trans ((rank_le_cut 103 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 101 3).trans ((rank_le_cut 101 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 99 3).trans ((rank_le_cut 99 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 97 3).trans ((rank_le_cut 97 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 0).trans ((rank_le_cut 96 0 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 4).trans ((rank_le_cut 93 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 93 1).trans ((rank_le_cut 93 1 11).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 5).trans ((rank_le_cut 90 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 6).trans ((rank_le_cut 87 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 7).trans ((rank_le_cut 84 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 8).trans ((rank_le_cut 81 8 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 9).trans ((rank_le_cut 78 9 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 105 3).trans ((rank_le_cut 105 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 104 4).trans ((rank_le_cut 104 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 102 4).trans ((rank_le_cut 102 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 100 4).trans ((rank_le_cut 100 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 98 4).trans ((rank_le_cut 98 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 96 4).trans ((rank_le_cut 96 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 95 0).trans ((rank_le_cut 95 0 12).trans (by decide +kernel))
  · exact (block_rank_le_cut 94 4).trans ((rank_le_cut 94 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 91 5).trans ((rank_le_cut 91 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 6).trans ((rank_le_cut 88 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 7).trans ((rank_le_cut 85 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 8).trans ((rank_le_cut 82 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 9).trans ((rank_le_cut 79 9 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 9).trans ((rank_le_cut 77 9 3).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def allowance : ℕ → ℕ → ℕ
  | 19, 59 => nominalCut 19 59 - 1
  | 19, 58 => nominalCut 19 58 - 2
  | 20, 58 => nominalCut 20 58 - 1
  | 20, 57 => nominalCut 20 57 - 2
  | 21, 57 => nominalCut 21 57 - 1
  | 21, 56 => nominalCut 21 56 - 2
  | 22, 56 => nominalCut 22 56 - 1
  | 22, 55 => nominalCut 22 55 - 2
  | 23, 55 => nominalCut 23 55 - 1
  | 23, 54 => nominalCut 23 54 - 2
  | 24, 54 => nominalCut 24 54 - 1
  | 24, 53 => nominalCut 24 53 - 2
  | 25, 53 => nominalCut 25 53 - 1
  | 25, 52 => nominalCut 25 52 - 2
  | 26, 52 => nominalCut 26 52 - 1
  | 26, 51 => nominalCut 26 51 - 2
  | 27, 51 => nominalCut 27 51 - 1
  | 27, 50 => nominalCut 27 50 - 2
  | 28, 50 => nominalCut 28 50 - 1
  | 28, 49 => nominalCut 28 49 - 2
  | 29, 49 => nominalCut 29 49 - 1
  | 29, 48 => nominalCut 29 48 - 2
  | 30, 48 => nominalCut 30 48 - 1
  | 30, 47 => nominalCut 30 47 - 2
  | 31, 47 => nominalCut 31 47 - 1
  | 31, 46 => nominalCut 31 46 - 2
  | 32, 46 => nominalCut 32 46 - 1
  | 32, 45 => nominalCut 32 45 - 2
  | 33, 45 => nominalCut 33 45 - 1
  | 33, 44 => nominalCut 33 44 - 2
  | 34, 44 => nominalCut 34 44 - 1
  | 34, 43 => nominalCut 34 43 - 2
  | 35, 43 => nominalCut 35 43 - 1
  | 35, 42 => nominalCut 35 42 - 2
  | 36, 42 => nominalCut 36 42 - 1
  | 36, 41 => nominalCut 36 41 - 2
  | 37, 41 => nominalCut 37 41 - 1
  | 37, 40 => nominalCut 37 40 - 2
  | 38, 40 => nominalCut 38 40 - 1
  | 38, 39 => nominalCut 38 39 - 2
  | 39, 39 => nominalCut 39 39 - 1
  | 39, 38 => nominalCut 39 38 - 2
  | 40, 38 => nominalCut 40 38 - 1
  | 40, 37 => nominalCut 40 37 - 2
  | 41, 37 => nominalCut 41 37 - 1
  | 41, 36 => nominalCut 41 36 - 2
  | 42, 36 => nominalCut 42 36 - 1
  | 42, 35 => nominalCut 42 35 - 2
  | 43, 35 => nominalCut 43 35 - 1
  | 43, 34 => nominalCut 43 34 - 2
  | 44, 34 => nominalCut 44 34 - 1
  | 44, 33 => nominalCut 44 33 - 2
  | 45, 33 => nominalCut 45 33 - 1
  | 45, 32 => nominalCut 45 32 - 2
  | q, u => ordinaryAllowance q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 32)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact Row6991.one_19
  · exact Row6991.two_19
  · exact Row6991.one_20
  · exact Row6991.two_20
  · exact Row6991.one_21
  · exact Row6991.two_21
  · exact Row6991.one_22
  · exact Row6991.two_22
  · exact Row6991.one_23
  · exact Row6991.two_23
  · exact Row6991.one_24
  · exact Row6991.two_24
  · exact Row6991.one_25
  · exact Row6991.two_25
  · exact Row6991.one_26
  · exact Row6991.two_26
  · exact Row6991.one_27
  · exact Row6991.two_27
  · exact Row6991.one_28
  · exact Row6991.two_28
  · exact Row6991.one_29
  · exact Row6991.two_29
  · exact Row6991.one_30
  · exact Row6991.two_30
  · exact Row6991.one_31
  · exact Row6991.two_31
  · exact Row6991.one_32
  · exact Row6991.two_32
  · exact Row6991.one_33
  · exact Row6991.two_33
  · exact Row6991.one_34
  · exact Row6991.two_34
  · exact Row6991.one_35
  · exact Row6991.two_35
  · exact Row6991.one_36
  · exact Row6991.two_36
  · exact Row6991.one_37
  · exact Row6991.two_37
  · exact Row6991.one_38
  · exact Row6991.two_38
  · exact Row6991.one_39
  · exact Row6991.two_39
  · exact Row6991.one_40
  · exact Row6991.two_40
  · exact Row6991.one_41
  · exact Row6991.two_41
  · exact Row6991.one_42
  · exact Row6991.two_42
  · exact Row6991.one_43
  · exact Row6991.two_43
  · exact Row6991.one_44
  · exact Row6991.two_44
  · exact Row6991.one_45
  · exact Row6991.two_45
  · exact ordinaryBound q u

private def grade (q : ℕ) := total (allowance q) (109 - q)
private def gradeTable : Fin 106 → ℕ := ![77, 228, 450, 740, 1095, 1512, 1988, 2520, 3105, 3740, 4422, 5148, 5915, 6720, 7560, 8370, 9150, 9901, 10622, 11252, 11799, 12264, 12650, 12960, 13197, 13364, 13464, 13500, 13475, 13392, 13254, 13064, 12825, 12540, 12255, 11970, 11685, 11400, 11115, 10830, 10545, 10260, 9975, 9690, 9405, 9120, 8839, 8556, 8275, 7996, 7720, 7439, 7167, 6906, 6634, 6371, 6113, 5860, 5604, 5360, 5120, 4884, 4655, 4430, 4210, 4002, 3788, 3586, 3389, 3198, 3015, 2833, 2661, 2493, 2330, 2173, 2025, 1880, 1738, 1604, 1475, 1352, 1235, 1123, 1018, 917, 824, 734, 652, 574, 503, 436, 376, 320, 270, 225, 180, 146, 108, 84, 54, 39, 18, 11, 0, 0]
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
private theorem grade_19 : grade 19 = 11252 := by decide +kernel
private theorem grade_20 : grade 20 = 11799 := by decide +kernel
private theorem grade_21 : grade 21 = 12264 := by decide +kernel
private theorem grade_22 : grade 22 = 12650 := by decide +kernel
private theorem grade_23 : grade 23 = 12960 := by decide +kernel
private theorem grade_24 : grade 24 = 13197 := by decide +kernel
private theorem grade_25 : grade 25 = 13364 := by decide +kernel
private theorem grade_26 : grade 26 = 13464 := by decide +kernel
private theorem grade_27 : grade 27 = 13500 := by decide +kernel
private theorem grade_28 : grade 28 = 13475 := by decide +kernel
private theorem grade_29 : grade 29 = 13392 := by decide +kernel
private theorem grade_30 : grade 30 = 13254 := by decide +kernel
private theorem grade_31 : grade 31 = 13064 := by decide +kernel
private theorem grade_32 : grade 32 = 12825 := by decide +kernel
private theorem grade_33 : grade 33 = 12540 := by decide +kernel
private theorem grade_34 : grade 34 = 12255 := by decide +kernel
private theorem grade_35 : grade 35 = 11970 := by decide +kernel
private theorem grade_36 : grade 36 = 11685 := by decide +kernel
private theorem grade_37 : grade 37 = 11400 := by decide +kernel
private theorem grade_38 : grade 38 = 11115 := by decide +kernel
private theorem grade_39 : grade 39 = 10830 := by decide +kernel
private theorem grade_40 : grade 40 = 10545 := by decide +kernel
private theorem grade_41 : grade 41 = 10260 := by decide +kernel
private theorem grade_42 : grade 42 = 9975 := by decide +kernel
private theorem grade_43 : grade 43 = 9690 := by decide +kernel
private theorem grade_44 : grade 44 = 9405 := by decide +kernel
private theorem grade_45 : grade 45 = 9120 := by decide +kernel
private theorem grade_46 : grade 46 = 8839 := by decide +kernel
private theorem grade_47 : grade 47 = 8556 := by decide +kernel
private theorem grade_48 : grade 48 = 8275 := by decide +kernel
private theorem grade_49 : grade 49 = 7996 := by decide +kernel
private theorem grade_50 : grade 50 = 7720 := by decide +kernel
private theorem grade_51 : grade 51 = 7439 := by decide +kernel
private theorem grade_52 : grade 52 = 7167 := by decide +kernel
private theorem grade_53 : grade 53 = 6906 := by decide +kernel
private theorem grade_54 : grade 54 = 6634 := by decide +kernel
private theorem grade_55 : grade 55 = 6371 := by decide +kernel
private theorem grade_56 : grade 56 = 6113 := by decide +kernel
private theorem grade_57 : grade 57 = 5860 := by decide +kernel
private theorem grade_58 : grade 58 = 5604 := by decide +kernel
private theorem grade_59 : grade 59 = 5360 := by decide +kernel
private theorem grade_60 : grade 60 = 5120 := by decide +kernel
private theorem grade_61 : grade 61 = 4884 := by decide +kernel
private theorem grade_62 : grade 62 = 4655 := by decide +kernel
private theorem grade_63 : grade 63 = 4430 := by decide +kernel
private theorem grade_64 : grade 64 = 4210 := by decide +kernel
private theorem grade_65 : grade 65 = 4002 := by decide +kernel
private theorem grade_66 : grade 66 = 3788 := by decide +kernel
private theorem grade_67 : grade 67 = 3586 := by decide +kernel
private theorem grade_68 : grade 68 = 3389 := by decide +kernel
private theorem grade_69 : grade 69 = 3198 := by decide +kernel
private theorem grade_70 : grade 70 = 3015 := by decide +kernel
private theorem grade_71 : grade 71 = 2833 := by decide +kernel
private theorem grade_72 : grade 72 = 2661 := by decide +kernel
private theorem grade_73 : grade 73 = 2493 := by decide +kernel
private theorem grade_74 : grade 74 = 2330 := by decide +kernel
private theorem grade_75 : grade 75 = 2173 := by decide +kernel
private theorem grade_76 : grade 76 = 2025 := by decide +kernel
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
private theorem grade_96 : grade 96 = 180 := by decide +kernel
private theorem grade_97 : grade 97 = 146 := by decide +kernel
private theorem grade_98 : grade 98 = 108 := by decide +kernel
private theorem grade_99 : grade 99 = 84 := by decide +kernel
private theorem grade_100 : grade 100 = 54 := by decide +kernel
private theorem grade_101 : grade 101 = 39 := by decide +kernel
private theorem grade_102 : grade 102 = 18 := by decide +kernel
private theorem grade_103 : grade 103 = 11 := by decide +kernel
private theorem grade_104 : grade 104 = 0 := by decide +kernel
private theorem grade_105 : grade 105 = 0 := by decide +kernel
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
theorem prefix_bound : CJ0.prefixRank source 106 ≤ 580041 := by
  change (∑ q ∈ range 106, ∑ u ∈ range (109 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 32)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 106, ∑ u ∈ range (109 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 106, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 106, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 580041 := by decide +kernel
end Koala6978.ScalarCore
