import ProximityPrize.SubmissionLower.Rank92Pack00
import ProximityPrize.SubmissionLower.Rank92Pack01
import ProximityPrize.SubmissionLower.Rank92Pack02
import ProximityPrize.SubmissionLower.Rank92Pack03
import ProximityPrize.SubmissionLower.Rank92Pack04
import ProximityPrize.SubmissionLower.Rank92Pack05
import ProximityPrize.SubmissionLower.Rank92Pack06
import ProximityPrize.SubmissionLower.Rank92Pack07
import ProximityPrize.SubmissionLower.Rank92Pack08
import ProximityPrize.SubmissionLower.Rank92Pack09
import ProximityPrize.SubmissionLower.Rank92Pack10
import ProximityPrize.SubmissionLower.Rank92Pack11
import ProximityPrize.SubmissionLower.Rank92Pack12
import ProximityPrize.SubmissionLower.Rank92Pack13
import ProximityPrize.SubmissionLower.Rank92Pack14
import ProximityPrize.SubmissionLower.Rank92Pack15
import ProximityPrize.SubmissionLower.Rank92Pack16
import ProximityPrize.SubmissionLower.ScalarCore6978
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6978.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

-- 94 Hall cuts save 487 rank units in the prefix.
-- Explicit null vectors give 436 additional rank savings.
private def allowance : ℕ → ℕ → ℕ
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
  | 57, 22 => 234
  | 53, 24 => 258
  | 65, 17 => 192
  | 65, 15 => 200
  | 54, 23 => 254
  | 62, 19 => 206
  | 50, 27 => 266
  | 73, 12 => 154
  | 53, 25 => 251
  | 55, 22 => 250
  | 59, 21 => 221
  | 60, 18 => 225
  | 56, 23 => 236
  | 70, 14 => 167
  | 56, 21 => 245
  | 63, 16 => 210
  | 19, 58 => 192
  | 49, 28 => 268
  | 67, 16 => 180
  | 20, 57 => 204
  | 57, 20 => 240
  | 64, 18 => 194
  | 52, 26 => 253
  | 75, 11 => 143
  | 21, 56 => 215
  | 48, 29 => 269
  | 61, 20 => 208
  | 22, 55 => 225
  | 17, 61 => 164
  | 61, 17 => 219
  | 23, 54 => 234
  | 58, 22 => 223
  | 72, 13 => 155
  | 24, 53 => 242
  | 55, 24 => 238
  | 18, 60 => 177
  | 58, 19 => 234
  | 25, 52 => 249
  | 18, 59 => 179
  | 26, 51 => 255
  | 69, 15 => 168
  | 51, 27 => 254
  | 27, 50 => 260
  | 28, 49 => 264
  | 19, 59 => 189
  | 29, 48 => 267
  | 30, 47 => 269
  | 47, 30 => 270
  | 31, 46 => 270
  | 46, 31 => 270
  | 32, 45 => 270
  | 33, 44 => 270
  | 34, 43 => 270
  | 35, 42 => 270
  | 36, 41 => 270
  | 37, 40 => 270
  | 38, 39 => 270
  | 39, 38 => 271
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
private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 32)).rank ≤ allowance q u := by
  unfold allowance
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
  · exact (rank_le_full 57 22).trans ((block_rank_le_full 57 22).trans E57_22.upper)
  · exact (rank_le_full 53 24).trans ((block_rank_le_full 53 24).trans E53_24.upper)
  · exact (rank_le_full 65 17).trans ((block_rank_le_full 65 17).trans E65_17.upper)
  · exact (rank_le_full 65 15).trans ((block_rank_le_full 65 15).trans E65_15.upper)
  · exact (rank_le_full 54 23).trans ((block_rank_le_full 54 23).trans E54_23.upper)
  · exact (rank_le_full 62 19).trans ((block_rank_le_full 62 19).trans E62_19.upper)
  · exact (rank_le_full 50 27).trans ((block_rank_le_full 50 27).trans E50_27.upper)
  · exact (rank_le_full 73 12).trans ((block_rank_le_full 73 12).trans E73_12.upper)
  · exact (rank_le_full 53 25).trans ((block_rank_le_full 53 25).trans E53_25.upper)
  · exact (rank_le_full 55 22).trans ((block_rank_le_full 55 22).trans E55_22.upper)
  · exact (rank_le_full 59 21).trans ((block_rank_le_full 59 21).trans E59_21.upper)
  · exact (rank_le_full 60 18).trans ((block_rank_le_full 60 18).trans E60_18.upper)
  · exact (rank_le_full 56 23).trans ((block_rank_le_full 56 23).trans E56_23.upper)
  · exact (rank_le_full 70 14).trans ((block_rank_le_full 70 14).trans E70_14.upper)
  · exact (rank_le_full 56 21).trans ((block_rank_le_full 56 21).trans E56_21.upper)
  · exact (rank_le_full 63 16).trans ((block_rank_le_full 63 16).trans E63_16.upper)
  · exact (rank_le_full 19 58).trans ((block_rank_le_full 19 58).trans E19_58.upper)
  · exact (rank_le_full 49 28).trans ((block_rank_le_full 49 28).trans E49_28.upper)
  · exact (rank_le_full 67 16).trans ((block_rank_le_full 67 16).trans E67_16.upper)
  · exact (rank_le_full 20 57).trans ((block_rank_le_full 20 57).trans E20_57.upper)
  · exact (rank_le_full 57 20).trans ((block_rank_le_full 57 20).trans E57_20.upper)
  · exact (rank_le_full 64 18).trans ((block_rank_le_full 64 18).trans E64_18.upper)
  · exact (rank_le_full 52 26).trans ((block_rank_le_full 52 26).trans E52_26.upper)
  · exact (rank_le_full 75 11).trans ((block_rank_le_full 75 11).trans E75_11.upper)
  · exact (rank_le_full 21 56).trans ((block_rank_le_full 21 56).trans E21_56.upper)
  · exact (rank_le_full 48 29).trans ((block_rank_le_full 48 29).trans E48_29.upper)
  · exact (rank_le_full 61 20).trans ((block_rank_le_full 61 20).trans E61_20.upper)
  · exact (rank_le_full 22 55).trans ((block_rank_le_full 22 55).trans E22_55.upper)
  · exact (rank_le_full 17 61).trans ((block_rank_le_full 17 61).trans E17_61.upper)
  · exact (rank_le_full 61 17).trans ((block_rank_le_full 61 17).trans E61_17.upper)
  · exact (rank_le_full 23 54).trans ((block_rank_le_full 23 54).trans E23_54.upper)
  · exact (rank_le_full 58 22).trans ((block_rank_le_full 58 22).trans E58_22.upper)
  · exact (rank_le_full 72 13).trans ((block_rank_le_full 72 13).trans E72_13.upper)
  · exact (rank_le_full 24 53).trans ((block_rank_le_full 24 53).trans E24_53.upper)
  · exact (rank_le_full 55 24).trans ((block_rank_le_full 55 24).trans E55_24.upper)
  · exact (rank_le_full 18 60).trans ((block_rank_le_full 18 60).trans E18_60.upper)
  · exact (rank_le_full 58 19).trans ((block_rank_le_full 58 19).trans E58_19.upper)
  · exact (rank_le_full 25 52).trans ((block_rank_le_full 25 52).trans E25_52.upper)
  · exact (rank_le_full 18 59).trans ((block_rank_le_full 18 59).trans E18_59.upper)
  · exact (rank_le_full 26 51).trans ((block_rank_le_full 26 51).trans E26_51.upper)
  · exact (rank_le_full 69 15).trans ((block_rank_le_full 69 15).trans E69_15.upper)
  · exact (rank_le_full 51 27).trans ((block_rank_le_full 51 27).trans E51_27.upper)
  · exact (rank_le_full 27 50).trans ((block_rank_le_full 27 50).trans E27_50.upper)
  · exact (rank_le_full 28 49).trans ((block_rank_le_full 28 49).trans E28_49.upper)
  · exact (rank_le_full 19 59).trans ((block_rank_le_full 19 59).trans E19_59.upper)
  · exact (rank_le_full 29 48).trans ((block_rank_le_full 29 48).trans E29_48.upper)
  · exact (rank_le_full 30 47).trans ((block_rank_le_full 30 47).trans E30_47.upper)
  · exact (rank_le_full 47 30).trans ((block_rank_le_full 47 30).trans E47_30.upper)
  · exact (rank_le_full 31 46).trans ((block_rank_le_full 31 46).trans E31_46.upper)
  · exact (rank_le_full 46 31).trans ((block_rank_le_full 46 31).trans E46_31.upper)
  · exact (rank_le_full 32 45).trans ((block_rank_le_full 32 45).trans E32_45.upper)
  · exact (rank_le_full 33 44).trans ((block_rank_le_full 33 44).trans E33_44.upper)
  · exact (rank_le_full 34 43).trans ((block_rank_le_full 34 43).trans E34_43.upper)
  · exact (rank_le_full 35 42).trans ((block_rank_le_full 35 42).trans E35_42.upper)
  · exact (rank_le_full 36 41).trans ((block_rank_le_full 36 41).trans E36_41.upper)
  · exact (rank_le_full 37 40).trans ((block_rank_le_full 37 40).trans E37_40.upper)
  · exact (rank_le_full 38 39).trans ((block_rank_le_full 38 39).trans E38_39.upper)
  · exact (rank_le_full 39 38).trans ((block_rank_le_full 39 38).trans E39_38.upper)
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
private def grade (q : ℕ) := total (allowance q) (109 - q)
private def gradeTable : Fin 106 → ℕ := ![77, 228, 450, 740, 1095, 1512, 1988, 2520, 3105, 3740, 4422, 5148, 5915, 6720, 7560, 8370, 9150, 9900, 10620, 11252, 11800, 12265, 12651, 12961, 13198, 13365, 13465, 13501, 13476, 13393, 13255, 13065, 12826, 12541, 12256, 11971, 11686, 11401, 11116, 10832, 10548, 10263, 9978, 9693, 9408, 9123, 8837, 8554, 8272, 7992, 7714, 7437, 7164, 6894, 6628, 6364, 6105, 5851, 5600, 5356, 5116, 4880, 4651, 4427, 4208, 3994, 3788, 3584, 3389, 3197, 3013, 2833, 2660, 2491, 2330, 2172, 2025, 1880, 1738, 1604, 1475, 1352, 1235, 1123, 1018, 917, 824, 734, 652, 574, 503, 436, 376, 320, 270, 225, 180, 146, 108, 84, 54, 39, 18, 11, 0, 0]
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
private theorem grade_17 : grade 17 = 9900 := by decide +kernel
private theorem grade_18 : grade 18 = 10620 := by decide +kernel
private theorem grade_19 : grade 19 = 11252 := by decide +kernel
private theorem grade_20 : grade 20 = 11800 := by decide +kernel
private theorem grade_21 : grade 21 = 12265 := by decide +kernel
private theorem grade_22 : grade 22 = 12651 := by decide +kernel
private theorem grade_23 : grade 23 = 12961 := by decide +kernel
private theorem grade_24 : grade 24 = 13198 := by decide +kernel
private theorem grade_25 : grade 25 = 13365 := by decide +kernel
private theorem grade_26 : grade 26 = 13465 := by decide +kernel
private theorem grade_27 : grade 27 = 13501 := by decide +kernel
private theorem grade_28 : grade 28 = 13476 := by decide +kernel
private theorem grade_29 : grade 29 = 13393 := by decide +kernel
private theorem grade_30 : grade 30 = 13255 := by decide +kernel
private theorem grade_31 : grade 31 = 13065 := by decide +kernel
private theorem grade_32 : grade 32 = 12826 := by decide +kernel
private theorem grade_33 : grade 33 = 12541 := by decide +kernel
private theorem grade_34 : grade 34 = 12256 := by decide +kernel
private theorem grade_35 : grade 35 = 11971 := by decide +kernel
private theorem grade_36 : grade 36 = 11686 := by decide +kernel
private theorem grade_37 : grade 37 = 11401 := by decide +kernel
private theorem grade_38 : grade 38 = 11116 := by decide +kernel
private theorem grade_39 : grade 39 = 10832 := by decide +kernel
private theorem grade_40 : grade 40 = 10548 := by decide +kernel
private theorem grade_41 : grade 41 = 10263 := by decide +kernel
private theorem grade_42 : grade 42 = 9978 := by decide +kernel
private theorem grade_43 : grade 43 = 9693 := by decide +kernel
private theorem grade_44 : grade 44 = 9408 := by decide +kernel
private theorem grade_45 : grade 45 = 9123 := by decide +kernel
private theorem grade_46 : grade 46 = 8837 := by decide +kernel
private theorem grade_47 : grade 47 = 8554 := by decide +kernel
private theorem grade_48 : grade 48 = 8272 := by decide +kernel
private theorem grade_49 : grade 49 = 7992 := by decide +kernel
private theorem grade_50 : grade 50 = 7714 := by decide +kernel
private theorem grade_51 : grade 51 = 7437 := by decide +kernel
private theorem grade_52 : grade 52 = 7164 := by decide +kernel
private theorem grade_53 : grade 53 = 6894 := by decide +kernel
private theorem grade_54 : grade 54 = 6628 := by decide +kernel
private theorem grade_55 : grade 55 = 6364 := by decide +kernel
private theorem grade_56 : grade 56 = 6105 := by decide +kernel
private theorem grade_57 : grade 57 = 5851 := by decide +kernel
private theorem grade_58 : grade 58 = 5600 := by decide +kernel
private theorem grade_59 : grade 59 = 5356 := by decide +kernel
private theorem grade_60 : grade 60 = 5116 := by decide +kernel
private theorem grade_61 : grade 61 = 4880 := by decide +kernel
private theorem grade_62 : grade 62 = 4651 := by decide +kernel
private theorem grade_63 : grade 63 = 4427 := by decide +kernel
private theorem grade_64 : grade 64 = 4208 := by decide +kernel
private theorem grade_65 : grade 65 = 3994 := by decide +kernel
private theorem grade_66 : grade 66 = 3788 := by decide +kernel
private theorem grade_67 : grade 67 = 3584 := by decide +kernel
private theorem grade_68 : grade 68 = 3389 := by decide +kernel
private theorem grade_69 : grade 69 = 3197 := by decide +kernel
private theorem grade_70 : grade 70 = 3013 := by decide +kernel
private theorem grade_71 : grade 71 = 2833 := by decide +kernel
private theorem grade_72 : grade 72 = 2660 := by decide +kernel
private theorem grade_73 : grade 73 = 2491 := by decide +kernel
private theorem grade_74 : grade 74 = 2330 := by decide +kernel
private theorem grade_75 : grade 75 = 2172 := by decide +kernel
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
theorem prefix_bound : CJ0.prefixRank source 106 ≤ 579971 := by
  change (∑ q ∈ range 106, ∑ u ∈ range (109 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 32)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 106, ∑ u ∈ range (109 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 106, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 106, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 579971 := by decide +kernel
end Koala6978.ScalarCore
