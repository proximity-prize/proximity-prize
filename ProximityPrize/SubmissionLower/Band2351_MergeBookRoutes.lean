import ProximityPrize.SubmissionLower.Band2351_OrdSources
import ProximityPrize.SubmissionLower.Band2351_L1RP1
import ProximityPrize.SubmissionLower.Band2351_L1RP2
import ProximityPrize.SubmissionLower.Band2351_L1RP3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.MergeBookRoutes
open B2351
open B2351.Research6969
open Koala6976.Band2351.OrdinaryRoute (Tail plain join)
open Koala6976.Band2351.OrdSources

def book_m5800 : JointLedger.Book := ⟨206000454455825130, 5800, 90480900840000, 1918139425400⟩
namespace Book_m5800
theorem band0_a1 : Tail 2351 2370 book_m5800 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m5800 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m5800 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m5800 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m5800 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m5800 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m5800 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m5800 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m5800 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 208, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide)))
theorem band1_a3 : Tail 2351 2370 book_m5800 950 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 276, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))
theorem band1_a4 : Tail 2351 2370 book_m5800 950 26 26 11 4 0 :=
  (join (plain ⟨26, 26, 11, 4, 0, some 386, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))
theorem band1_a5 : Tail 2351 2370 book_m5800 950 26 26 11 5 0 :=
  (join (plain ⟨26, 26, 11, 5, 0, some 584, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))
theorem band1_a6 : Tail 2351 2370 book_m5800 950 26 26 11 6 0 :=
  (join (plain ⟨26, 26, 11, 6, 0, some 998, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))
theorem band1_a7 : Tail 2351 2370 book_m5800 950 26 26 11 7 0 :=
  (join (plain ⟨26, 26, 11, 7, 0, some 2174, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2351 2370 book_m5800 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m5800 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 42, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 43, some 170, 257401, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m5800 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 46, 386102, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 47, some 216, 386102, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m5800 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 132, 514803, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 133, some 284, 514803, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m5800 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 281, 643504, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 282, some 386, 643504, [src_32], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m5800 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 439, 772205, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 440, some 562, 772205, [src_34], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m5800 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m5800 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 41, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 42, some 106, 257401, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 107, some 114, 257401, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m5800 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 85, 386102, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 86, some 130, 386102, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2370 book_m5800 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 40, 514803, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 41, some 152, 514803, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m5800 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 122, 643504, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 123, some 178, 643504, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m5800 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m5800 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 40, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 41, some 62, 257401, [src_35], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 63, some 70, 257401, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m5800 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 386102, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 55, 386102, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 56, some 72, 386102, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2370 book_m5800 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 29, 514803, [src_5], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 30, some 38, 514803, [src_38], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 39, some 46, 514803, [src_39], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 47, some 51, 514803, [src_40], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 63, 514803, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 64, some 76, 514803, [src_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))))
theorem band5_a1 : Tail 2351 2370 book_m5800 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m5800 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m5800 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 386102, [src_21, src_22], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 386102, [src_25, src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 386102, [src_27, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386102, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m5800 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m5800

def book_m6600 : JointLedger.Book := ⟨205394041653998450, 6600, 90480900840000, 1918139425400⟩
namespace Book_m6600
theorem band0_a1 : Tail 2351 2370 book_m6600 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m6600 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m6600 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m6600 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m6600 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m6600 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m6600 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m6600 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m6600 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 208, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide)))
theorem band1_a3 : Tail 2351 2370 book_m6600 950 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 276, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))
theorem band1_a4 : Tail 2351 2370 book_m6600 950 26 26 11 4 0 :=
  (join (plain ⟨26, 26, 11, 4, 0, some 386, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))
theorem band1_a5 : Tail 2351 2370 book_m6600 950 26 26 11 5 0 :=
  (join (plain ⟨26, 26, 11, 5, 0, some 584, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))
theorem band1_a6 : Tail 2351 2370 book_m6600 950 26 26 11 6 0 :=
  (join (plain ⟨26, 26, 11, 6, 0, some 998, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))
theorem band1_a7 : Tail 2351 2370 book_m6600 950 26 26 11 7 0 :=
  (join (plain ⟨26, 26, 11, 7, 0, some 2174, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2351 2370 book_m6600 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m6600 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 38, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 39, some 170, 257401, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m6600 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 47, 386102, [src_22], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 48, some 216, 386102, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m6600 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 22, some 134, 514803, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 135, some 284, 514803, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m6600 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 285, 643504, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 286, some 386, 643504, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m6600 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 444, 772205, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 445, some 562, 772205, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m6600 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m6600 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 38, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 39, some 84, 257401, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 85, some 114, 257401, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m6600 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 86, 386102, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 87, some 130, 386102, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2370 book_m6600 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 41, 514803, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 42, some 152, 514803, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m6600 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 124, 643504, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 125, some 178, 643504, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m6600 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m6600 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 37, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 38, some 57, 257401, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257401, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m6600 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 386102, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 55, 386102, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 56, some 72, 386102, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2370 book_m6600 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514803, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514803, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 47, 514803, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 54, 514803, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 55, some 76, 514803, [src_52, src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2351 2370 book_m6600 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m6600 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m6600 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 386102, [src_21, src_22], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 386102, [src_25, src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 386102, [src_27, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386102, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m6600 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m6600

def book_m7200 : JointLedger.Book := ⟨204939238745998450, 7200, 90480900840000, 1918139425400⟩
namespace Book_m7200
theorem band0_a1 : Tail 2351 2370 book_m7200 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m7200 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m7200 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m7200 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m7200 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m7200 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m7200 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m7200 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m7200 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2370 book_m7200 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 28, some 76, 386102, [src_22], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 77, some 276, 386102, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2370 book_m7200 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 214, 514803, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 215, some 386, 514803, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2370 book_m7200 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 416, 643504, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 417, some 584, 643504, [src_54], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2370 book_m7200 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 16, some 621, 772205, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 622, some 998, 772205, [src_55], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2370 book_m7200 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 806, 900906, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 807, some 2044, 900906, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2045, some 2174, 900906, [src_58], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2351 2370 book_m7200 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m7200 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 169, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 170, some 170, 257401, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))))
theorem band2_a3 : Tail 2351 2370 book_m7200 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 28, some 47, 386102, [src_1], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 48, some 216, 386102, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m7200 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 146, 514803, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 147, some 284, 514803, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m7200 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 288, 643504, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 289, some 386, 643504, [src_44], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m7200 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 16, some 447, 772205, [src_33], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 448, some 562, 772205, [src_45], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m7200 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m7200 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 62, 257401, [src_47], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 63, some 114, 257401, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m7200 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 87, 386102, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 88, some 130, 386102, [src_46], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2370 book_m7200 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 48, 514803, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 49, some 152, 514803, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m7200 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 125, 643504, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 126, some 178, 643504, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m7200 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m7200 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 53, 257401, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 54, some 70, 257401, [src_37], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m7200 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 35, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 36, some 46, 386102, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 47, some 57, 386102, [src_60], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 58, some 72, 386102, [src_61, src_62], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2370 book_m7200 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 30, 514803, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 31, some 39, 514803, [src_49], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 40, some 47, 514803, [src_50], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 48, some 55, 514803, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 56, some 76, 514803, [src_52, src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2351 2370 book_m7200 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m7200 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m7200 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 386102, [src_21, src_22], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 34, 386102, [src_25, src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 41, 386102, [src_27, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 42, some 42, 386102, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m7200 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m7200

def book_m7550 : JointLedger.Book := ⟨202326995779405544, 7550, 90480900840000, 1918139425400⟩
namespace Book_m7550
theorem band0_a1 : Tail 2351 2370 book_m7550 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m7550 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m7550 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m7550 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m7550 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m7550 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m7550 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m7550 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m7550 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2370 book_m7550 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 103, 386102, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 104, some 276, 386102, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2370 book_m7550 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 23, some 225, 514803, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 226, some 386, 514803, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2370 book_m7550 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 19, some 436, 643504, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 437, some 584, 643504, [src_66], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2370 book_m7550 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 657, 772205, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 658, some 998, 772205, [src_68], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2370 book_m7550 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 841, 900906, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 842, some 2121, 900906, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 2122, some 2174, 900906, [src_69], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide))))))
theorem band2_a1 : Tail 2351 2370 book_m7550 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m7550 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m7550 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 69, 386102, [src_63], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 70, some 216, 386102, [src_30], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m7550 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 23, some 155, 514803, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 156, some 284, 514803, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m7550 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 19, some 304, 643504, [src_31], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 305, some 386, 643504, [src_36], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m7550 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 475, 772205, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 476, some 562, 772205, [src_70], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m7550 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m7550 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 67, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 68, some 114, 257401, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m7550 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 29, some 33, 386102, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 34, some 71, 386102, [src_71], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 72, some 130, 386102, [src_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2351 2370 book_m7550 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 23, some 53, 514803, [src_48], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 54, some 152, 514803, [src_16], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m7550 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 133, 643504, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 134, some 178, 643504, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m7550 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m7550 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 54, 257401, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 55, some 70, 257401, [src_74], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m7550 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 29, some 33, 386102, [src_63], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 34, some 44, 386102, [src_71], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 56, 386102, [src_75], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 57, some 72, 386102, [src_61, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide)))))))
theorem band4_a4 : Tail 2351 2370 book_m7550 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 22⟩ 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 23, some 31, 514803, [src_48], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 32, some 41, 514803, [src_76], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 42, some 50, 514803, [src_77], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 66, 514803, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 67, some 76, 514803, [src_53], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))))
theorem band5_a1 : Tail 2351 2370 book_m7550 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m7550 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 37, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 38, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m7550 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 28, some 28, 386102, [src_21, src_22], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 29, some 30, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 31, some 35, 386102, [src_25, src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 36, some 42, 386102, [src_27, src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m7550 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m7550

def book_m7850 : JointLedger.Book := ⟨199357400280705741, 7850, 90480900840000, 1918139425400⟩
namespace Book_m7850
theorem band0_a1 : Tail 2351 2370 book_m7850 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m7850 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m7850 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m7850 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m7850 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m7850 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m7850 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m7850 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m7850 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2370 book_m7850 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 29, some 110, 386102, [src_78], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 111, some 276, 386102, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2370 book_m7850 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 247, 514803, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 248, some 386, 514803, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2370 book_m7850 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 468, 643504, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 469, some 584, 643504, [src_83], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2370 book_m7850 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 17, some 689, 772205, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 690, some 998, 772205, [src_84], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2370 book_m7850 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 14⟩ 14 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 15, some 881, 900906, [src_56], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 882, some 2174, 900906, [src_57], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2370 book_m7850 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m7850 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m7850 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 29, some 74, 386102, [src_24], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 75, some 216, 386102, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m7850 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 171, 514803, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 172, some 284, 514803, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m7850 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 328, 643504, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 329, some 386, 643504, [src_73], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m7850 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 17, some 500, 772205, [src_67], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 501, some 562, 772205, [src_85], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m7850 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m7850 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 73, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 74, some 114, 257401, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m7850 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 37, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 38, some 116, 386102, [src_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 117, some 130, 386102, [src_72], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide))))))
theorem band3_a4 : Tail 2351 2370 book_m7850 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 63, 514803, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 64, some 152, 514803, [src_65], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m7850 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 145, 643504, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 146, some 178, 643504, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m7850 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m7850 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 55, 257401, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 56, some 70, 257401, [src_88], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m7850 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 36, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 37, some 50, 386102, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 51, some 72, 386102, [src_89, src_90], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2370 book_m7850 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 32, 514803, [src_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 33, some 43, 514803, [src_91], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 44, some 52, 514803, [src_92], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 53, some 76, 514803, [src_93], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2351 2370 book_m7850 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m7850 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 38, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 39, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m7850 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 31, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 32, some 37, 386102, [src_25, src_94], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 38, some 42, 386102, [src_64], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m7850 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m7850

def book_m8150 : JointLedger.Book := ⟨196387760747205853, 8150, 90480900840000, 1918139425400⟩
namespace Book_m8150
theorem band0_a1 : Tail 2351 2370 book_m8150 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m8150 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m8150 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m8150 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m8150 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m8150 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m8150 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m8150 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m8150 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257401, [src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2370 book_m8150 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 30, some 140, 386102, [src_2], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 141, some 276, 386102, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2370 book_m8150 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 24, some 259, 514803, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 260, some 386, 514803, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2370 book_m8150 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 20, some 492, 643504, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 493, some 584, 643504, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2370 book_m8150 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 725, 772205, [src_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 726, some 998, 772205, [src_97], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2370 book_m8150 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 925, 900906, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 926, some 2174, 900906, [src_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2370 book_m8150 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m8150 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m8150 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 30, some 98, 386102, [src_100], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 99, some 216, 386102, [src_64], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m8150 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 24, some 181, 514803, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 182, some 284, 514803, [src_95], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m8150 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 20, some 347, 643504, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 348, some 386, 643504, [src_87], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m8150 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 528, 772205, [src_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 529, some 562, 772205, [src_101], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m8150 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m8150 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 79, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 80, some 114, 257401, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m8150 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 30, some 38, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 39, some 130, 386102, [src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2351 2370 book_m8150 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 24, some 68, 514803, [src_80], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 69, some 152, 514803, [src_81], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m8150 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 19⟩ 19 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 20, some 154, 643504, [src_86], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 155, some 178, 643504, [src_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m8150 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m8150 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 57, 257401, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 58, some 70, 257401, [src_104], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m8150 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 30, some 37, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 38, some 52, 386102, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 53, some 72, 386102, [src_105, src_106], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2370 book_m8150 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 23⟩ 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 24, some 33, 514803, [src_80], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 34, some 45, 514803, [src_107], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 46, some 61, 514803, [src_108], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 62, some 76, 514803, [src_41], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2351 2370 book_m8150 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m8150 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m8150 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 28⟩ 28 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 29, some 32, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 33, some 40, 386102, [src_109, src_110], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 41, some 42, 386102, [src_3], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m8150 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m8150

def book_m8450 : JointLedger.Book := ⟨193418107726943904, 8450, 90480900840000, 1918139425400⟩
namespace Book_m8450
theorem band0_a1 : Tail 2351 2370 book_m8450 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m8450 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m8450 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m8450 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m8450 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m8450 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m8450 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m8450 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m8450 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257401, [src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2370 book_m8450 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 31, some 194, 386102, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 195, some 276, 386102, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2370 book_m8450 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 25, some 290, 514803, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 291, some 386, 514803, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2370 book_m8450 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 522, 643504, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 523, some 584, 643504, [src_115], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2370 book_m8450 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 18, some 757, 772205, [src_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 758, some 998, 772205, [src_116], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2370 book_m8450 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 15⟩ 15 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 16, some 965, 900906, [src_98], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 966, some 2174, 900906, [src_99], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2370 book_m8450 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m8450 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m8450 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 31, some 130, 386102, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 131, some 216, 386102, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m8450 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 25, some 205, 514803, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 206, some 284, 514803, [src_113], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m8450 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 370, 643504, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 5, 371, some 386, 643504, [src_103], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))))
theorem band2_a6 : Tail 2351 2370 book_m8450 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 17⟩ 17 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 18, some 553, 772205, [src_96], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 6, 554, some 562, 772205, [src_117], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))))
theorem band3_a1 : Tail 2351 2370 book_m8450 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m8450 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 85, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 86, some 114, 257401, [src_35], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m8450 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 51, 386102, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 52, some 130, 386102, [src_102], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2351 2370 book_m8450 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 25, some 82, 514803, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 83, some 152, 514803, [src_107], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m8450 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 21, some 168, 643504, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 169, some 178, 643504, [src_119], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_m8450 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m8450 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 58, 257401, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 59, some 70, 257401, [src_0], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m8450 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 40, 386102, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 41, some 56, 386102, [src_46], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 57, some 72, 386102, [src_120], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2370 book_m8450 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 25, some 35, 514803, [src_112], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 36, some 48, 514803, [src_65], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 49, some 74, 514803, [src_121], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 75, some 76, 514803, [src_122], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))
theorem band5_a1 : Tail 2351 2370 book_m8450 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m8450 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 39, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 40, some 42, 257401, [src_123], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m8450 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 29⟩ 29 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 30, some 34, 386102, [src_23, src_100], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 35, some 42, 386102, [src_27, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m8450 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m8450

def book_m8800 : JointLedger.Book := ⟨189953546642288036, 8800, 90480900840000, 1918139425400⟩
namespace Book_m8800
theorem band0_a1 : Tail 2351 2370 book_m8800 950 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_m8800 950 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_m8800 950 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_m8800 950 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_m8800 950 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_m8800 950 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_m8800 950 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_m8800 950 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_m8800 950 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 2, 37, some 208, 257401, [src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide))))
theorem band1_a3 : Tail 2351 2370 book_m8800 950 26 26 11 3 0 :=
  (join (order2_small ⟨26, 26, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 3, 31, some 205, 386102, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 3, 206, some 276, 386102, [src_11], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))))
theorem band1_a4 : Tail 2351 2370 book_m8800 950 26 26 11 4 0 :=
  (join (order2_small ⟨26, 26, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 4, 25, some 305, 514803, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 4, 306, some 386, 514803, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))))
theorem band1_a5 : Tail 2351 2370 book_m8800 950 26 26 11 5 0 :=
  (join (order2_small ⟨26, 26, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 5, 21, some 550, 643504, [src_114], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 5, 551, some 584, 643504, [src_125], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))))
theorem band1_a6 : Tail 2351 2370 book_m8800 950 26 26 11 6 0 :=
  (join (order2_small ⟨26, 26, 11, 6, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 6, 19, some 800, 772205, [src_126], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 6, 801, some 998, 772205, [src_127], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))))
theorem band1_a7 : Tail 2351 2370 book_m8800 950 26 26 11 7 0 :=
  (join (order2_small ⟨26, 26, 11, 7, 0, some 16⟩ 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨26, 26, 11, 7, 17, some 1015, 900906, [src_128], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨26, 26, 11, 7, 1016, some 2174, 900906, [src_129], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))))
theorem band2_a1 : Tail 2351 2370 book_m8800 950 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_m8800 950 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 2, 37, some 170, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide))))
theorem band2_a3 : Tail 2351 2370 book_m8800 950 27 29 11 3 0 :=
  (join (order2_small ⟨27, 29, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 3, 31, some 139, 386102, [src_111], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 3, 140, some 216, 386102, [src_79], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))))
theorem band2_a4 : Tail 2351 2370 book_m8800 950 27 29 11 4 0 :=
  (join (order2_small ⟨27, 29, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 4, 25, some 217, 514803, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨27, 29, 11, 4, 218, some 284, 514803, [src_124], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))))
theorem band2_a5 : Tail 2351 2370 book_m8800 950 27 29 11 5 0 :=
  (join (order2_small ⟨27, 29, 11, 5, 0, some 20⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 5, 21, some 386, 643504, [src_82], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide))))
theorem band2_a6 : Tail 2351 2370 book_m8800 950 27 29 11 6 0 :=
  (join (order2_small ⟨27, 29, 11, 6, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨27, 29, 11, 6, 19, some 562, 772205, [src_130], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide))))
theorem band3_a1 : Tail 2351 2370 book_m8800 950 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_m8800 950 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 36, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 37, some 93, 257401, [src_47], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 94, some 114, 257401, [src_29], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide)))))
theorem band3_a3 : Tail 2351 2370 book_m8800 950 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 31, some 55, 386102, [src_26], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 56, some 130, 386102, [src_28], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))
theorem band3_a4 : Tail 2351 2370 book_m8800 950 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 24⟩ 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 25, some 89, 514803, [src_112], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 90, some 152, 514803, [src_91], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_m8800 950 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 22, some 178, 643504, [src_118], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide))))
theorem band4_a1 : Tail 2351 2370 book_m8800 950 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_m8800 950 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 36, some 59, 257401, [src_59], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 60, some 70, 257401, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_m8800 950 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 31, some 41, 386102, [src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 42, some 59, 386102, [src_4], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 60, some 72, 386102, [src_61, src_62], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))
theorem band4_a4 : Tail 2351 2370 book_m8800 950 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 25⟩ 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 26, some 37, 514803, [src_131], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 38, some 51, 514803, [src_6], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 52, some 76, 514803, [src_51], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide))))))
theorem band5_a1 : Tail 2351 2370 book_m8800 950 60 950 15 1 0 :=
  (join (plain ⟨60, 950, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_m8800 950 60 950 15 2 0 :=
  (join (order2_small ⟨60, 950, 15, 2, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 2, 31, some 40, 257401, [src_42, src_43], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 2, 41, some 42, 257401, [src_123], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide)))))
theorem band5_a3 : Tail 2351 2370 book_m8800 950 60 950 15 3 0 :=
  (join (order2_small ⟨60, 950, 15, 3, 0, some 30⟩ 30 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 950, 15, 3, 31, some 38, 386102, [src_25, src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 950, 15, 3, 39, some 42, 386102, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 950, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide)))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_m8800 950 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_m8800

end Koala6976.Band2351.MergeBookRoutes
