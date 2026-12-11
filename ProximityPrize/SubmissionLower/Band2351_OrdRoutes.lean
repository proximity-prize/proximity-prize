import ProximityPrize.SubmissionLower.Band2351_OrdSources
import ProximityPrize.SubmissionLower.Band2351_L1RP1
import ProximityPrize.SubmissionLower.Band2351_L1RP2
import ProximityPrize.SubmissionLower.Band2351_L1RP3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.OrdRoutes
open B2351
open B2351.Research6969
open Koala6976.Band2351.OrdinaryRoute (Tail plain join)
open Koala6976.Band2351.OrdSources

def book_ord_m0 : JointLedger.Book := ⟨206647796439080341, 4946, 90480900840000, 1918139425400⟩
namespace Book_ord_m0
theorem band0_a1 : Tail 2351 2370 book_ord_m0 259 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128700, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2351 2370 book_ord_m0 259 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2351 2370 book_ord_m0 259 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2351 2370 book_ord_m0 259 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2351 2370 book_ord_m0 259 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2351 2370 book_ord_m0 259 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2351 2370 book_ord_m0 259 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2351 2370 book_ord_m0 259 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128700 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2351 2370 book_ord_m0 259 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 208, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257401 467000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide)))
theorem band1_a3 : Tail 2351 2370 book_ord_m0 259 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 276, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 386102 462000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))
theorem band1_a4 : Tail 2351 2370 book_ord_m0 259 26 26 11 4 0 :=
  (join (plain ⟨26, 26, 11, 4, 0, some 386, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514803 452000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))
theorem band1_a5 : Tail 2351 2370 book_ord_m0 259 26 26 11 5 0 :=
  (join (plain ⟨26, 26, 11, 5, 0, some 584, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643504 442000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))
theorem band1_a6 : Tail 2351 2370 book_ord_m0 259 26 26 11 6 0 :=
  (join (plain ⟨26, 26, 11, 6, 0, some 998, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 999, none⟩ 26 772205 412000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))
theorem band1_a7 : Tail 2351 2370 book_ord_m0 259 26 26 11 7 0 :=
  (join (plain ⟨26, 26, 11, 7, 0, some 2174, 900906, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2175, none⟩ 26 900906 372000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2351 2370 book_ord_m0 259 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128700 477000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2351 2370 book_ord_m0 259 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 170, 257401, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257401 472000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))
theorem band2_a3 : Tail 2351 2370 book_ord_m0 259 27 29 11 3 0 :=
  (join (plain ⟨27, 29, 11, 3, 0, some 216, 386102, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 386102 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))
theorem band2_a4 : Tail 2351 2370 book_ord_m0 259 27 29 11 4 0 :=
  (join (plain ⟨27, 29, 11, 4, 0, some 284, 514803, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514803 462000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))
theorem band2_a5 : Tail 2351 2370 book_ord_m0 259 27 29 11 5 0 :=
  (join (plain ⟨27, 29, 11, 5, 0, some 386, 643504, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643504 452000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))
theorem band2_a6 : Tail 2351 2370 book_ord_m0 259 27 29 11 6 0 :=
  (join (plain ⟨27, 29, 11, 6, 0, some 562, 772205, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 563, none⟩ 27 772205 432000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2351 2370 book_ord_m0 259 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128700 477000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2351 2370 book_ord_m0 259 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 46, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 47, some 114, 257401, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257401 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide))))
theorem band3_a3 : Tail 2351 2370 book_ord_m0 259 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 84, 386102, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 85, some 130, 386102, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 386102 472000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2351 2370 book_ord_m0 259 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 38, 514803, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 39, some 152, 514803, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514803 467000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2351 2370 book_ord_m0 259 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 120, 643504, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 121, some 178, 643504, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643504 462000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2351 2370 book_ord_m0 259 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2351 2370 book_ord_m0 259 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 43, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 44, some 63, 257401, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 64, some 70, 257401, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257401 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2351 2370 book_ord_m0 259 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 386102, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 386102, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 386102, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 55, 386102, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 56, some 72, 386102, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 386102 477000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2351 2370 book_ord_m0 259 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514803, [src_5], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 36, 514803, [src_15], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 37, some 44, 514803, [src_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 50, 514803, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 60, 514803, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 61, some 76, 514803, [src_19], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514803 472000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))))
theorem band5_a1 : Tail 2351 2370 book_ord_m0 259 60 259 15 1 0 :=
  (join (plain ⟨60, 259, 15, 1, 0, some 42, 128700, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 259, 15, 1, 43, none⟩ 60 128700 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2351 2370 book_ord_m0 259 60 259 15 2 0 :=
  (join (plain ⟨60, 259, 15, 2, 0, some 35, 257401, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 2, 36, some 42, 257401, [src_20], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 259, 15, 2, 43, none⟩ 60 257401 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide))))
theorem band5_a3 : Tail 2351 2370 book_ord_m0 259 60 259 15 3 0 :=
  (join (order2_small ⟨60, 259, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 259, 15, 3, 28, some 28, 386102, [src_21, src_22], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 29, some 30, 386102, [src_23, src_24], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 31, some 34, 386102, [src_25, src_26], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 35, some 41, 386102, [src_27, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 42, some 42, 386102, [src_28], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 259, 15, 3, 43, none⟩ 60 386102 482000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2351 2370 book_ord_m0 259 := by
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
end Book_ord_m0

end Koala6976.Band2351.OrdRoutes
